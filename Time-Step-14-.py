from __future__ import annotations

import atexit
import csv
import heapq
import json
import math
import os
import platform
import queue
import random
import re
import shutil
import socket
import statistics
import subprocess
import sys
import threading
import time
import tkinter as tk
import urllib.error
import urllib.parse
import urllib.request
import uuid
import webbrowser
from abc import ABC, abstractmethod
from collections import deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from tkinter import ttk
from typing import Any, Callable

try:
    import psutil  # type: ignore
except ImportError:
    psutil = None

GOLDEN_RATIO = (1.0 + math.sqrt(5.0)) / 2.0
REGIMES = ("IDLE", "STEADY", "BURST_WAVE", "SATURATION_CLIFF")
NUM_BANDS = 5

LOCAL_LLM_PRESETS: dict[str, dict[str, str]] = {
    "Ollama (Local :11434)": {
        "endpoint": "http://localhost:11434/v1/chat/completions",
        "model": "llama3.2",
        "api_key_env": "",
    },
    "LM Studio (Local :1234)": {
        "endpoint": "http://localhost:1234/v1/chat/completions",
        "model": "local-model",
        "api_key_env": "",
    },
    "Clear / Offline Sim": {
        "endpoint": "",
        "model": "gpt-4o-mini",
        "api_key_env": "",
    },
}


# =====================================================================
# 0. Matrix Math, Page-Hinkley Change Detector & Real System/Web Probe
# =====================================================================

def _mat_mul(A: list[list[float]], B: list[list[float]]) -> list[list[float]]:
    n = len(A)
    m = len(B[0])
    k_dim = len(B)
    out = [[0.0 for _ in range(m)] for _ in range(n)]
    for i in range(n):
        for j in range(m):
            s = 0.0
            for k in range(k_dim):
                s += A[i][k] * B[k][j]
            out[i][j] = round(max(0.0, min(1.0, s)), 5)
    return out


def _mat_pow(M: list[list[float]], power: int) -> list[list[float]]:
    if power <= 1:
        return [list(row) for row in M]
    res = [list(row) for row in M]
    for _ in range(power - 1):
        res = _mat_mul(res, M)
    return res


class PageHinkleyChangeDetector:
    """
    Online Page-Hinkley / CUSUM change-point detector for streaming telemetry
    (arrival rate, latency, frame time) with constant memory.
    """

    def __init__(self, delta: float = 0.08, lam: float = 1.8, min_samples: int = 6):
        self.delta = delta
        self.lam = lam
        self.min_samples = min_samples
        self.count = 0
        self.mean = 0.0
        self.cum_up = 0.0
        self.min_up = 0.0
        self.cum_dn = 0.0
        self.max_dn = 0.0
        self.last_ph_stat = 0.0
        self.change_detected = False
        self.direction = "none"
        self.total_changes = 0

    def reset(self) -> None:
        self.count = 0
        self.mean = 0.0
        self.cum_up = 0.0
        self.min_up = 0.0
        self.cum_dn = 0.0
        self.max_dn = 0.0
        self.last_ph_stat = 0.0
        self.change_detected = False
        self.direction = "none"

    def update(self, x: float) -> tuple[bool, str, float]:
        self.change_detected = False
        self.direction = "none"
        self.count += 1
        val = float(x)
        if self.count == 1:
            self.mean = val
            return False, "none", 0.0

        self.mean += (val - self.mean) / self.count
        self.cum_up += (val - self.mean - self.delta)
        self.min_up = min(self.min_up, self.cum_up)
        ph_up = self.cum_up - self.min_up

        self.cum_dn += (self.mean - val - self.delta)
        self.max_dn = max(self.max_dn, self.cum_dn)
        ph_dn = self.max_dn - self.cum_dn

        if ph_up >= ph_dn:
            self.last_ph_stat = round(ph_up, 4)
            if self.count >= self.min_samples and ph_up > self.lam:
                self.change_detected = True
                self.direction = "upward_shift"
                self.total_changes += 1
                self.cum_up = 0.0
                self.min_up = 0.0
                self.cum_dn = 0.0
                self.max_dn = 0.0
        else:
            self.last_ph_stat = round(ph_dn, 4)
            if self.count >= self.min_samples and ph_dn > self.lam:
                self.change_detected = True
                self.direction = "downward_shift"
                self.total_changes += 1
                self.cum_up = 0.0
                self.min_up = 0.0
                self.cum_dn = 0.0
                self.max_dn = 0.0

        return self.change_detected, self.direction, self.last_ph_stat


class RealSystemAndWebTelemetryProbe:
    """
    Collects real local OS/process/network telemetry via psutil and
    periodically probes real internet/web endpoints in a daemon thread to measure
    real RTT, external packet/feed cadence, and connectivity health.
    """

    PROBE_URLS = (
        "https://api.github.com/zen",
        "https://api.duckduckgo.com/?q=system+latency&format=json&no_html=1",
    )

    def __init__(self, poll_interval_s: float = 8.0):
        self.poll_interval_s = max(3.0, poll_interval_s)
        self._lock = threading.Lock()
        self._stop = threading.Event()
        self._prev_net = psutil.net_io_counters() if psutil else None
        self._prev_net_ts = time.perf_counter()

        self.net_rx_kbps: float = 0.0
        self.net_tx_kbps: float = 0.0
        self.web_rtt_ms: float = 0.0
        self.web_reachable: bool = False
        self.web_last_status: str = "init"
        self.web_probes_ok: int = 0
        self.web_probes_err: int = 0
        self.web_history_ms: deque[float] = deque(maxlen=24)

        self._thread = threading.Thread(target=self._web_probe_loop, daemon=True)
        self._thread.start()

    def sample_network_rates(self) -> tuple[float, float]:
        if psutil is None:
            return self.net_rx_kbps, self.net_tx_kbps
        try:
            cur = psutil.net_io_counters()
            now = time.perf_counter()
            dt = max(0.05, now - self._prev_net_ts)
            if self._prev_net is not None and cur is not None:
                rx_delta = max(0, int(cur.bytes_recv) - int(self._prev_net.bytes_recv))
                tx_delta = max(0, int(cur.bytes_sent) - int(self._prev_net.bytes_sent))
                rx_kbps = round((rx_delta / 1024.0) / dt, 2)
                tx_kbps = round((tx_delta / 1024.0) / dt, 2)
                with self._lock:
                    self.net_rx_kbps = rx_kbps
                    self.net_tx_kbps = tx_kbps
            self._prev_net = cur
            self._prev_net_ts = now
        except Exception:
            pass
        with self._lock:
            return self.net_rx_kbps, self.net_tx_kbps

    def probe_web_once(self) -> dict[str, Any]:
        last_err = "unreachable"
        for url in self.PROBE_URLS:
            t0 = time.perf_counter()
            try:
                req = urllib.request.Request(url, headers={"User-Agent": "TestBenchTelemetryProbe/2.0"})
                with urllib.request.urlopen(req, timeout=3.0) as resp:
                    _ = resp.read(1024)
                    code = getattr(resp, "status", 200)
                rtt = round((time.perf_counter() - t0) * 1000.0, 2)
                with self._lock:
                    self.web_rtt_ms = rtt
                    self.web_reachable = True
                    self.web_last_status = f"HTTP {code} ({url.split('/')[2]})"
                    self.web_probes_ok += 1
                    self.web_history_ms.append(rtt)
                return {"reachable": True, "rtt_ms": rtt, "status": self.web_last_status}
            except Exception as exc:
                last_err = str(exc)[:60]
        with self._lock:
            self.web_reachable = False
            self.web_last_status = f"offline/timeout ({last_err})"
            self.web_probes_err += 1
        return {"reachable": False, "rtt_ms": 0.0, "status": self.web_last_status}

    def _web_probe_loop(self) -> None:
        self._stop.wait(1.0)
        if not self._stop.is_set():
            self.probe_web_once()
        while not self._stop.is_set():
            self._stop.wait(self.poll_interval_s)
            if self._stop.is_set():
                break
            self.probe_web_once()

    def snapshot(self) -> dict[str, Any]:
        rx, tx = self.sample_network_rates()
        with self._lock:
            avg_rtt = round(statistics.mean(self.web_history_ms), 2) if self.web_history_ms else 0.0
            return {
                "net_rx_kbps": rx,
                "net_tx_kbps": tx,
                "web_rtt_ms": self.web_rtt_ms,
                "web_avg_rtt_ms": avg_rtt,
                "web_reachable": self.web_reachable,
                "web_status": self.web_last_status,
                "web_probes_ok": self.web_probes_ok,
                "web_probes_err": self.web_probes_err,
            }

    def stop(self) -> None:
        self._stop.set()


# =====================================================================
# 1. Persistent Reboot Settings Store
# =====================================================================

class PersistentSettingsStore:
    """Saves and restores program settings, rules, and playbook memory across reboots."""

    def __init__(self, filepath: str = "testbench_settings.json"):
        self.filepath = filepath
        self._lock = threading.Lock()

    def load(self) -> dict[str, Any]:
        with self._lock:
            if not os.path.exists(self.filepath):
                return {}
            try:
                with open(self.filepath, "r", encoding="utf-8") as f:
                    data = json.load(f)
                return data if isinstance(data, dict) else {}
            except Exception:
                return {}

    def save(self, state: dict[str, Any]) -> bool:
        with self._lock:
            try:
                parent = os.path.dirname(os.path.abspath(self.filepath))
                if parent:
                    os.makedirs(parent, exist_ok=True)
                tmp_path = self.filepath + ".tmp"
                with open(tmp_path, "w", encoding="utf-8") as f:
                    json.dump(state, f, indent=2)
                os.replace(tmp_path, self.filepath)
                return True
            except Exception:
                return False


# =====================================================================
# 2. Windows Copilot, Clipboard JSON/Text Watcher, Council & Prompt Evolution
# =====================================================================

class WindowsCopilotBridge:
    """
    Launches Windows Copilot / web Copilot, copies live diagnostic context,
    and runs a background Clipboard JSON/Text Listener for two-way handoff.
    """

    COPILOT_WEB_URL = "https://copilot.cloud.microsoft"

    def __init__(self) -> None:
        self._watch_until = 0.0
        self._last_seen_clipboard = ""
        self._on_json_callback: Callable[[dict[str, Any], str], None] | None = None
        self._on_text_callback: Callable[[str, str], None] | None = None
        self._lock = threading.Lock()
        self._stop = threading.Event()
        self._thread = threading.Thread(target=self._watch_loop, daemon=True)
        self._thread.start()

    def copy_to_clipboard(self, root: tk.Misc, text: str) -> None:
        try:
            root.clipboard_clear()
            root.clipboard_append(text)
            root.update()
            with self._lock:
                self._last_seen_clipboard = text.strip()
        except Exception:
            pass

    def arm_clipboard_watcher(
        self,
        root: tk.Misc,
        duration_s: float = 60.0,
        on_patch_detected: Callable[[dict[str, Any], str], None] | None = None,
        on_text_detected: Callable[[str, str], None] | None = None,
    ) -> None:
        try:
            cur = root.clipboard_get()
        except Exception:
            cur = ""
        with self._lock:
            self._last_seen_clipboard = (cur or "").strip()
            self._watch_until = time.monotonic() + max(5.0, duration_s)
            if on_patch_detected is not None:
                self._on_json_callback = on_patch_detected
            if on_text_detected is not None:
                self._on_text_callback = on_text_detected

    def poll_clipboard_once(self, root: tk.Misc) -> tuple[dict[str, Any], str] | None:
        with self._lock:
            if time.monotonic() > self._watch_until:
                return None
        try:
            raw = root.clipboard_get()
        except Exception:
            return None
        if not isinstance(raw, str):
            return None
        cleaned = raw.strip()
        with self._lock:
            if not cleaned or cleaned == self._last_seen_clipboard:
                return None
            self._last_seen_clipboard = cleaned
            cb_json = self._on_json_callback
            cb_txt = self._on_text_callback
        patch = extract_and_validate_patch(cleaned)
        if patch is not None and cb_json is not None:
            cb_json(patch, "clipboard_watcher")
            return patch, "clipboard_watcher"
        if cb_txt is not None and len(cleaned) >= 12 and not cleaned.startswith("MULTI-AI CONSENSUS PACKET"):
            cb_txt(cleaned[:600], "clipboard_web_tab")
        return None

    def _watch_loop(self) -> None:
        while not self._stop.is_set():
            self._stop.wait(1.0)

    def stop(self) -> None:
        self._stop.set()

    def open_copilot(self, root: tk.Misc, diagnostic_prompt: str) -> str:
        self.copy_to_clipboard(root, diagnostic_prompt)
        if sys.platform.startswith("win"):
            for uri in ("ms-copilot:", "copilot:"):
                try:
                    os.startfile(uri)  # type: ignore[attr-defined]
                    return f"Launched Windows Copilot ({uri}) & watching clipboard (60s)."
                except Exception:
                    continue
        webbrowser.open(self.COPILOT_WEB_URL)
        return "Opened Copilot web app & watching clipboard (60s)."


def extract_and_validate_patch(text: str) -> dict[str, Any] | None:
    """Extracts and validates an LLM tuning patch JSON object from raw text or markdown fences."""
    if not text:
        return None
    candidates: list[str] = []
    fenced = re.findall(r"```(?:json)?\s*(\{.*?\})\s*```", text, flags=re.DOTALL | re.IGNORECASE)
    candidates.extend(fenced)
    brace_matches = re.findall(r"\{[^{}]*(?:\{[^{}]*\}[^{}]*)?\}", text, flags=re.DOTALL)
    candidates.extend(brace_matches)

    allowed_keys = {
        "param",
        "delta",
        "reason",
        "ai_mix",
        "waveform",
        "ai_offset_delta_hz",
        "pipe_buffer_cap",
        "sched_quantum_ms",
        "cpu_gpu_pacing_bias",
        "channel_weight_gain",
        "custom_rule",
        "rationale",
    }
    valid_waves = {"sine_fm", "harmonic_step", "beat_pulse"}

    for cand in candidates:
        try:
            obj = json.loads(cand)
        except Exception:
            continue
        if not isinstance(obj, dict):
            continue
        if not (set(obj.keys()) & allowed_keys):
            continue
        patch: dict[str, Any] = {}
        if "param" in obj and "delta" in obj:
            try:
                patch["param"] = str(obj["param"])
                patch["delta"] = max(-0.5, min(0.5, float(obj["delta"])))
            except (TypeError, ValueError):
                pass
        if "ai_mix" in obj:
            try:
                patch["ai_mix"] = max(0.0, min(1.0, float(obj["ai_mix"])))
            except (TypeError, ValueError):
                pass
        if "waveform" in obj and str(obj["waveform"]) in valid_waves:
            patch["waveform"] = str(obj["waveform"])
        if "ai_offset_delta_hz" in obj:
            try:
                patch["ai_offset_delta_hz"] = max(-35.0, min(35.0, float(obj["ai_offset_delta_hz"])))
            except (TypeError, ValueError):
                pass
        for num_key, lo, hi in (
            ("pipe_buffer_cap", 150.0, 1600.0),
            ("sched_quantum_ms", 4.0, 80.0),
            ("cpu_gpu_pacing_bias", -0.5, 0.5),
            ("channel_weight_gain", 0.4, 2.2),
        ):
            if num_key in obj:
                try:
                    patch[num_key] = max(lo, min(hi, float(obj[num_key])))
                except (TypeError, ValueError):
                    pass
        if isinstance(obj.get("custom_rule"), dict):
            cr = dict(obj["custom_rule"])
            if "name" in cr:
                patch["custom_rule"] = cr
        if "reason" in obj:
            patch["reason"] = str(obj["reason"])[:140]
        if "rationale" in obj:
            patch["rationale"] = str(obj["rationale"])[:140]
        if patch:
            return patch
    return None


@dataclass
class PromptTemplateRecord:
    template_id: str
    header: str
    style: str
    uses: int = 0
    total_post_err: float = 0.0
    score: float = 0.5

    @property
    def avg_err(self) -> float:
        return self.total_post_err / max(1, self.uses)

    def to_dict(self) -> dict[str, Any]:
        return {
            "template_id": self.template_id,
            "header": self.header,
            "style": self.style,
            "uses": self.uses,
            "total_post_err": round(self.total_post_err, 5),
            "score": round(self.score, 4),
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> "PromptTemplateRecord":
        return cls(
            template_id=str(d.get("template_id", "tpl_0")),
            header=str(d.get("header", "Optimize latency and coherence.")),
            style=str(d.get("style", "concise_json")),
            uses=int(d.get("uses", 0)),
            total_post_err=float(d.get("total_post_err", 0.0)),
            score=float(d.get("score", 0.5)),
        )


class PromptEvolutionEngine:
    """Tracks prompt templates, scores them by post-apply prediction error, and mutates winners."""

    MUTATIONS = [
        "Focus strictly on minimizing p95_latency_ms and cpu_gpu_skew_ms while preserving resonance_lock >= 0.65.",
        "Prioritize throughput recovery under BURST_WAVE/SATURATION_CLIFF without exceeding pipe fill 0.80.",
        "Synthesize compact harmonic/phase adjustments and output valid JSON only.",
    ]

    def __init__(self) -> None:
        self.templates: list[PromptTemplateRecord] = [
            PromptTemplateRecord("tpl_stability", "Stabilize p95 latency, skew, and resonance_lock.", "stability_first", 1, 0.14, 0.62),
            PromptTemplateRecord("tpl_throughput", "Maximize throughput under burst/saturation with controlled buffer.", "throughput_first", 1, 0.18, 0.56),
        ]
        self._cursor = 0
        self._pending_eval_id: str | None = None

    def current_template(self) -> PromptTemplateRecord:
        best = max(self.templates, key=lambda t: t.score)
        if best.uses >= 2 and len(self.templates) < 6 and random.random() < 0.25:
            mut_text = random.choice(self.MUTATIONS)
            new_tpl = PromptTemplateRecord(
                template_id=f"tpl_mut_{len(self.templates)+1}",
                header=f"{best.header} {mut_text}",
                style=f"{best.style}_mut",
                uses=0,
                total_post_err=0.0,
                score=best.score,
            )
            self.templates.append(new_tpl)
            return new_tpl
        self._cursor += 1
        return best if (self._cursor % 3 != 0) else random.choice(self.templates)

    def mark_applied(self, template_id: str) -> None:
        self._pending_eval_id = template_id

    def record_outcome(self, prediction_error: float) -> None:
        if not self._pending_eval_id:
            return
        tid = self._pending_eval_id
        self._pending_eval_id = None
        for t in self.templates:
            if t.template_id == tid:
                t.uses += 1
                t.total_post_err += max(0.0, float(prediction_error))
                acc = max(0.0, min(1.0, 1.0 - t.avg_err))
                t.score = round(0.7 * t.score + 0.3 * acc, 4)
                break
        if len(self.templates) > 4:
            worst = min(self.templates, key=lambda x: x.score)
            if worst.uses >= 2:
                self.templates.remove(worst)


@dataclass
class CouncilEndpointConfig:
    role: str
    label: str
    endpoint: str = ""
    model: str = "llama3.2"
    api_key_env: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "role": self.role,
            "label": self.label,
            "endpoint": self.endpoint,
            "model": self.model,
            "api_key_env": self.api_key_env,
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any], fallback_role: str, fallback_label: str) -> "CouncilEndpointConfig":
        return cls(
            role=str(d.get("role", fallback_role)),
            label=str(d.get("label", fallback_label)),
            endpoint=str(d.get("endpoint", "")),
            model=str(d.get("model", "llama3.2")),
            api_key_env=str(d.get("api_key_env", "")),
        )


class WebLLMHelperBridge:
    """
    Supports opening Web LLM chat pages, calling OpenAI-compatible endpoints
    (including local Ollama and LM Studio servers), and running a 3-role
    Multi-LLM Council of Advisors (Architect, Overclocker, Arbiter).
    """

    PRESET_URLS = {
        "copilot_web": "https://copilot.cloud.microsoft",
        "chatgpt": "https://chatgpt.com",
        "claude": "https://claude.ai",
        "gemini": "https://gemini.google.com",
    }

    def __init__(
        self,
        target_url: str = "https://copilot.cloud.microsoft",
        api_endpoint: str = "http://localhost:11434/v1/chat/completions",
        api_key_env: str = "",
        default_model: str = "llama3.2",
    ):
        self.target_url = target_url
        self.api_endpoint = api_endpoint
        self.api_key_env = api_key_env
        self.default_model = default_model
        self.last_response = "Ready for Council debate, local LLM (Ollama/LM Studio) & keep-alive queries."
        self.last_council_summary: str = "Council idle."
        self.last_patch: dict[str, Any] = {}
        self.prompt_evolution = PromptEvolutionEngine()
        self.council_roles: dict[str, CouncilEndpointConfig] = {
            "architect": CouncilEndpointConfig("architect", "The Architect (Stability & Latency)", api_endpoint, default_model, api_key_env),
            "overclocker": CouncilEndpointConfig("overclocker", "The Overclocker (Throughput & Aggression)", api_endpoint, default_model, api_key_env),
            "arbiter": CouncilEndpointConfig("arbiter", "The Arbiter (Synthesis & JSON Action Patch)", api_endpoint, default_model, api_key_env),
        }

    def apply_local_preset(self, preset_name: str, target_role: str = "all") -> str:
        preset = LOCAL_LLM_PRESETS.get(preset_name)
        if not preset:
            return f"Unknown preset '{preset_name}'"
        ep = preset["endpoint"]
        mdl = preset["model"]
        env_var = preset["api_key_env"]
        if target_role in ("all", "api"):
            self.api_endpoint = ep
            self.default_model = mdl
            self.api_key_env = env_var
        if target_role in ("all", "architect", "overclocker", "arbiter"):
            roles_to_update = list(self.council_roles.keys()) if target_role == "all" else [target_role]
            for rk in roles_to_update:
                self.council_roles[rk].endpoint = ep
                self.council_roles[rk].model = mdl
                self.council_roles[rk].api_key_env = env_var
        return f"Applied '{preset_name}' ({mdl}) -> {ep or '[offline sim]'}"

    def open_web_llm(self, root: tk.Misc, prompt_text: str, url_override: str | None = None) -> str:
        url = (url_override or self.target_url).strip() or self.COPILOT_FALLBACK()
        try:
            root.clipboard_clear()
            root.clipboard_append(prompt_text)
            root.update()
        except Exception:
            pass
        webbrowser.open(url)
        return f"Opened {url} (prompt copied; clipboard listener active 60s)."

    @staticmethod
    def COPILOT_FALLBACK() -> str:
        return "https://copilot.cloud.microsoft"

    def _call_role_endpoint(self, cfg: CouncilEndpointConfig, system_prompt: str, user_prompt: str) -> str | None:
        ep = (cfg.endpoint or self.api_endpoint).strip()
        if not ep:
            return None
        key_env = cfg.api_key_env or self.api_key_env
        api_key = os.environ.get(key_env, "").strip() if key_env else ""
        headers = {"Content-Type": "application/json"}
        if api_key:
            headers["Authorization"] = f"Bearer {api_key}"
        body = json.dumps(
            {
                "model": cfg.model or self.default_model or "llama3.2",
                "messages": [
                    {"role": "system", "content": system_prompt},
                    {"role": "user", "content": user_prompt},
                ],
                "max_tokens": 260,
                "temperature": 0.3,
            }
        ).encode("utf-8")
        req = urllib.request.Request(ep, data=body, headers=headers, method="POST")
        try:
            with urllib.request.urlopen(req, timeout=8.0) as resp:
                raw = json.loads(resp.read().decode("utf-8", errors="replace"))
            return str(raw.get("choices", [{}])[0].get("message", {}).get("content", "")).strip()
        except Exception:
            return None

    def query_openai_compatible_api(self, prompt_text: str, model: str | None = None) -> str:
        tpl = self.prompt_evolution.current_template()
        self.prompt_evolution.mark_applied(tpl.template_id)
        enriched = f"[{tpl.template_id}] {tpl.header}\n{prompt_text}"
        cfg = CouncilEndpointConfig("advisor", "Advisor", self.api_endpoint, model or self.default_model, self.api_key_env)
        remote = self._call_role_endpoint(
            cfg,
            "You are a concise systems control advisor. Return actionable advice and valid JSON patch when helpful.",
            enriched,
        )
        if remote:
            self.last_response = remote[:280]
            return self.last_response
        if not self.api_endpoint.strip():
            self.last_response = "No local/API endpoint set; pick Ollama/LM Studio preset or use Copilot."
            return self.last_response
        self.last_response = f"[{tpl.template_id}] Endpoint unreachable; local fallback: keep pipe_buffer_cap >= 650 and ai_mix ~0.50."
        return self.last_response

    def deliberate_council(
        self,
        context_packet: dict[str, Any],
        failed_rules_feedback: list[str],
        research_notes: list[str],
    ) -> tuple[dict[str, Any], str]:
        tpl = self.prompt_evolution.current_template()
        self.prompt_evolution.mark_applied(tpl.template_id)

        regime = str(context_packet.get("regime", "STEADY"))
        p95 = float(context_packet.get("p95_lat_ms", 0.0))
        skew = float(context_packet.get("skew_ms", 0.0))
        fill = float(context_packet.get("pipe_fill", 0.0))
        cur_mix = float(context_packet.get("ai_mix", 0.45))
        cur_cap = float(context_packet.get("pipe_buffer_cap", 600.0))
        cot_tail = str(context_packet.get("cot_summary", ""))[-260:]

        arch_prompt = (
            f"{tpl.header}\nRole: The Architect (Stability & Latency).\n"
            f"State: regime={regime}, p95={p95:.1f}ms, skew={skew:.2f}ms, fill={fill:.0%}, cap={cur_cap:.0f}, mix={cur_mix:.2f}.\n"
            f"CoT: {cot_tail}"
        )
        over_prompt = (
            f"{tpl.header}\nRole: The Overclocker (Throughput & Aggression).\n"
            f"State: regime={regime}, p95={p95:.1f}ms, fill={fill:.0%}, mix={cur_mix:.2f}.\n"
            f"Research: {'; '.join(research_notes[:2]) or 'none'}"
        )

        arch_out = self._call_role_endpoint(
            self.council_roles["architect"],
            "Optimize low p95 latency, resonance_lock stability, and safe buffer caps.",
            arch_prompt,
        )
        over_out = self._call_role_endpoint(
            self.council_roles["overclocker"],
            "Maximize throughput, ai_mix, channel_weight_gain, and responsive waveforms.",
            over_prompt,
        )

        arb_prompt = (
            f"Synthesize a single JSON patch with keys from [ai_mix, waveform, ai_offset_delta_hz, pipe_buffer_cap, channel_weight_gain, rationale].\n"
            f"Architect: {arch_out or 'dampen skew, cap buffer growth'}\n"
            f"Overclocker: {over_out or 'push throughput & harmonic agility'}\n"
            f"Failed rules to avoid: {'; '.join(failed_rules_feedback[-2:]) or 'none'}"
        )
        arb_out = self._call_role_endpoint(
            self.council_roles["arbiter"],
            "Output a balanced JSON action patch for a real-time frequency scheduler.",
            arb_prompt,
        )

        parsed_patch = extract_and_validate_patch(arb_out or "")
        if parsed_patch:
            patch = parsed_patch
        else:
            if regime == "SATURATION_CLIFF" or p95 > 110.0 or skew > 6.5:
                patch = {
                    "ai_mix": round(max(0.20, min(0.85, cur_mix - 0.06)), 2),
                    "waveform": "harmonic_step" if skew > 6.5 else "sine_fm",
                    "ai_offset_delta_hz": -8.0 if p95 > 110.0 else -4.0,
                    "pipe_buffer_cap": min(1600.0, cur_cap + 120.0),
                    "channel_weight_gain": 1.15,
                    "rationale": f"Arbiter balanced {regime} (p95={p95:.0f}ms, skew={skew:.1f}ms)",
                }
            else:
                patch = {
                    "ai_mix": round(max(0.25, min(0.90, cur_mix + 0.08)), 2),
                    "waveform": "beat_pulse" if regime == "BURST_WAVE" else "sine_fm",
                    "ai_offset_delta_hz": 5.0,
                    "pipe_buffer_cap": min(1600.0, cur_cap + 50.0),
                    "channel_weight_gain": 1.35,
                    "rationale": f"Arbiter boosted {regime} throughput",
                }

        self.last_patch = patch
        self.last_council_summary = (
            f"[{tpl.template_id}] Arch({'live' if arch_out else 'sim'}) + Over({'live' if over_out else 'sim'}) "
            f"-> Arbiter patch: mix={patch.get('ai_mix')} wave={patch.get('waveform')} cap={patch.get('pipe_buffer_cap')}"
        )
        self.last_response = self.last_council_summary[:280]
        return patch, self.last_council_summary


# =====================================================================
# 2B. Local Collaborator Auto-Scanner & Specialty Swarm Broadcaster
# =====================================================================

@dataclass
class CollaboratorNode:
    node_id: str
    name: str
    collab_type: str
    endpoint_or_url: str
    model: str = ""
    api_key_env: str = ""
    status: str = "Standby"
    latency_ms: float = 0.0
    selected: bool = True
    details: str = ""


@dataclass
class SwarmReply:
    timestamp: str
    node_name: str
    collab_type: str
    persona: str
    latency_ms: float
    content: str
    patch: dict[str, Any] | None = None
    specialty_route: str = "general"


class LocalLLMScanner:
    """
    Non-blocking scanner for local inference ports (Ollama, LM Studio, llama.cpp/LocalAI,
    TextGen WebUI, GPT4All), installed CLI tools, environment API keys, and local mesh peers.
    """

    LOCAL_PORTS: list[tuple[int, str, str]] = [
        (11434, "Ollama", "/api/tags"),
        (1234, "LM Studio", "/v1/models"),
        (8080, "llama.cpp / LocalAI", "/v1/models"),
        (5000, "Text Gen WebUI", "/v1/models"),
        (4891, "GPT4All", "/v1/models"),
    ]

    CLI_BINARIES: list[tuple[str, str]] = [
        ("ollama", "Ollama CLI"),
        ("llm", "SimonW LLM CLI"),
        ("gemini", "Gemini CLI"),
        ("gh", "GitHub CLI (Copilot)"),
        ("aichat", "AIChat CLI"),
    ]

    CLOUD_PROVIDERS: list[tuple[str, str, str, str, str]] = [
        ("cloud_gemini", "Google Gemini API", "Cloud API", "https://generativelanguage.googleapis.com", "gemini-2.5-flash"),
        ("cloud_openai", "OpenAI / ChatGPT API", "Cloud API", "https://api.openai.com/v1", "gpt-4o-mini"),
        ("cloud_anthropic", "Anthropic Claude API", "Cloud API", "https://api.anthropic.com/v1", "claude-sonnet-4-5"),
        ("cloud_openrouter", "OpenRouter Multi-Model", "Cloud API", "https://openrouter.ai/api/v1", "openrouter/free"),
        ("cloud_groq", "Groq Fast Inference", "Cloud API", "https://api.groq.com/openai/v1", "llama-3.3-70b-versatile"),
    ]

    CLOUD_ENV_KEYS: dict[str, str] = {
        "cloud_gemini": "GEMINI_API_KEY",
        "cloud_openai": "OPENAI_API_KEY",
        "cloud_anthropic": "ANTHROPIC_API_KEY",
        "cloud_openrouter": "OPENROUTER_API_KEY",
        "cloud_groq": "GROQ_API_KEY",
    }

    WEB_COLLABORATORS: list[tuple[str, str, str]] = [
        ("web_gemini", "Gemini Web", "https://gemini.google.com/"),
        ("web_aistudio", "Google AI Studio", "https://aistudio.google.com/"),
        ("web_copilot", "Microsoft Copilot", "https://copilot.cloud.microsoft/"),
        ("web_chatgpt", "ChatGPT Web", "https://chatgpt.com/"),
        ("web_claude", "Claude Web", "https://claude.ai/"),
    ]

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self.nodes: dict[str, CollaboratorNode] = {}
        self.last_scan_summary: str = "Not scanned yet."
        self.scanning: bool = False
        self._seed_defaults()

    def _seed_defaults(self) -> None:
        with self._lock:
            for nid, name, ctype, url, model in self.CLOUD_PROVIDERS:
                env_k = self.CLOUD_ENV_KEYS.get(nid, "")
                has_key = bool(os.environ.get(env_k, "").strip())
                self.nodes[nid] = CollaboratorNode(
                    node_id=nid,
                    name=name,
                    collab_type=ctype,
                    endpoint_or_url=url,
                    model=model,
                    api_key_env=env_k,
                    status="Online" if has_key else "Standby",
                    selected=has_key,
                    details=f"env:{env_k} {'set' if has_key else 'unset'}",
                )
            for nid, name, url in self.WEB_COLLABORATORS:
                self.nodes[nid] = CollaboratorNode(
                    node_id=nid,
                    name=name,
                    collab_type="Web Tab",
                    endpoint_or_url=url,
                    status="Standby",
                    selected=(nid in ("web_gemini", "web_aistudio", "web_copilot")),
                    details="Browser tab broadcast target",
                )

    def _probe_http_json(self, url: str, timeout_s: float = 0.35) -> tuple[dict[str, Any] | None, float]:
        t0 = time.perf_counter()
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "TestBenchScanner/1.0"})
            with urllib.request.urlopen(req, timeout=timeout_s) as resp:
                raw = resp.read(32768).decode("utf-8", errors="replace")
            lat = round((time.perf_counter() - t0) * 1000.0, 1)
            return json.loads(raw), lat
        except Exception:
            return None, 0.0

    def scan_all(self, own_mesh_port: int = 8765) -> list[CollaboratorNode]:
        with self._lock:
            if self.scanning:
                return list(self.nodes.values())
            self.scanning = True

        try:
            discovered: dict[str, CollaboratorNode] = {}

            for port, label, probe_path in self.LOCAL_PORTS:
                base_url = f"http://127.0.0.1:{port}"
                data, lat = self._probe_http_json(base_url + probe_path, timeout_s=0.35)
                if data is None:
                    continue
                models: list[str] = []
                if isinstance(data.get("models"), list):
                    for m in data["models"]:
                        if isinstance(m, dict) and m.get("name"):
                            models.append(str(m["name"]))
                elif isinstance(data.get("data"), list):
                    for m in data["data"]:
                        if isinstance(m, dict) and m.get("id"):
                            models.append(str(m["id"]))
                if not models:
                    models = ["default-local-model"]

                chat_ep = base_url if port == 11434 else f"{base_url}/v1/chat/completions"
                ctype = "Local Ollama" if port == 11434 else ("LM Studio" if port == 1234 else "Local Server")
                for m_name in models[:8]:
                    nid = f"local_{port}_{m_name}"
                    discovered[nid] = CollaboratorNode(
                        node_id=nid,
                        name=f"{label}: {m_name}",
                        collab_type=ctype,
                        endpoint_or_url=chat_ep,
                        model=m_name,
                        status="Online",
                        latency_ms=lat,
                        selected=True,
                        details=f"127.0.0.1:{port}",
                    )

            running_procs: set[str] = set()
            if psutil is not None:
                try:
                    for p in psutil.process_iter(["name"]):
                        pname = (p.info.get("name") or "").lower()
                        if pname:
                            running_procs.add(pname)
                except Exception:
                    pass

            for bin_name, friendly in self.CLI_BINARIES:
                found_path = shutil.which(bin_name)
                proc_active = any(bin_name in rp for rp in running_procs)
                if found_path or proc_active:
                    nid = f"cli_{bin_name}"
                    discovered[nid] = CollaboratorNode(
                        node_id=nid,
                        name=friendly,
                        collab_type="CLI Tool",
                        endpoint_or_url=found_path or bin_name,
                        model=bin_name,
                        status="Online" if proc_active else "Standby",
                        latency_ms=1.0,
                        selected=False,
                        details="Running process" if proc_active else f"PATH: {os.path.basename(found_path or bin_name)}",
                    )

            for nid, name, ctype, url, model in self.CLOUD_PROVIDERS:
                env_k = self.CLOUD_ENV_KEYS.get(nid, "")
                has_key = bool(os.environ.get(env_k, "").strip())
                prev_sel = self.nodes.get(nid).selected if nid in self.nodes else has_key
                discovered[nid] = CollaboratorNode(
                    node_id=nid,
                    name=name,
                    collab_type=ctype,
                    endpoint_or_url=url,
                    model=model,
                    api_key_env=env_k,
                    status="Online" if has_key else "Standby",
                    latency_ms=0.0,
                    selected=prev_sel if has_key else False,
                    details=f"env:{env_k} {'set' if has_key else 'unset'}",
                )

            for nid, name, url in self.WEB_COLLABORATORS:
                prev_sel = (
                    self.nodes.get(nid).selected
                    if nid in self.nodes
                    else (nid in ("web_gemini", "web_aistudio", "web_copilot"))
                )
                discovered[nid] = CollaboratorNode(
                    node_id=nid,
                    name=name,
                    collab_type="Web Tab",
                    endpoint_or_url=url,
                    status="Standby",
                    selected=prev_sel,
                    details="Browser tab broadcast target",
                )

            for p_port in range(8765, 8776):
                data, lat = self._probe_http_json(f"http://127.0.0.1:{p_port}/sync", timeout_s=0.25)
                if data is not None:
                    nid = f"mesh_{p_port}"
                    is_self = (p_port == own_mesh_port)
                    discovered[nid] = CollaboratorNode(
                        node_id=nid,
                        name=f"Mesh Peer :{p_port}" + (" (Self)" if is_self else ""),
                        collab_type="Mesh Peer",
                        endpoint_or_url=f"http://127.0.0.1:{p_port}/sync",
                        status="Online",
                        latency_ms=lat,
                        selected=not is_self,
                        details=f"rules={len(data.get('custom_rules', []))}",
                    )

            with self._lock:
                for k, v in self.nodes.items():
                    if k.startswith("custom_"):
                        discovered[k] = v
                self.nodes = discovered
                online_cnt = sum(1 for n in self.nodes.values() if n.status == "Online")
                self.last_scan_summary = f"Scanned machine & providers: {online_cnt} Online / {len(self.nodes)} Total nodes"
                return list(self.nodes.values())
        finally:
            with self._lock:
                self.scanning = False

    def list_nodes(self) -> list[CollaboratorNode]:
        with self._lock:
            return list(self.nodes.values())

    def toggle_selected(self, node_id: str) -> bool:
        with self._lock:
            node = self.nodes.get(node_id)
            if not node:
                return False
            node.selected = not node.selected
            return node.selected

    def add_custom_node(self, name: str, endpoint_or_url: str, model: str = "default", collab_type: str = "Local Server") -> CollaboratorNode:
        clean_name = name.strip() or "Custom Collaborator"
        clean_url = endpoint_or_url.strip() or "http://127.0.0.1:8080/v1/chat/completions"
        nid = f"custom_{int(time.time() * 1000)}_{random.randint(100, 999)}"
        node = CollaboratorNode(
            node_id=nid,
            name=clean_name,
            collab_type=collab_type,
            endpoint_or_url=clean_url,
            model=model.strip() or "default",
            status="Online",
            selected=True,
            details="User-registered endpoint",
        )
        with self._lock:
            self.nodes[nid] = node
        return node


class SwarmBroadcaster:
    """
    Fans out prompts concurrently across collaborators, cognitive personas, and
    specialty routes (latency -> fast local, synthesis -> cloud/web, chaos -> red-team).
    """

    PERSONAS: list[tuple[str, str]] = [
        ("Systems Engineer", "Focus on deterministic queue stability, low p95 latency, and bounded memory."),
        ("Frequency Physicist", "Focus on harmonic phase alignment, beat cancellation, and resonance_lock."),
        ("Chaos Tester", "Look for hidden failure modes, burst amplification, and edge-case brittleness."),
        ("Latency Skeptic", "Challenge overly complex changes and favor minimal, fast-settling adjustments."),
        ("Throughput Optimizer", "Maximize channel drain efficiency and adaptive bandwidth utilization."),
        ("Synthesizer", "Unify competing trade-offs into a concrete, verifiable JSON parameter patch."),
    ]

    def __init__(self, scanner: LocalLLMScanner) -> None:
        self.scanner = scanner
        self.feed: deque[SwarmReply] = deque(maxlen=120)
        self.consensus_summary: str = "Ready to broadcast to local LLMs, cloud APIs, mesh peers, and web tabs."
        self.merged_patch: dict[str, Any] | None = None
        self.broadcast_count: int = 0
        self.active_workers: int = 0
        self.auto_route_by_specialty: bool = True
        self.last_routing_plan: str = "Specialty router ready."
        self._lock = threading.Lock()

    def build_web_consensus_packet(self, user_prompt: str, telemetry_ctx: str) -> str:
        return (
            "MULTI-AI CONSENSUS PACKET (Reply with concise insights + optional JSON tuning block)\n"
            f"Question/Task: {user_prompt}\n"
            f"Live Telemetry: {telemetry_ctx}\n"
            'Optional JSON Patch Schema: {"param": "damping_factor", "delta": 0.03, "reason": "..."}'
        )

    def _select_specialty_assignments(
        self,
        selected: list[CollaboratorNode],
        mult: int,
    ) -> list[tuple[CollaboratorNode, str, str, str]]:
        local_nodes = [n for n in selected if n.collab_type in ("Local Ollama", "LM Studio", "Local Server")]
        local_nodes.sort(key=lambda n: n.latency_ms if n.latency_ms > 0 else 9999.0)
        cloud_nodes = [n for n in selected if n.collab_type == "Cloud API"]
        mesh_nodes = [n for n in selected if n.collab_type == "Mesh Peer"]

        assignments: list[tuple[CollaboratorNode, str, str, str]] = []
        p_idx = 0

        if self.auto_route_by_specialty:
            if local_nodes:
                fast_local = local_nodes[0]
                for _ in range(mult):
                    pname, pdir = self.PERSONAS[p_idx % len(self.PERSONAS)]
                    p_idx += 1
                    assignments.append((fast_local, pname, f"[FAST_LATENCY_ROUTE] {pdir}", "latency_fast_local"))
            if cloud_nodes:
                for cn in cloud_nodes:
                    for _ in range(max(1, mult // 2)):
                        pname, pdir = self.PERSONAS[p_idx % len(self.PERSONAS)]
                        p_idx += 1
                        assignments.append((cn, pname, f"[ARCHITECTURAL_RULE_SYNTHESIS] {pdir}", "rule_synthesis_cloud"))
            chaos_target = (local_nodes[-1] if local_nodes else (mesh_nodes[0] if mesh_nodes else selected[0]))
            assignments.append((
                chaos_target,
                "Chaos Tester",
                "[ADVERSARIAL_CHAOS_PROBE] Inject worst-case burst/jitter critique and propose defensive patch.",
                "adversarial_chaos",
            ))
            existing_pairs = {(a[0].node_id, a[1]) for a in assignments}
            for node in selected:
                copies = mult if node.collab_type != "Mesh Peer" else 1
                for _ in range(copies):
                    pname, pdir = self.PERSONAS[p_idx % len(self.PERSONAS)]
                    p_idx += 1
                    if (node.node_id, pname) not in existing_pairs:
                        assignments.append((node, pname, pdir, "general_swarm"))
                        existing_pairs.add((node.node_id, pname))
            self.last_routing_plan = (
                f"Routed {len(assignments)} streams: fast_local={local_nodes[0].name if local_nodes else 'fallback'}, "
                f"cloud_synth={len(cloud_nodes)} nodes, chaos={chaos_target.name}"
            )
            return assignments

        for node in selected:
            copies = mult if node.collab_type != "Mesh Peer" else 1
            for _ in range(copies):
                pname, pdir = self.PERSONAS[p_idx % len(self.PERSONAS)]
                p_idx += 1
                assignments.append((node, pname, pdir, "general_swarm"))
        self.last_routing_plan = f"Uniform broadcast across {len(assignments)} streams."
        return assignments

    def _query_single_stream(
        self,
        node: CollaboratorNode,
        persona_name: str,
        persona_directive: str,
        user_prompt: str,
        telemetry_ctx: str,
        fallback_snap: dict[str, Any],
        specialty_route: str = "general_swarm",
    ) -> SwarmReply:
        t0 = time.perf_counter()
        full_user = f"{user_prompt}\n{telemetry_ctx}" if telemetry_ctx else user_prompt
        sys_msg = (
            f"You are {persona_name} collaborating in a real-time multi-AI swarm. {persona_directive} "
            "Be concise (2-3 sentences max) and optionally include a JSON patch block."
        )
        reply_text = ""

        if node.collab_type in ("Local Ollama", "LM Studio", "Local Server", "Cloud API"):
            api_key = os.environ.get(node.api_key_env, "").strip() if node.api_key_env else ""
            headers = {"Content-Type": "application/json"}
            if api_key:
                headers["Authorization"] = f"Bearer {api_key}"

            if node.collab_type == "Local Ollama" and not node.endpoint_or_url.endswith("/v1/chat/completions"):
                url = node.endpoint_or_url.rstrip("/") + "/api/generate"
                payload = {
                    "model": node.model or "llama3.2",
                    "prompt": f"{sys_msg}\n\n{full_user}",
                    "stream": False,
                }
            elif node.node_id == "cloud_gemini":
                model_q = urllib.parse.quote(node.model or "gemini-2.5-flash")
                url = (
                    f"{node.endpoint_or_url.rstrip('/')}/v1beta/models/"
                    f"{model_q}:generateContent?key={urllib.parse.quote(api_key)}"
                )
                payload = {
                    "system_instruction": {"parts": [{"text": sys_msg}]},
                    "contents": [{"parts": [{"text": full_user}]}],
                }
            elif node.node_id == "cloud_anthropic":
                url = node.endpoint_or_url.rstrip("/") + "/messages"
                headers["x-api-key"] = api_key
                headers["anthropic-version"] = "2023-06-01"
                payload = {
                    "model": node.model or "claude-sonnet-4-5",
                    "max_tokens": 220,
                    "system": sys_msg,
                    "messages": [{"role": "user", "content": full_user}],
                }
            else:
                url = (
                    node.endpoint_or_url.rstrip("/")
                    if node.endpoint_or_url.rstrip("/").endswith("/chat/completions")
                    else node.endpoint_or_url.rstrip("/") + "/chat/completions"
                )
                payload = {
                    "model": node.model or "default",
                    "messages": [
                        {"role": "system", "content": sys_msg},
                        {"role": "user", "content": full_user},
                    ],
                    "max_tokens": 220,
                    "temperature": 0.4,
                }

            req = urllib.request.Request(
                url,
                data=json.dumps(payload).encode("utf-8"),
                headers=headers,
                method="POST",
            )
            try:
                with urllib.request.urlopen(req, timeout=8.0) as resp:
                    raw = json.loads(resp.read().decode("utf-8", errors="replace"))
                if "response" in raw:
                    reply_text = str(raw.get("response", "")).strip()
                elif "choices" in raw and raw["choices"]:
                    reply_text = str(raw["choices"][0].get("message", {}).get("content", "")).strip()
                elif "candidates" in raw and raw["candidates"]:
                    parts = raw["candidates"][0].get("content", {}).get("parts", [])
                    reply_text = " ".join(str(p.get("text", "")) for p in parts if isinstance(p, dict)).strip()
                elif "content" in raw and isinstance(raw["content"], list):
                    reply_text = " ".join(str(b.get("text", "")) for b in raw["content"] if isinstance(b, dict)).strip()
            except Exception as exc:
                reply_text = f"{self._heuristic_persona_reply(persona_name, fallback_snap)} (note: {str(exc)[:75]})"

        elif node.collab_type == "CLI Tool":
            if node.model == "llm" and shutil.which("llm"):
                try:
                    proc = subprocess.run(
                        ["llm", "-s", sys_msg, full_user[:800]],
                        capture_output=True,
                        text=True,
                        timeout=8.0,
                    )
                    reply_text = (proc.stdout or proc.stderr or "").strip()[:380]
                except Exception as exc:
                    reply_text = f"{self._heuristic_persona_reply(persona_name, fallback_snap)} (CLI note: {exc})"
            else:
                reply_text = self._heuristic_persona_reply(persona_name, fallback_snap)

        elif node.collab_type == "Mesh Peer":
            try:
                with urllib.request.urlopen(node.endpoint_or_url, timeout=1.5) as resp:
                    peer_data = json.loads(resp.read().decode("utf-8", errors="replace"))
                n_rules = len(peer_data.get("custom_rules", []))
                reply_text = f"[{persona_name}] Mesh peer active with {n_rules} rules; weights synced."
            except Exception:
                reply_text = self._heuristic_persona_reply(persona_name, fallback_snap)

        else:
            reply_text = self._heuristic_persona_reply(persona_name, fallback_snap)

        lat_ms = round((time.perf_counter() - t0) * 1000.0, 1)
        node.latency_ms = lat_ms
        patch = extract_and_validate_patch(reply_text)
        return SwarmReply(
            timestamp=time.strftime("%H:%M:%S"),
            node_name=node.name,
            collab_type=node.collab_type,
            persona=persona_name,
            latency_ms=lat_ms,
            content=reply_text[:450] or "(empty response)",
            patch=patch,
            specialty_route=specialty_route,
        )

    def _heuristic_persona_reply(self, persona: str, snap: dict[str, Any]) -> str:
        res_lock = float(snap.get("resonance_lock", snap.get("res_lock", 0.88)))
        pred_err = float(snap.get("pred_err", 0.14))
        if persona in ("Systems Engineer", "Latency Skeptic"):
            if pred_err > 0.25:
                return json.dumps({"param": "damping_factor", "delta": 0.03, "reason": "Stabilize elevated pred_err"})
            return json.dumps({"param": "lr", "delta": -0.01, "reason": "Tighten steady-state convergence"})
        if persona in ("Frequency Physicist", "Throughput Optimizer"):
            if res_lock > 0.90:
                return json.dumps({"param": "lr", "delta": 0.02, "reason": "Strong resonance lock; adapt faster"})
            return json.dumps({"param": "damping_factor", "delta": -0.02, "reason": "Allow phase recovery"})
        return json.dumps({"param": "chaos_injection_prob", "delta": 0.01, "reason": "Probe edge resilience"})

    def broadcast_async(
        self,
        user_prompt: str,
        telemetry_ctx: str,
        latest_snap: dict[str, Any],
        crowd_multiplier: int = 2,
        on_reply: Callable[[SwarmReply], None] | None = None,
        on_complete: Callable[[str, dict[str, Any] | None], None] | None = None,
        shadow_verifier: Callable[[dict[str, Any]], tuple[bool, float]] | None = None,
    ) -> int:
        selected = [
            n for n in self.scanner.list_nodes()
            if n.selected and n.status == "Online" and n.collab_type != "Web Tab"
        ]
        if not selected:
            selected = [
                CollaboratorNode(
                    node_id="local_swarm_hive",
                    name="Local Swarm Hive",
                    collab_type="Mesh Peer",
                    endpoint_or_url="http://127.0.0.1:8765/sync",
                    status="Online",
                    selected=True,
                )
            ]

        mult = max(1, min(10, int(crowd_multiplier)))
        tasks = self._select_specialty_assignments(selected, mult)

        with self._lock:
            self.broadcast_count += 1
            self.active_workers = len(tasks)
            self.consensus_summary = f"Broadcasting across {len(tasks)} routed streams ({len(selected)} nodes)..."

        def _worker() -> None:
            replies: list[SwarmReply] = []
            max_workers = min(24, max(2, len(tasks)))
            with ThreadPoolExecutor(max_workers=max_workers) as pool:
                fut_map = {
                    pool.submit(self._query_single_stream, nd, pn, pd, user_prompt, telemetry_ctx, latest_snap, rt): (nd, pn, rt)
                    for nd, pn, pd, rt in tasks
                }
                for fut in as_completed(fut_map):
                    try:
                        rep = fut.result()
                    except Exception as exc:
                        nd, pn, rt = fut_map[fut]
                        rep = SwarmReply(
                            timestamp=time.strftime("%H:%M:%S"),
                            node_name=nd.name,
                            collab_type=nd.collab_type,
                            persona=pn,
                            latency_ms=0.0,
                            content=f"Stream error: {exc}",
                            specialty_route=rt,
                        )
                    replies.append(rep)
                    with self._lock:
                        self.feed.appendleft(rep)
                        self.active_workers = max(0, self.active_workers - 1)
                    if on_reply is not None:
                        on_reply(rep)

            merged = self._distill_consensus_patch(replies, shadow_verifier=shadow_verifier)
            avg_lat = round(statistics.mean(r.latency_ms for r in replies), 1) if replies else 0.0
            snippets = [r.content for r in replies if not r.content.startswith("Stream error")][:3]
            win_tag = " [ShadowDelta-Verified]" if merged and merged.get("_shadow_verified") else ""
            summary = (
                f"Consensus{win_tag} ({len(replies)} replies, avg {avg_lat}ms): "
                + (" | ".join(s[:110] for s in snippets) if snippets else "Completed.")
            )
            with self._lock:
                self.merged_patch = merged
                self.consensus_summary = summary
                self.active_workers = 0
            if on_complete is not None:
                on_complete(summary, merged)

        threading.Thread(target=_worker, daemon=True).start()
        return len(tasks)

    def _distill_consensus_patch(
        self,
        replies: list[SwarmReply],
        shadow_verifier: Callable[[dict[str, Any]], tuple[bool, float]] | None = None,
    ) -> dict[str, Any] | None:
        patches = [r.patch for r in replies if r.patch]
        if not patches:
            return None
        candidate: dict[str, Any] | None = None
        param_votes: dict[str, list[float]] = {}
        reasons: list[str] = []
        for p in patches:
            if "param" in p and "delta" in p:
                param_votes.setdefault(str(p["param"]), []).append(float(p["delta"]))
            if p.get("reason"):
                reasons.append(str(p["reason"]))
        if param_votes:
            top_param, deltas = max(param_votes.items(), key=lambda kv: len(kv[1]))
            candidate = {
                "param": top_param,
                "delta": round(statistics.mean(deltas), 4),
                "reason": reasons[0] if reasons else f"Consensus across {len(deltas)} vote(s)",
            }
        else:
            merged: dict[str, Any] = {"rationale": f"Distilled from {len(patches)} patch(es)"}
            for k in ("ai_mix", "ai_offset_delta_hz", "pipe_buffer_cap", "sched_quantum_ms", "cpu_gpu_pacing_bias", "channel_weight_gain"):
                vals = [float(p[k]) for p in patches if k in p]
                if vals:
                    merged[k] = round(statistics.mean(vals), 3)
            candidate = merged

        if candidate and shadow_verifier is not None:
            won, gain = shadow_verifier(candidate)
            candidate["_shadow_verified"] = bool(won)
            candidate["_shadow_gain"] = round(gain, 4)
            if not won:
                return None
        return candidate


# =====================================================================
# 3. Unusual Activity Detector & Random Screen Glyph Indicator
# =====================================================================

@dataclass
class AnomalyAlert:
    active: bool
    glyph: str
    score: float
    reason: str
    expires_at: float


class UnusualActivityDetector:
    GLYPHS = ("⚡", "◈", "✦", "Ω", "⌘", "❖", "✶", "¤", "⌬", "✺")

    def __init__(self, hold_duration_s: float = 1.6):
        self.hold_duration_s = hold_duration_s
        self._lat_hist: deque[float] = deque(maxlen=40)
        self._push_hist: deque[int] = deque(maxlen=25)
        self.current_alert = AnomalyAlert(False, "", 0.0, "Normal stream", 0.0)
        self.total_anomalies = 0
        self.newly_triggered_this_step = False

    def reset(self) -> None:
        self._lat_hist.clear()
        self._push_hist.clear()
        self.current_alert = AnomalyAlert(False, "", 0.0, "Normal stream", 0.0)
        self.total_anomalies = 0
        self.newly_triggered_this_step = False

    def observe(
        self,
        now_mono: float,
        pushed_delta: int,
        avg_lat_ms: float,
        p95_lat_ms: float,
        fill_ratio: float,
        max_freq_gap_hz: float,
        high_prio_seen: bool,
        change_point_alert: bool = False,
    ) -> AnomalyAlert:
        self.newly_triggered_this_step = False
        self._push_hist.append(pushed_delta)
        if avg_lat_ms > 0.0:
            self._lat_hist.append(avg_lat_ms)

        med_push = statistics.median(self._push_hist) if len(self._push_hist) >= 4 else 12.0
        med_lat = statistics.median(self._lat_hist) if len(self._lat_hist) >= 4 else max(1.0, avg_lat_ms)

        reasons: list[str] = []
        severity = 0.0

        if high_prio_seen or (pushed_delta > max(24, med_push * 2.5)):
            reasons.append(f"spike/burst(+{pushed_delta})")
            severity += 0.45
        if p95_lat_ms > max(80.0, med_lat * 2.2):
            reasons.append(f"p95_lat={p95_lat_ms:.0f}ms")
            severity += 0.35
        if fill_ratio > 0.85:
            reasons.append(f"pipe={fill_ratio:.0%}")
            severity += 0.30
        if max_freq_gap_hz > 65.0:
            reasons.append(f"freq_gap={max_freq_gap_hz:.0f}Hz")
            severity += 0.25
        if change_point_alert:
            reasons.append("ph_changepoint")
            severity += 0.25

        if reasons and severity >= 0.40:
            if not self.current_alert.active or now_mono >= self.current_alert.expires_at - 0.3:
                self.total_anomalies += 1
                self.newly_triggered_this_step = True
            glyph = random.choice(self.GLYPHS)
            self.current_alert = AnomalyAlert(
                active=True,
                glyph=glyph,
                score=round(min(1.0, severity), 2),
                reason=", ".join(reasons),
                expires_at=now_mono + self.hold_duration_s,
            )
        elif self.current_alert.active and now_mono >= self.current_alert.expires_at:
            self.current_alert = AnomalyAlert(False, "", 0.0, "Normal stream", 0.0)

        return self.current_alert


# =====================================================================
# 3B. Causal Phase-Folding & Retrocausal Shadow Entanglement (CPFR)
# =====================================================================

@dataclass
class PhaseSnapshot12Tick:
    captured_at: float
    regime: str
    reason: str
    frames: list[dict[str, Any]]


class CausalPhaseFoldingCrystal:
    """
    Treats the frequency bank, channel weights, and CHCR shadow states as a coupled
    phase-space crystal:
      - Computes pairwise heterodyne beat frequencies |f_sys - f_ai| across the 4
        generator streams and anticipates destructive resonance collisions 4-8 steps early.
      - Stores compressed 12-tick failure/spike snapshots and runs time-reversed
        residual replay during calm ticks (IDLE / STEADY) to refine weights offline.
    """

    STREAM_NAMES = (
        "sched_quantum_ms",
        "cpu_gpu_pacing_bias",
        "forecast_horizon_ms",
        "channel_weight_gain",
    )

    def __init__(self) -> None:
        self._rolling_12: deque[dict[str, Any]] = deque(maxlen=12)
        self.snapshots: deque[PhaseSnapshot12Tick] = deque(maxlen=16)
        self.beat_frequencies_hz: dict[str, float] = {}
        self.max_beat_hz: float = 0.0
        self.collision_in_steps: int | None = None
        self.collision_risk: float = 0.0
        self.last_phase_shift_rad: float = 0.0
        self.lucid_replay_cycles: int = 0
        self.last_lucid_note: str = "CPFR crystal initialized."
        self._lock = threading.Lock()
        self._stop = threading.Event()
        self._replay_thread = threading.Thread(target=self._lucid_replay_loop, daemon=True)
        self._replay_thread.start()

    def record_tick_phase(
        self,
        regime: str,
        stream_freqs: dict[str, tuple[float, float, float]],
        weights_sample: list[float],
        queue_vel: float,
        skew_ms: float,
        utility: float,
    ) -> dict[str, Any]:
        beats: dict[str, float] = {}
        max_b = 0.0
        for sname in self.STREAM_NAMES:
            sys_hz, ai_hz, _blend_hz = stream_freqs.get(sname, (50.0, 50.0, 50.0))
            beat_hz = round(abs(sys_hz - ai_hz), 2)
            beats[sname] = beat_hz
            if beat_hz > max_b:
                max_b = beat_hz

        for i in range(len(self.STREAM_NAMES)):
            for j in range(i + 1, len(self.STREAM_NAMES)):
                a, b = self.STREAM_NAMES[i], self.STREAM_NAMES[j]
                b_a = beats.get(a, 0.0)
                b_b = beats.get(b, 0.0)
                pair_beat = round(abs(b_a - b_b), 2)
                beats[f"{a[:5]}x{b[:5]}"] = pair_beat
                if pair_beat > max_b:
                    max_b = pair_beat

        risk = min(1.0, max(0.0, (max_b - 55.0) / 85.0 + max(0.0, skew_ms - 4.5) / 14.0 + max(0.0, queue_vel) * 0.25))
        steps_eta: int | None = None
        if max_b > 52.0 or skew_ms > 5.0:
            steps_eta = max(4, min(8, 8 - int(risk * 4.5)))

        with self._lock:
            self.beat_frequencies_hz = beats
            self.max_beat_hz = max_b
            self.collision_risk = round(risk, 3)
            self.collision_in_steps = steps_eta
            entry = {
                "regime": regime,
                "max_beat_hz": max_b,
                "skew_ms": round(skew_ms, 3),
                "queue_vel": round(queue_vel, 4),
                "utility": round(utility, 4),
                "weights_sample": list(weights_sample[:20]),
            }
            self._rolling_12.append(entry)

        return {
            "beats": beats,
            "max_beat_hz": max_b,
            "collision_in_steps": steps_eta,
            "collision_risk": round(risk, 3),
        }

    def capture_failure_snapshot(self, regime: str, reason: str) -> None:
        with self._lock:
            if len(self._rolling_12) < 2:
                return
            snap = PhaseSnapshot12Tick(
                captured_at=time.time(),
                regime=regime,
                reason=reason,
                frames=list(self._rolling_12),
            )
            self.snapshots.appendleft(snap)

    def pre_shift_anti_beat_phase(self, streams: dict[str, Any]) -> float:
        with self._lock:
            if self.collision_in_steps is None or self.collision_risk < 0.35:
                return 0.0
        shift_rad = round(math.pi / GOLDEN_RATIO, 4)
        for idx, st in enumerate(streams.values()):
            st.ai_phase_rad = (st.ai_phase_rad + shift_rad * (0.7 + 0.15 * idx)) % (2.0 * math.pi)
        with self._lock:
            self.last_phase_shift_rad = shift_rad
        return shift_rad

    def _lucid_replay_loop(self) -> None:
        while not self._stop.is_set():
            self._stop.wait(3.5)
            with self._lock:
                if not self.snapshots or not self._rolling_12:
                    continue
                cur_regime = self._rolling_12[-1].get("regime", "STEADY")
                if cur_regime not in ("IDLE", "STEADY"):
                    continue
                snap = self.snapshots[0]
                frames = list(snap.frames)
            if len(frames) < 2:
                continue
            residuals: list[float] = []
            for idx in range(len(frames) - 1, 0, -1):
                u_now = float(frames[idx].get("utility", 0.0))
                u_prev = float(frames[idx - 1].get("utility", 0.0))
                beat_now = float(frames[idx].get("max_beat_hz", 0.0))
                residuals.append((u_now - u_prev) - (beat_now / 250.0))
            mean_res = statistics.mean(residuals) if residuals else 0.0
            with self._lock:
                self.lucid_replay_cycles += 1
                self.last_lucid_note = (
                    f"LucidReplay #{self.lucid_replay_cycles} [{snap.reason}]: "
                    f"rev_residual={mean_res:+.3f} over {len(frames)} ticks"
                )

    def consume_lucid_adjustment(self) -> tuple[float, str] | None:
        with self._lock:
            if self.lucid_replay_cycles == 0:
                return None
            note = self.last_lucid_note
            delta = max(-0.025, min(0.025, -0.015 if "rev_residual=-" in note else 0.01))
            return delta, note

    def stop(self) -> None:
        self._stop.set()


# =====================================================================
# 4. 4-Head Meta-Bandit + Multi-Step Markov P^2..P^8 + Conformal Bounds + Shadow Calibration
# =====================================================================

@dataclass
class ForesightFrame:
    horizon_step: int
    predicted_frame_time_ms: float
    predicted_skew_ms: float
    predicted_pipe_fill: float
    confidence: float
    injected_hint: str
    ft_p50_ms: float = 16.67
    ft_p90_ms: float = 18.0
    fill_p50: float = 0.0
    fill_p90: float = 0.0


@dataclass
class ShadowUniverseResult:
    name: str
    strategy: str
    horizon_steps: int
    projected_frame_ms: float
    projected_fill: float
    projected_coherence: float
    utility_score: float
    calibrated_utility: float
    calibration_mae: float
    calibration_bias: float
    phase_shift_rad: float
    drain_boost: float
    harmonic_mult: float


class CompetitivePredictorEnsemble:
    """
    4-Head Meta-Bandit Predictor (trend, harmonic, burst, markov_regime) with:
      - Live 4x4 Regime Transition Probability Matrix + multi-step matrix powers P^2..P^8
      - Expected hitting time to SATURATION_CLIFF & regime dwell-time tracking
      - Page-Hinkley change-point detection & exogenous arrival/cadence awareness
      - Per-horizon conformal / residual quantile error intervals
    """

    HEADS = ("trend", "harmonic", "burst", "markov_regime")

    def __init__(self) -> None:
        self.weights: dict[str, float] = {
            "trend": 0.25,
            "harmonic": 0.25,
            "burst": 0.25,
            "markov_regime": 0.25,
        }
        self.head_counts: dict[str, int] = {h: 1 for h in self.HEADS}
        self.total_updates: int = 1
        self.transition_counts: list[list[float]] = [
            [8.0, 4.0, 2.0, 0.5],  # from IDLE
            [3.0, 9.0, 4.0, 1.0],  # from STEADY
            [1.0, 3.0, 7.0, 3.5],  # from BURST_WAVE
            [0.5, 2.0, 3.0, 6.0],  # from SATURATION_CLIFF
        ]
        self.transition_probs: list[list[float]] = self._normalize_matrix(self.transition_counts)
        self.multi_step_powers: dict[int, list[list[float]]] = self._compute_multi_step_powers(self.transition_probs, max_k=8)
        self.predicted_next_regime: str = "STEADY"
        self.multi_step_cliff_probs: dict[int, float] = {}
        self.expected_cliff_hitting_ticks: float | None = None
        self.cliff_eta_ticks: int | None = None

        self.regime_dwell_ticks: dict[str, int] = {r: 0 for r in REGIMES}
        self.regime_dwell_history: dict[str, list[int]] = {r: [] for r in REGIMES}
        self.ph_detector = PageHinkleyChangeDetector(delta=0.12, lam=2.1, min_samples=6)
        self.last_changepoint_msg: str = "none"

        self._last_pred_ft: float | None = None
        self._last_pred_fill: float | None = None
        self._pending_horizon_preds: dict[int, tuple[float, float]] = {}
        self.ft_signed_residuals_by_k: dict[int, deque[float]] = {k: deque(maxlen=60) for k in range(1, 9)}
        self.fill_signed_residuals_by_k: dict[int, deque[float]] = {k: deque(maxlen=60) for k in range(1, 9)}
        self.ft_abs_residuals_by_k: dict[int, deque[float]] = {k: deque(maxlen=60) for k in range(1, 9)}
        self.fill_abs_residuals_by_k: dict[int, deque[float]] = {k: deque(maxlen=60) for k in range(1, 9)}

        self._head_last_preds: dict[str, tuple[float, float]] = {}
        self._ft_hist: deque[float] = deque(maxlen=48)
        self._fill_hist: deque[float] = deque(maxlen=48)
        self.last_prediction_error: float = 0.0
        self.regime: str = "STEADY"
        self._prev_regime: str = "STEADY"

    @staticmethod
    def _normalize_matrix(counts: list[list[float]]) -> list[list[float]]:
        out: list[list[float]] = []
        for row in counts:
            s = sum(max(1e-6, float(x)) for x in row)
            out.append([round(max(1e-6, float(x)) / s, 4) for x in row])
        return out

    @staticmethod
    def _compute_multi_step_powers(P: list[list[float]], max_k: int = 8) -> dict[int, list[list[float]]]:
        powers: dict[int, list[list[float]]] = {}
        for k in range(1, max_k + 1):
            powers[k] = _mat_pow(P, k)
        return powers

    def reset(self) -> None:
        self.weights = {"trend": 0.25, "harmonic": 0.25, "burst": 0.25, "markov_regime": 0.25}
        self.head_counts = {h: 1 for h in self.HEADS}
        self.total_updates = 1
        self._last_pred_ft = None
        self._last_pred_fill = None
        self._pending_horizon_preds.clear()
        for k in range(1, 9):
            self.ft_signed_residuals_by_k[k].clear()
            self.fill_signed_residuals_by_k[k].clear()
            self.ft_abs_residuals_by_k[k].clear()
            self.fill_abs_residuals_by_k[k].clear()
        self._head_last_preds.clear()
        self._ft_hist.clear()
        self._fill_hist.clear()
        self.last_prediction_error = 0.0
        self.regime = "STEADY"
        self._prev_regime = "STEADY"
        self.regime_dwell_ticks = {r: 0 for r in REGIMES}
        self.ph_detector.reset()
        self.last_changepoint_msg = "none"
        self.predicted_next_regime = "STEADY"
        self.multi_step_cliff_probs = {}
        self.expected_cliff_hitting_ticks = None
        self.cliff_eta_ticks = None

    def ucb_bonus(self, head_name: str, c: float = 0.14) -> float:
        n_h = max(1, self.head_counts.get(head_name, 1))
        return c * math.sqrt(math.log(max(2, self.total_updates)) / n_h)

    def register_horizon_predictions(self, frames: list[ForesightFrame]) -> None:
        self._pending_horizon_preds = {
            f.horizon_step: (f.predicted_frame_time_ms, f.predicted_pipe_fill)
            for f in frames
        }

    def conformal_bounds_for_step(
        self,
        step_k: int,
        point_ft: float,
        point_fill: float,
    ) -> tuple[float, float, float, float, float]:
        """
        Computes empirical p50 and p90 intervals using recent signed & absolute
        forecast residuals at horizon step k, returning (ft_p50, ft_p90, fill_p50, fill_p90, emp_conf).
        """
        k_idx = max(1, min(8, step_k))
        s_ft = list(self.ft_signed_residuals_by_k[k_idx])
        s_fl = list(self.fill_signed_residuals_by_k[k_idx])
        a_ft = sorted(self.ft_abs_residuals_by_k[k_idx])
        a_fl = sorted(self.fill_abs_residuals_by_k[k_idx])

        med_s_ft = statistics.median(s_ft) if s_ft else 0.0
        med_s_fl = statistics.median(s_fl) if s_fl else 0.0
        ft_p50 = round(max(4.0, point_ft + med_s_ft), 2)
        fill_p50 = round(max(0.0, min(1.25, point_fill + med_s_fl)), 3)

        if a_ft:
            q90_idx_ft = min(len(a_ft) - 1, max(0, int(math.ceil(0.90 * len(a_ft))) - 1))
            q_ft = a_ft[q90_idx_ft]
        else:
            q_ft = 1.8 + 0.45 * (k_idx - 1)

        if a_fl:
            q90_idx_fl = min(len(a_fl) - 1, max(0, int(math.ceil(0.90 * len(a_fl))) - 1))
            q_fl = a_fl[q90_idx_fl]
        else:
            q_fl = 0.04 + 0.015 * (k_idx - 1)

        ft_p90 = round(max(ft_p50, point_ft + med_s_ft + q_ft), 2)
        fill_p90 = round(max(fill_p50, min(1.25, point_fill + med_s_fl + q_fl)), 3)

        rel_err = min(1.0, (q_ft / max(12.0, point_ft)) * 0.6 + (q_fl / 0.35) * 0.4)
        emp_conf = round(max(0.20, min(0.97, 0.94 - 0.04 * (k_idx - 1) - 0.45 * rel_err)), 2)
        return ft_p50, ft_p90, fill_p50, fill_p90, emp_conf

    def classify_regime(
        self,
        fill_ratio: float,
        p95_lat_ms: float,
        pushed_delta: int,
        slope_ft: float,
        instant_rate: float = 0.0,
        exogenous_cadence: float = 0.0,
    ) -> str:
        prev_idx = REGIMES.index(self._prev_regime) if self._prev_regime in REGIMES else 1

        cp_hit, cp_dir, cp_stat = self.ph_detector.update(
            fill_ratio + min(0.6, instant_rate / 250.0) + min(0.3, p95_lat_ms / 400.0)
        )
        if cp_hit:
            self.last_changepoint_msg = f"{cp_dir}(PH={cp_stat:.2f})"

        avg_dwell = (
            statistics.mean(self.regime_dwell_history[self._prev_regime])
            if self.regime_dwell_history[self._prev_regime]
            else 8.0
        )
        dwell_exhaustion = min(1.0, self.regime_dwell_ticks.get(self._prev_regime, 0) / max(4.0, avg_dwell * 1.4))

        if fill_ratio >= 0.85 or p95_lat_ms >= 140.0:
            next_reg = "SATURATION_CLIFF"
        elif (
            pushed_delta >= 20
            or abs(slope_ft) >= 1.8
            or (cp_hit and cp_dir == "upward_shift")
            or (instant_rate > 140.0 and exogenous_cadence >= 0.5)
        ):
            next_reg = "BURST_WAVE"
        elif fill_ratio < 0.22 and p95_lat_ms < 35.0 and pushed_delta <= 6 and instant_rate < 25.0:
            next_reg = "IDLE"
        else:
            next_reg = "STEADY"

        if next_reg == self._prev_regime:
            self.regime_dwell_ticks[next_reg] = self.regime_dwell_ticks.get(next_reg, 0) + 1
        else:
            prev_dwell = self.regime_dwell_ticks.get(self._prev_regime, 1)
            if prev_dwell > 0:
                hist = self.regime_dwell_history.setdefault(self._prev_regime, [])
                hist.append(prev_dwell)
                if len(hist) > 25:
                    hist.pop(0)
            self.regime_dwell_ticks[next_reg] = 1

        cur_idx = REGIMES.index(next_reg)
        dwell_weight = 0.2 + 0.45 * dwell_exhaustion
        if next_reg != self._prev_regime:
            self.transition_counts[prev_idx][cur_idx] = min(200.0, self.transition_counts[prev_idx][cur_idx] + 1.0 + dwell_weight * 0.4)
        else:
            self.transition_counts[prev_idx][cur_idx] = min(200.0, self.transition_counts[prev_idx][cur_idx] + max(0.05, 0.25 - dwell_weight * 0.15))

        self.transition_probs = self._normalize_matrix(self.transition_counts)
        self.multi_step_powers = self._compute_multi_step_powers(self.transition_probs, max_k=8)

        row_probs = self.transition_probs[cur_idx]
        best_next_idx = max(range(len(REGIMES)), key=lambda idx: row_probs[idx])
        self.predicted_next_regime = REGIMES[best_next_idx]

        cliff_idx = REGIMES.index("SATURATION_CLIFF")
        step_cliff_probs: dict[int, float] = {}
        exp_hit = 0.0
        prob_mass = 0.0
        for k in range(1, 9):
            pk = self.multi_step_powers[k][cur_idx][cliff_idx]
            step_cliff_probs[k] = round(pk, 4)
            marginal_hit = max(0.0, pk - (step_cliff_probs[k - 1] if k > 1 else 0.0))
            exp_hit += k * marginal_hit
            prob_mass += marginal_hit

        self.multi_step_cliff_probs = step_cliff_probs
        if next_reg == "SATURATION_CLIFF":
            self.cliff_eta_ticks = 0
            self.expected_cliff_hitting_ticks = 0.0
        elif prob_mass > 0.05:
            rem_mass = max(1e-4, 1.0 - prob_mass)
            self.expected_cliff_hitting_ticks = round((exp_hit + 9.0 * rem_mass), 2)
            eta_k: int | None = None
            for k in range(1, 9):
                if step_cliff_probs[k] >= 0.25:
                    eta_k = k
                    break
            self.cliff_eta_ticks = eta_k
        else:
            self.expected_cliff_hitting_ticks = None
            self.cliff_eta_ticks = None

        self._prev_regime = next_reg
        self.regime = next_reg
        return self.regime

    def predict_and_update(
        self,
        actual_ft: float,
        actual_fill: float,
        p95_lat_ms: float,
        pushed_delta: int,
        steps_ahead: int = 4,
        instant_rate: float = 0.0,
        exogenous_cadence: float = 0.0,
    ) -> tuple[float, float, float, str]:
        self.total_updates += 1

        if self._pending_horizon_preds:
            for h_step, (p_ft_h, p_fl_h) in self._pending_horizon_preds.items():
                k_idx = max(1, min(8, h_step))
                s_ft_err = actual_ft - p_ft_h
                s_fl_err = actual_fill - p_fl_h
                self.ft_signed_residuals_by_k[k_idx].append(round(s_ft_err, 3))
                self.fill_signed_residuals_by_k[k_idx].append(round(s_fl_err, 4))
                self.ft_abs_residuals_by_k[k_idx].append(round(abs(s_ft_err), 3))
                self.fill_abs_residuals_by_k[k_idx].append(round(abs(s_fl_err), 4))

        if self._head_last_preds:
            errs: dict[str, float] = {}
            for head_name, (p_ft, p_fl) in self._head_last_preds.items():
                self.head_counts[head_name] = self.head_counts.get(head_name, 1) + 1
                e_ft = abs(actual_ft - p_ft) / max(10.0, actual_ft)
                e_fl = abs(actual_fill - p_fl)
                errs[head_name] = 0.65 * e_ft + 0.35 * e_fl

            if self._last_pred_ft is not None and self._last_pred_fill is not None:
                self.last_prediction_error = round(
                    0.65 * abs(actual_ft - self._last_pred_ft) / max(10.0, actual_ft)
                    + 0.35 * abs(actual_fill - self._last_pred_fill),
                    4,
                )

            eta = 0.65
            total_w = 0.0
            for h in self.HEADS:
                exp_term = self.weights[h] * math.exp(-eta * min(2.5, errs.get(h, 0.2)))
                self.weights[h] = max(0.05, exp_term + self.ucb_bonus(h, c=0.06))
                total_w += self.weights[h]
            for h in self.HEADS:
                self.weights[h] = round(self.weights[h] / max(1e-6, total_w), 4)

        self._ft_hist.append(actual_ft)
        self._fill_hist.append(actual_fill)

        n = len(self._ft_hist)
        slope_ft = (self._ft_hist[-1] - self._ft_hist[0]) / max(1, n - 1) if n > 1 else 0.0
        slope_fl = (self._fill_hist[-1] - self._fill_hist[0]) / max(1, n - 1) if n > 1 else 0.0
        exog_boost = min(1.5, max(0.0, instant_rate / 180.0)) * (0.5 + 0.5 * exogenous_cadence)

        h1_ft = max(4.0, min(140.0, actual_ft + slope_ft * steps_ahead * 0.65 + exog_boost * 2.0))
        h1_fl = max(0.0, min(1.25, actual_fill + slope_fl * steps_ahead * 0.65 + exog_boost * 0.08))

        phase = n * 0.45
        harm_osc = math.sin(phase) * (1.5 + 0.25 * abs(slope_ft))
        harm_fl_osc = math.cos(phase) * 0.04
        h2_ft = max(4.0, min(140.0, actual_ft + harm_osc))
        h2_fl = max(0.0, min(1.25, actual_fill + harm_fl_osc))

        tail_bias = max(0.0, (p95_lat_ms - 50.0) * 0.06) + max(0.0, (pushed_delta - 12) * 0.35) + exog_boost * 3.5
        h3_ft = max(4.0, min(140.0, actual_ft + tail_bias + max(0.0, slope_ft)))
        h3_fl = max(0.0, min(1.25, actual_fill + max(0.0, slope_fl) + (0.08 if pushed_delta > 18 else 0.0) + exog_boost * 0.10))

        cur_idx = REGIMES.index(self.regime) if self.regime in REGIMES else 1
        h_step = max(1, min(8, steps_ahead))
        cliff_prob_k = self.multi_step_powers.get(h_step, self.transition_probs)[cur_idx][REGIMES.index("SATURATION_CLIFF")]
        burst_prob = self.transition_probs[cur_idx][REGIMES.index("BURST_WAVE")]
        markov_stress = cliff_prob_k * 1.5 + burst_prob * 0.6 + exog_boost * 0.4
        h4_ft = max(4.0, min(140.0, actual_ft + markov_stress * 9.5 + max(0.0, slope_ft) * 1.5))
        h4_fl = max(0.0, min(1.25, actual_fill + markov_stress * 0.16 + max(0.0, slope_fl)))

        self._head_last_preds = {
            "trend": (h1_ft, h1_fl),
            "harmonic": (h2_ft, h2_fl),
            "burst": (h3_ft, h3_fl),
            "markov_regime": (h4_ft, h4_fl),
        }

        w1 = self.weights["trend"]
        w2 = self.weights["harmonic"]
        w3 = self.weights["burst"]
        w4 = self.weights["markov_regime"]
        w_sum = max(1e-6, w1 + w2 + w3 + w4)
        blend_ft = round((w1 * h1_ft + w2 * h2_ft + w3 * h3_ft + w4 * h4_ft) / w_sum, 2)
        blend_fl = round((w1 * h1_fl + w2 * h2_fl + w3 * h3_fl + w4 * h4_fl) / w_sum, 3)
        self._last_pred_ft = blend_ft
        self._last_pred_fill = blend_fl

        regime = self.classify_regime(
            actual_fill,
            p95_lat_ms,
            pushed_delta,
            slope_ft,
            instant_rate=instant_rate,
            exogenous_cadence=exogenous_cadence,
        )
        return blend_ft, blend_fl, self.last_prediction_error, regime


@dataclass
class ObjectiveWeights:
    """Custom objective weights for latency, throughput, reliability (zero-drop), and thermal/power."""

    latency: float = 0.25
    throughput: float = 0.30
    reliability: float = 0.25
    thermal: float = 0.20

    def normalized(self) -> tuple[float, float, float, float]:
        s = max(1e-6, self.latency + self.throughput + self.reliability + self.thermal)
        return (self.latency / s, self.throughput / s, self.reliability / s, self.thermal / s)


class LookaheadForesightEngine:
    def __init__(self, steps_ahead: int = 4):
        self.steps_ahead = max(4, min(8, steps_ahead))
        self.predictor = CompetitivePredictorEnsemble()
        self.objective_weights = ObjectiveWeights()
        self._ft_hist: deque[float] = deque(maxlen=30)
        self._skew_hist: deque[float] = deque(maxlen=30)
        self._fill_hist: deque[float] = deque(maxlen=30)
        self.latest_forecasts: list[ForesightFrame] = []
        self.shadow_results: dict[str, ShadowUniverseResult] = {}
        self.shadow_trials: dict[str, int] = {"alpha": 1, "beta": 1, "gamma": 1, "delta": 1}
        self.shadow_total_trials: int = 4
        self.winning_shadow: str = "gamma"
        self.resonance_lock: float = 0.5
        self.anti_noise_boost: float = 0.0
        self.last_injected_payload: dict[str, Any] = {}
        self.injected_count: int = 0
        self.candidate_llm_patch: dict[str, Any] | None = None
        self.delta_accepted_count: int = 0
        self.delta_rejected_count: int = 0
        self.p90_breach_warning: bool = False

        # Online shadow calibration against realized outcomes
        self._shadow_prev_preds: dict[str, tuple[float, float, float]] = {}
        self._shadow_abs_errs: dict[str, deque[float]] = {k: deque(maxlen=25) for k in ("alpha", "beta", "gamma", "delta")}
        self._shadow_signed_errs: dict[str, deque[float]] = {k: deque(maxlen=25) for k in ("alpha", "beta", "gamma", "delta")}

    def reset(self) -> None:
        self.predictor.reset()
        self._ft_hist.clear()
        self._skew_hist.clear()
        self._fill_hist.clear()
        self.latest_forecasts = []
        self.shadow_results = {}
        self.shadow_trials = {"alpha": 1, "beta": 1, "gamma": 1, "delta": 1}
        self.shadow_total_trials = 4
        self.winning_shadow = "gamma"
        self.resonance_lock = 0.5
        self.anti_noise_boost = 0.0
        self.last_injected_payload = {}
        self.injected_count = 0
        self.candidate_llm_patch = None
        self.p90_breach_warning = False
        self._shadow_prev_preds.clear()
        for k in self._shadow_abs_errs:
            self._shadow_abs_errs[k].clear()
            self._shadow_signed_errs[k].clear()

    def _shadow_utility(self, proj_ft: float, proj_fill: float, coh: float, thermal_stress: float = 0.3) -> float:
        wl, wt, wr, wth = self.objective_weights.normalized()
        lat_term = (1.0 - min(1.5, proj_ft / 24.0)) * (0.4 + 2.4 * wl)
        thr_term = (1.0 - min(1.2, proj_fill)) * (0.4 + 2.4 * wt)
        rel_term = coh * (0.4 + 2.2 * wr)
        thm_term = (1.0 - min(1.0, thermal_stress)) * (0.2 + 2.0 * wth)
        return round(lat_term + thr_term + rel_term + thm_term, 3)

    def _record_realized_shadow_outcomes(self, actual_ft: float, actual_fill: float, actual_util: float) -> None:
        for sk, (p_ft, p_fl, p_ut) in list(self._shadow_prev_preds.items()):
            err_mag = (
                0.45 * abs(actual_ft - p_ft) / max(12.0, actual_ft)
                + 0.35 * abs(actual_fill - p_fl)
                + 0.20 * abs(actual_util - p_ut)
            )
            signed_bias = (p_ut - actual_util)
            self._shadow_abs_errs.setdefault(sk, deque(maxlen=25)).append(round(err_mag, 4))
            self._shadow_signed_errs.setdefault(sk, deque(maxlen=25)).append(round(signed_bias, 4))

    def _shadow_calibration_stats(self, key: str) -> tuple[float, float, float]:
        errs = list(self._shadow_abs_errs.get(key, ()))
        biases = list(self._shadow_signed_errs.get(key, ()))
        if not errs:
            return 0.15, 0.0, 0.0
        mae = round(statistics.mean(errs), 4)
        bias = round(statistics.mean(biases), 4) if biases else 0.0
        penalty = round(min(0.65, mae * 0.85), 4)
        return mae, bias, penalty

    def compute_resonance_lock(self, sys_hz: float, ai_hz: float, frame_time_ms: float) -> float:
        denom = max(1.0, sys_hz + ai_hz)
        freq_align = max(0.0, 1.0 - abs(ai_hz - sys_hz) / denom)
        frame_align = max(0.0, 1.0 - abs(frame_time_ms - 16.67) / 28.0)
        lock = round(max(0.05, min(0.99, 0.55 * freq_align + 0.45 * frame_align)), 3)
        self.resonance_lock = lock
        return lock

    def evaluate_shadow_delta_patch(
        self,
        patch: dict[str, Any],
        current_ft: float,
        current_fill: float,
        sys_hz: float,
        ai_hz: float,
    ) -> ShadowUniverseResult:
        horizon = max(4, min(8, self.steps_ahead))
        mix = float(patch.get("ai_mix", 0.5))
        cap = float(patch.get("pipe_buffer_cap", 600.0))
        gain = float(patch.get("channel_weight_gain", 1.0))
        off_hz = float(patch.get("ai_offset_delta_hz", 0.0))
        wave = str(patch.get("waveform", "sine_fm"))
        if "param" in patch and "delta" in patch:
            d = float(patch["delta"])
            off_hz += d * 20.0
            gain += d * 0.5

        sim_ft = current_ft
        sim_fl = current_fill
        sim_ai_hz = max(1.0, ai_hz + off_hz)
        for _ in range(horizon):
            cap_relief = min(0.20, max(0.0, (cap - 600.0) / 5000.0))
            wave_damping = 0.08 if wave == "harmonic_step" else (0.05 if wave == "beat_pulse" else 0.04)
            gain_ft_adj = (gain - 1.0) * 1.6 - cap_relief * 8.0
            sim_ft = max(5.0, sim_ft - wave_damping * 4.0 + gain_ft_adj)
            sim_fl = max(0.0, min(1.25, sim_fl * (1.0 - 0.08 * mix) - cap_relief * 0.4))

        lock_delta = self.compute_resonance_lock(sys_hz, sim_ai_hz, sim_ft)
        coh = min(0.99, round(0.5 * self.resonance_lock + 0.5 * lock_delta, 3))
        thm = min(1.0, max(0.05, 0.25 + 0.35 * (gain - 1.0) + 0.2 * abs(off_hz) / 35.0))
        util = self._shadow_utility(sim_ft, sim_fl, coh, thermal_stress=thm)
        mae, bias, pen = self._shadow_calibration_stats("delta")
        cal_util = round(util - pen, 3)
        return ShadowUniverseResult(
            name="Shadow Delta (LLM)",
            strategy="llm_council_patch",
            horizon_steps=horizon,
            projected_frame_ms=round(sim_ft, 2),
            projected_fill=round(sim_fl, 3),
            projected_coherence=coh,
            utility_score=util,
            calibrated_utility=cal_util,
            calibration_mae=mae,
            calibration_bias=bias,
            phase_shift_rad=0.25 if wave == "harmonic_step" else 0.0,
            drain_boost=round(min(0.45, max(0.0, (cap - 600.0) / 2500.0)), 3),
            harmonic_mult=round(max(0.5, min(2.5, gain)), 3),
        )

    def run_chcr_shadows(
        self,
        frame_time_ms: float,
        skew_ms: float,
        pipe_fill: float,
        pushed_delta: int,
        p95_lat_ms: float,
        sys_hz: float,
        ai_hz: float,
        actual_util: float | None = None,
    ) -> dict[str, ShadowUniverseResult]:
        if actual_util is not None and self._shadow_prev_preds:
            self._record_realized_shadow_outcomes(frame_time_ms, pipe_fill, actual_util)

        horizon = max(4, min(8, self.steps_ahead))
        burst_energy = min(1.0, max(0.0, (pushed_delta - 10) / 25.0) + max(0.0, (p95_lat_ms - 60.0) / 140.0))
        anti_noise = round(min(0.65, burst_energy * 0.55), 3)
        self.anti_noise_boost = anti_noise
        self.shadow_total_trials += 1

        base_lock = self.compute_resonance_lock(sys_hz, ai_hz, frame_time_ms)

        alpha_ft = max(5.0, frame_time_ms * (1.0 - 0.14 * burst_energy) - anti_noise * 2.5)
        alpha_fl = max(0.0, min(1.2, pipe_fill - anti_noise * 0.22 + max(0.0, skew_ms - 2.0) * 0.01))
        alpha_coh = min(0.99, round(base_lock + 0.08 * burst_energy, 3))
        alpha_util = self._shadow_utility(alpha_ft, alpha_fl, alpha_coh, thermal_stress=0.25 + 0.35 * anti_noise)
        a_mae, a_bias, a_pen = self._shadow_calibration_stats("alpha")

        beta_ft = max(5.0, frame_time_ms * (1.0 - 0.08 / GOLDEN_RATIO) + max(0.0, skew_ms - 4.0) * 0.12)
        beta_fl = max(0.0, min(1.2, pipe_fill * (1.0 - 0.10 * (GOLDEN_RATIO - 1.0))))
        beta_coh = min(0.99, round(base_lock + 0.12 * (1.0 - burst_energy * 0.5), 3))
        beta_util = self._shadow_utility(beta_ft, beta_fl, beta_coh, thermal_stress=0.35)
        b_mae, b_bias, b_pen = self._shadow_calibration_stats("beta")

        gamma_ft = max(5.0, frame_time_ms + burst_energy * 3.8)
        gamma_fl = max(0.0, min(1.25, pipe_fill + burst_energy * 0.18))
        gamma_coh = max(0.05, round(base_lock - burst_energy * 0.08, 3))
        gamma_util = self._shadow_utility(gamma_ft, gamma_fl, gamma_coh, thermal_stress=0.18)
        g_mae, g_bias, g_pen = self._shadow_calibration_stats("gamma")

        shadows: dict[str, ShadowUniverseResult] = {
            "alpha": ShadowUniverseResult(
                name="Shadow Alpha",
                strategy="dampen_-180deg",
                horizon_steps=horizon,
                projected_frame_ms=round(alpha_ft, 2),
                projected_fill=round(alpha_fl, 3),
                projected_coherence=alpha_coh,
                utility_score=alpha_util,
                calibrated_utility=round(alpha_util - a_pen, 3),
                calibration_mae=a_mae,
                calibration_bias=a_bias,
                phase_shift_rad=round(math.pi, 3),
                drain_boost=anti_noise,
                harmonic_mult=1.0,
            ),
            "beta": ShadowUniverseResult(
                name="Shadow Beta",
                strategy="golden_ratio_phi",
                horizon_steps=horizon,
                projected_frame_ms=round(beta_ft, 2),
                projected_fill=round(beta_fl, 3),
                projected_coherence=beta_coh,
                utility_score=beta_util,
                calibrated_utility=round(beta_util - b_pen, 3),
                calibration_mae=b_mae,
                calibration_bias=b_bias,
                phase_shift_rad=round(math.pi / GOLDEN_RATIO, 3),
                drain_boost=round(anti_noise * 0.5, 3),
                harmonic_mult=round(GOLDEN_RATIO, 4),
            ),
            "gamma": ShadowUniverseResult(
                name="Shadow Gamma",
                strategy="inertia_hold",
                horizon_steps=horizon,
                projected_frame_ms=round(gamma_ft, 2),
                projected_fill=round(gamma_fl, 3),
                projected_coherence=gamma_coh,
                utility_score=gamma_util,
                calibrated_utility=round(gamma_util - g_pen, 3),
                calibration_mae=g_mae,
                calibration_bias=g_bias,
                phase_shift_rad=0.0,
                drain_boost=0.0,
                harmonic_mult=1.0,
            ),
        }

        def _ucb_score(key: str) -> float:
            n_k = max(1, self.shadow_trials.get(key, 1))
            bonus = 0.08 * math.sqrt(math.log(max(2, self.shadow_total_trials)) / n_k)
            return shadows[key].calibrated_utility + bonus

        math_best_key = max(("alpha", "beta", "gamma"), key=_ucb_score)
        math_best_cal = shadows[math_best_key].calibrated_utility

        if self.candidate_llm_patch:
            delta_res = self.evaluate_shadow_delta_patch(self.candidate_llm_patch, frame_time_ms, pipe_fill, sys_hz, ai_hz)
            shadows["delta"] = delta_res
            self.shadow_trials["delta"] = self.shadow_trials.get("delta", 1) + 1
            n_d = max(1, self.shadow_trials["delta"])
            delta_ucb = delta_res.calibrated_utility + 0.08 * math.sqrt(math.log(max(2, self.shadow_total_trials)) / n_d)
            if delta_ucb > math_best_cal:
                self.winning_shadow = "delta"
            else:
                self.winning_shadow = math_best_key
        else:
            self.winning_shadow = math_best_key

        self.shadow_trials[self.winning_shadow] = self.shadow_trials.get(self.winning_shadow, 1) + 1
        self.shadow_results = shadows

        self._shadow_prev_preds = {
            k: (v.projected_frame_ms, v.projected_fill, v.utility_score)
            for k, v in shadows.items()
        }
        return shadows

    def forecast(
        self,
        frame_time_ms: float,
        skew_ms: float,
        pipe_fill: float,
        workload: str,
        p95_lat_ms: float = 0.0,
        pushed_delta: int = 0,
        sys_hz: float = 60.0,
        ai_hz: float = 60.0,
        instant_rate: float = 0.0,
        exogenous_cadence: float = 0.0,
        actual_util: float | None = None,
    ) -> list[ForesightFrame]:
        self._ft_hist.append(frame_time_ms)
        self._skew_hist.append(skew_ms)
        self._fill_hist.append(pipe_fill)

        blend_ft, blend_fl, _pred_err, regime = self.predictor.predict_and_update(
            actual_ft=frame_time_ms,
            actual_fill=pipe_fill,
            p95_lat_ms=p95_lat_ms,
            pushed_delta=pushed_delta,
            steps_ahead=self.steps_ahead,
            instant_rate=instant_rate,
            exogenous_cadence=exogenous_cadence,
        )
        shadows = self.run_chcr_shadows(
            frame_time_ms=frame_time_ms,
            skew_ms=skew_ms,
            pipe_fill=pipe_fill,
            pushed_delta=pushed_delta,
            p95_lat_ms=p95_lat_ms,
            sys_hz=sys_hz,
            ai_hz=ai_hz,
            actual_util=actual_util,
        )
        winner = shadows[self.winning_shadow]

        skew_slope = (self._skew_hist[-1] - self._skew_hist[0]) / max(1, len(self._skew_hist) - 1) if len(self._skew_hist) > 1 else 0.0
        cliff_note = (
            f" cliff_eta={self.predictor.cliff_eta_ticks}t(E={self.predictor.expected_cliff_hitting_ticks})"
            if self.predictor.cliff_eta_ticks is not None
            else ""
        )

        frames: list[ForesightFrame] = []
        breach_flag = False
        for k in range(1, self.steps_ahead + 1):
            frac = k / float(self.steps_ahead)
            p_ft = max(4.0, min(140.0, (1.0 - frac) * blend_ft + frac * winner.projected_frame_ms))
            p_skew = max(0.05, min(60.0, skew_ms + skew_slope * k * 0.5))
            p_fill = max(0.0, min(1.25, (1.0 - frac) * blend_fl + frac * winner.projected_fill))

            ft_p50, ft_p90, fl_p50, fl_p90, emp_conf = self.predictor.conformal_bounds_for_step(k, p_ft, p_fill)
            if ft_p90 > 28.0 or fl_p90 > 0.85:
                breach_flag = True

            if self.winning_shadow == "delta":
                hint = f"CHCR-DELTA(cal={winner.calibrated_utility:+.2f}) [{regime}{cliff_note}]: p90={ft_p90:.1f}ms/{fl_p90:.0%}"
            elif winner.strategy == "dampen_-180deg":
                hint = f"CHCR-ALPHA(-180°/anti-noise +{winner.drain_boost:.2f}) [{regime}{cliff_note}]: p90={ft_p90:.1f}ms/{fl_p90:.0%}"
            elif winner.strategy == "golden_ratio_phi":
                hint = f"CHCR-BETA(φ={GOLDEN_RATIO:.3f}) [{regime}{cliff_note}]: p90={ft_p90:.1f}ms/{fl_p90:.0%}"
            else:
                hint = f"CHCR-GAMMA(hold, lock={self.resonance_lock:.2f}) [{regime}{cliff_note}]: p90={ft_p90:.1f}ms/{fl_p90:.0%}"

            frames.append(
                ForesightFrame(
                    horizon_step=k,
                    predicted_frame_time_ms=round(p_ft, 2),
                    predicted_skew_ms=round(p_skew, 2),
                    predicted_pipe_fill=round(p_fill, 2),
                    confidence=emp_conf,
                    injected_hint=hint,
                    ft_p50_ms=ft_p50,
                    ft_p90_ms=ft_p90,
                    fill_p50=fl_p50,
                    fill_p90=fl_p90,
                )
            )

        self.p90_breach_warning = breach_flag
        self.latest_forecasts = frames
        self.predictor.register_horizon_predictions(frames)
        return frames

    def build_injection_payload(self, workload: str) -> dict[str, Any]:
        winner = self.shadow_results.get(self.winning_shadow)
        if not self.latest_forecasts:
            return {"ai_foresight": True, "workload": workload, "value": 1, "hint": "init"}
        f1 = self.latest_forecasts[0]
        payload = {
            "ai_foresight": True,
            "workload": workload,
            "shadow": self.winning_shadow,
            "resonance_lock": self.resonance_lock,
            "anti_noise_boost": winner.drain_boost if winner else 0.0,
            "value": 1 + int(round((f1.fill_p90 + (winner.drain_boost if winner else 0.0)) * 10)),
            "pred_frame_ms": f1.predicted_frame_time_ms,
            "pred_frame_p90_ms": f1.ft_p90_ms,
            "pred_skew_ms": f1.predicted_skew_ms,
            "pred_fill": f1.predicted_pipe_fill,
            "pred_fill_p90": f1.fill_p90,
            "confidence": f1.confidence,
            "hint": f1.injected_hint,
        }
        self.last_injected_payload = payload
        return payload


# =====================================================================
# 5. Dual Frequency Generators (System Generator vs. AI Generator)
# =====================================================================

@dataclass
class FrequencyStreamState:
    setting_name: str
    sys_base_hz: float
    sys_freq_hz: float
    ai_freq_hz: float
    blended_freq_hz: float
    ai_phase_rad: float = 0.0
    ai_harmonic_mult: float = 1.0
    ai_fm_depth_hz: float = 0.0


class DualFrequencyGeneratorBank:
    def __init__(self, ai_mix: float = 0.45):
        self.ai_mix = max(0.0, min(1.0, ai_mix))
        self.ai_waveform = "sine_fm"
        self.ai_master_offset_hz = 0.0
        self.streams: dict[str, FrequencyStreamState] = {
            "sched_quantum_ms": FrequencyStreamState(
                "sched_quantum_ms", sys_base_hz=50.0, sys_freq_hz=50.0, ai_freq_hz=55.0, blended_freq_hz=52.25, ai_harmonic_mult=1.1, ai_fm_depth_hz=6.0
            ),
            "cpu_gpu_pacing_bias": FrequencyStreamState(
                "cpu_gpu_pacing_bias", sys_base_hz=60.0, sys_freq_hz=60.0, ai_freq_hz=64.0, blended_freq_hz=61.8, ai_phase_rad=0.4, ai_harmonic_mult=1.05, ai_fm_depth_hz=8.0
            ),
            "forecast_horizon_ms": FrequencyStreamState(
                "forecast_horizon_ms", sys_base_hz=20.0, sys_freq_hz=20.0, ai_freq_hz=24.0, blended_freq_hz=21.8, ai_phase_rad=1.1, ai_harmonic_mult=1.2, ai_fm_depth_hz=4.0
            ),
            "channel_weight_gain": FrequencyStreamState(
                "channel_weight_gain", sys_base_hz=100.0, sys_freq_hz=100.0, ai_freq_hz=110.0, blended_freq_hz=104.5, ai_phase_rad=2.0, ai_harmonic_mult=1.1, ai_fm_depth_hz=12.0
            ),
        }

    def reset(self) -> None:
        for st in self.streams.values():
            st.sys_freq_hz = st.sys_base_hz
            st.ai_freq_hz = st.sys_base_hz * st.ai_harmonic_mult
            st.blended_freq_hz = st.sys_freq_hz
            st.ai_phase_rad = 0.0
        self.ai_master_offset_hz = 0.0

    def nudge_ai_frequencies(self, delta_hz: float, harmonic_delta: float = 0.0) -> None:
        self.ai_master_offset_hz = max(-120.0, min(120.0, self.ai_master_offset_hz + delta_hz))
        for st in self.streams.values():
            st.ai_harmonic_mult = max(0.25, min(3.5, st.ai_harmonic_mult + harmonic_delta))

    def apply_shadow_directive(self, shadow: ShadowUniverseResult | None) -> None:
        if shadow is None:
            return
        names = list(self.streams.keys())
        for idx, name in enumerate(names):
            st = self.streams[name]
            if shadow.strategy == "dampen_-180deg":
                st.ai_phase_rad = (st.ai_phase_rad + shadow.phase_shift_rad) % (2.0 * math.pi)
                st.ai_fm_depth_hz = max(2.0, st.ai_fm_depth_hz * 0.92)
            elif shadow.strategy == "golden_ratio_phi":
                st.ai_harmonic_mult = max(0.5, min(3.0, 0.85 * st.ai_harmonic_mult + 0.15 * (1.0 + 0.15 * ((idx + 1) * GOLDEN_RATIO % 2.0))))
                st.ai_phase_rad = (st.ai_phase_rad + (idx + 1) * 0.25) % (2.0 * math.pi)

    def tick(self, sim_time: float, dt: float, setting_values: dict[str, float], ai_learning_signal: float = 0.0) -> None:
        for name, st in self.streams.items():
            val = setting_values.get(name, 1.0)
            if name == "sched_quantum_ms":
                st.sys_freq_hz = max(5.0, min(250.0, 1000.0 / max(4.0, val)))
            elif name == "cpu_gpu_pacing_bias":
                st.sys_freq_hz = max(10.0, min(240.0, 60.0 * (1.0 + val)))
            elif name == "forecast_horizon_ms":
                st.sys_freq_hz = max(2.0, min(120.0, 5000.0 / max(40.0, val)))
            elif name == "channel_weight_gain":
                st.sys_freq_hz = max(10.0, min(300.0, 100.0 * val))

            st.ai_phase_rad = (st.ai_phase_rad + 2.0 * math.pi * max(1.0, st.ai_freq_hz * 0.05) * dt) % (2.0 * math.pi)
            mod_wave = math.sin(st.ai_phase_rad)
            if self.ai_waveform == "harmonic_step":
                mod_wave = 1.0 if math.sin(st.ai_phase_rad) >= 0 else -1.0
            elif self.ai_waveform == "beat_pulse":
                mod_wave = math.sin(st.ai_phase_rad) * math.cos(st.ai_phase_rad * 0.5 + sim_time)

            learn_shift = max(-15.0, min(15.0, ai_learning_signal * 10.0))
            raw_ai_hz = (st.sys_base_hz * st.ai_harmonic_mult) + (mod_wave * st.ai_fm_depth_hz) + self.ai_master_offset_hz + learn_shift
            st.ai_freq_hz = max(1.0, min(500.0, raw_ai_hz))
            st.blended_freq_hz = max(1.0, (1.0 - self.ai_mix) * st.sys_freq_hz + self.ai_mix * st.ai_freq_hz)


# =====================================================================
# 6. Lease-Backed Safe OS Controls with Automatic Rollback
# =====================================================================

@dataclass
class AppliedLease:
    name: str
    original_state: Any
    applied_state: Any
    expires_at: float
    rollback_fn: Callable[[Any], None]
    health_check_fn: Callable[[], bool] | None = None


class RollbackGuard:
    def __init__(self, check_interval_s: float = 0.4):
        self.check_interval_s = check_interval_s
        self._leases: dict[str, AppliedLease] = {}
        self._lock = threading.RLock()
        self._stop = threading.Event()
        self.rollback_events: deque[str] = deque(maxlen=30)
        self._thread = threading.Thread(target=self._watch_loop, daemon=True)
        self._thread.start()
        atexit.register(self.rollback_all)

    def register(self, lease: AppliedLease) -> None:
        with self._lock:
            if lease.name in self._leases:
                self._safe_revert(self._leases[lease.name], reason="replaced")
            self._leases[lease.name] = lease

    def rollback_all(self, reason: str = "shutdown_or_reset") -> None:
        with self._lock:
            leases = list(self._leases.values())
            self._leases.clear()
        for lease in reversed(leases):
            self._safe_revert(lease, reason=reason)

    def active_names(self) -> list[str]:
        with self._lock:
            return list(self._leases.keys())

    def stop(self) -> None:
        self._stop.set()
        self.rollback_all(reason="stop")

    def _safe_revert(self, lease: AppliedLease, reason: str) -> bool:
        try:
            lease.rollback_fn(lease.original_state)
            self.rollback_events.appendleft(f"Reverted '{lease.name}' ({reason})")
            return True
        except Exception as exc:
            self.rollback_events.appendleft(f"Rollback failed '{lease.name}': {exc}")
            return False

    def _watch_loop(self) -> None:
        while not self._stop.is_set():
            now = time.monotonic()
            to_revert: list[tuple[AppliedLease, str]] = []
            with self._lock:
                for key in list(self._leases.keys()):
                    lease = self._leases[key]
                    if lease.expires_at <= now:
                        to_revert.append((self._leases.pop(key), "ttl_expired"))
                    elif lease.health_check_fn is not None and not lease.health_check_fn():
                        to_revert.append((self._leases.pop(key), "health_degraded"))
            for lease, reason in to_revert:
                self._safe_revert(lease, reason=reason)
            self._stop.wait(self.check_interval_s)


class SafeProcessPriorityController:
    SAFE_LEVELS = ("below_normal", "normal", "above_normal")

    def __init__(self, guard: RollbackGuard):
        if psutil is None:
            raise RuntimeError("psutil is not installed.")
        self.guard = guard

    def _level_to_os_value(self, level: str) -> Any:
        if level not in self.SAFE_LEVELS:
            raise ValueError(f"Unsupported level '{level}'")
        if sys.platform.startswith("win"):
            return {
                "below_normal": psutil.BELOW_NORMAL_PRIORITY_CLASS,
                "normal": psutil.NORMAL_PRIORITY_CLASS,
                "above_normal": psutil.ABOVE_NORMAL_PRIORITY_CLASS,
            }[level]
        return {"below_normal": 5, "normal": 0, "above_normal": -5}[level]

    def apply_with_rollback(
        self,
        pid: int,
        level: str,
        ttl_s: float = 20.0,
        health_check_fn: Callable[[], bool] | None = None,
    ) -> dict[str, Any]:
        proc = psutil.Process(pid)
        original_val = proc.nice()
        target_val = self._level_to_os_value(level)
        if target_val == original_val:
            return {"status": "unchanged", "original": original_val}
        proc.nice(target_val)
        verified_val = proc.nice()

        def _revert(prev_val: Any) -> None:
            p = psutil.Process(pid)
            if p.is_running():
                p.nice(prev_val)

        self.guard.register(
            AppliedLease(
                name=f"proc_prio_{pid}",
                original_state=original_val,
                applied_state=verified_val,
                expires_at=time.monotonic() + max(1.0, ttl_s),
                rollback_fn=_revert,
                health_check_fn=health_check_fn,
            )
        )
        return {"status": "applied", "original": original_val, "applied": verified_val}


class SafePowerProfileController:
    WINDOWS_SCHEMES = {
        "balanced": "381b4222-f694-41f0-9685-ff5bb260df2e",
        "performance": "8c5e7fda-e8bf-4a96-9a85-a6e23a8c635c",
        "power-saver": "a1841308-3541-4fab-bc81-f71556f20b4a",
    }
    LINUX_PROFILES = {"balanced", "performance", "power-saver"}

    def __init__(self, guard: RollbackGuard):
        self.guard = guard

    def get_current_profile(self) -> Any:
        if sys.platform.startswith("win"):
            out = subprocess.check_output(["powercfg", "/getactivescheme"], text=True, stderr=subprocess.STDOUT)
            m = re.search(r"([0-9a-fA-F]{8}-(?:[0-9a-fA-F]{4}-){3}[0-9a-fA-F]{12})", out)
            if not m:
                raise RuntimeError("Unable to parse Windows power scheme GUID.")
            return m.group(1).lower()
        if sys.platform.startswith("linux"):
            if not shutil.which("powerprofilesctl"):
                raise RuntimeError("powerprofilesctl not installed.")
            return subprocess.check_output(["powerprofilesctl", "get"], text=True, stderr=subprocess.STDOUT).strip()
        raise RuntimeError(f"Unsupported OS: {sys.platform}")

    def _set_profile_raw(self, raw_target: Any) -> None:
        if sys.platform.startswith("win"):
            subprocess.run(["powercfg", "/setactive", str(raw_target)], check=True, capture_output=True, text=True)
        elif sys.platform.startswith("linux"):
            subprocess.run(["powerprofilesctl", "set", str(raw_target)], check=True, capture_output=True, text=True)

    def apply_with_rollback(
        self,
        profile_name: str,
        ttl_s: float = 20.0,
        health_check_fn: Callable[[], bool] | None = None,
    ) -> dict[str, Any]:
        original = self.get_current_profile()
        key = profile_name.lower()
        if sys.platform.startswith("win"):
            if key not in self.WINDOWS_SCHEMES:
                raise ValueError(f"Unknown Windows power profile '{profile_name}'")
            target = self.WINDOWS_SCHEMES[key]
        elif sys.platform.startswith("linux"):
            if key not in self.LINUX_PROFILES:
                raise ValueError(f"Unknown Linux power profile '{profile_name}'")
            target = key
        else:
            raise RuntimeError(f"Unsupported OS: {sys.platform}")

        if str(target).lower() == str(original).lower():
            return {"status": "unchanged", "original": original}
        self._set_profile_raw(target)
        self.guard.register(
            AppliedLease(
                name="system_power_profile",
                original_state=original,
                applied_state=target,
                expires_at=time.monotonic() + max(1.0, ttl_s),
                rollback_fn=self._set_profile_raw,
                health_check_fn=health_check_fn,
            )
        )
        return {"status": "applied", "original": original, "applied": target}


# =====================================================================
# 7. Pluggable I/O, Game/Streamer Feed, Multi-Peer LAN Mesh & 4-Bot Swarm v2
# =====================================================================

class IngressSource(ABC):
    @abstractmethod
    def poll_batch(self, max_items: int = 128) -> list[dict[str, Any]]:
        raise NotImplementedError


class BackendWorker(ABC):
    @abstractmethod
    def execute(self, item: dict[str, Any], channel_id: int, freq_hz: float) -> dict[str, Any]:
        raise NotImplementedError


class EgressSink(ABC):
    @abstractmethod
    def emit(self, record: dict[str, Any]) -> None:
        raise NotImplementedError


class QueueIngress(IngressSource):
    def __init__(self, maxsize: int = 25_000):
        self.in_queue: queue.Queue[dict[str, Any]] = queue.Queue(maxsize=maxsize)
        self._seq = 0
        self._lock = threading.Lock()
        self.external_drops = 0

    def push_external(self, payload: dict[str, Any], priority: int = 1, timing_offset_s: float = 0.0) -> bool:
        with self._lock:
            self._seq += 1
            seq = self._seq
        item = {
            "id": seq,
            "priority": max(1, min(10, priority)),
            "ts_in": time.perf_counter() + timing_offset_s,
            "payload": payload,
        }
        try:
            self.in_queue.put_nowait(item)
            return True
        except queue.Full:
            with self._lock:
                self.external_drops += 1
            return False

    def poll_batch(self, max_items: int = 128) -> list[dict[str, Any]]:
        batch: list[dict[str, Any]] = []
        for _ in range(max_items):
            try:
                batch.append(self.in_queue.get_nowait())
            except queue.Empty:
                break
        return batch


class GameStreamerFeedAdapter(IngressSource):
    EVENT_TYPES = ("frame_tick", "input_burst", "chat_hype", "scene_cut", "shock_spike")

    def __init__(self, external_fetcher: Callable[[], list[dict[str, Any]]] | None = None):
        self.enabled = False
        self.shock_burst_mode = False
        self.external_fetcher = external_fetcher
        self._seq = 0

    def trigger_shock_spike(self) -> None:
        self.shock_burst_mode = True

    def poll_batch(self, max_items: int = 128) -> list[dict[str, Any]]:
        if not self.enabled:
            return []

        items: list[dict[str, Any]] = []
        if self.external_fetcher is not None:
            try:
                raw_events = self.external_fetcher() or []
                for ev in raw_events[:max_items]:
                    self._seq += 1
                    items.append(
                        {
                            "id": f"feed_{self._seq}",
                            "priority": int(ev.get("priority", 5)),
                            "ts_in": time.perf_counter(),
                            "payload": dict(ev),
                        }
                    )
            except Exception:
                pass

        burst_count = 24 if self.shock_burst_mode else 5
        for i in range(min(max_items - len(items), burst_count)):
            self._seq += 1
            ev_type = "shock_spike" if self.shock_burst_mode else random.choice(self.EVENT_TYPES[:-1])
            prio = 9 if ev_type == "shock_spike" else random.randint(2, 6)
            items.append(
                {
                    "id": f"gs_{self._seq}",
                    "priority": prio,
                    "ts_in": time.perf_counter(),
                    "payload": {
                        "source": "game_streamer_feed",
                        "event": ev_type,
                        "value": (12 + i) if ev_type == "shock_spike" else random.randint(1, 6),
                        "anomaly_hint": ev_type == "shock_spike",
                    },
                }
            )

        self.shock_burst_mode = False
        return items


class MeshSyncHTTPServer:
    def __init__(self, port: int = 8765, discovery_port: int = 8766):
        self.port = port
        self.discovery_port = discovery_port
        self.node_id = f"node_{uuid.uuid4().hex[:8]}"
        self._lock = threading.Lock()
        self.local_state: dict[str, Any] = {"node_id": self.node_id, "port": self.port, "band_regime_matrix": [], "custom_rules": []}
        self.discovered_peers: dict[str, tuple[str, int, float]] = {}
        self.peer_updates: deque[dict[str, Any]] = deque(maxlen=25)
        self._server: ThreadingHTTPServer | None = None
        self._http_thread: threading.Thread | None = None
        self._udp_sock: socket.socket | None = None
        self._stop = threading.Event()
        self._disc_thread: threading.Thread | None = None
        self.started = False

    def update_local_state(self, matrix: list[list[float]], rules: list[dict[str, Any]]) -> None:
        with self._lock:
            self.local_state = {
                "node_id": self.node_id,
                "port": self.port,
                "ts": time.time(),
                "band_regime_matrix": matrix,
                "custom_rules": rules[:10],
            }

    def merge_matrix_and_rules(
        self,
        local_matrix: list[list[float]],
        local_rules: list[dict[str, Any]],
        remote_payload: dict[str, Any],
        blend_alpha: float = 0.25,
    ) -> tuple[list[list[float]], list[dict[str, Any]], int]:
        merged = [list(row) for row in local_matrix]
        remote_mat = remote_payload.get("band_regime_matrix")
        if isinstance(remote_mat, list) and len(remote_mat) == len(merged):
            for b in range(len(merged)):
                if isinstance(remote_mat[b], list) and len(remote_mat[b]) == len(merged[b]):
                    for r in range(len(merged[b])):
                        try:
                            rv = float(remote_mat[b][r])
                            merged[b][r] = round(max(0.4, min(2.2, (1.0 - blend_alpha) * merged[b][r] + blend_alpha * rv)), 4)
                        except (TypeError, ValueError):
                            pass

        out_rules = list(local_rules)
        existing_names = {str(r.get("name")) for r in out_rules if isinstance(r, dict)}
        added = 0
        ext_rules = remote_payload.get("custom_rules", [])
        if isinstance(ext_rules, list):
            for r in ext_rules:
                if isinstance(r, dict) and r.get("name") and str(r.get("name")) not in existing_names and len(out_rules) < 16:
                    out_rules.append(dict(r))
                    existing_names.add(str(r.get("name")))
                    added += 1
        return merged, out_rules, added

    def _broadcast_discovery(self) -> None:
        msg = json.dumps({"type": "testbench_peer", "node_id": self.node_id, "sync_port": self.port}).encode("utf-8")
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
            s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
            s.settimeout(0.5)
            for target_ip in ("255.255.255.255", "127.0.0.1"):
                try:
                    s.sendto(msg, (target_ip, self.discovery_port))
                except Exception:
                    pass
            s.close()
        except Exception:
            pass

    def _discovery_loop(self) -> None:
        while not self._stop.is_set():
            self._broadcast_discovery()
            if self._udp_sock is not None:
                for _ in range(4):
                    try:
                        data, addr = self._udp_sock.recvfrom(1024)
                        pkt = json.loads(data.decode("utf-8", errors="replace"))
                        if isinstance(pkt, dict) and pkt.get("type") == "testbench_peer":
                            pid = str(pkt.get("node_id", ""))
                            pport = int(pkt.get("sync_port", self.port))
                            if pid and pid != self.node_id:
                                with self._lock:
                                    self.discovered_peers[pid] = (addr[0], pport, time.monotonic())
                    except socket.timeout:
                        break
                    except Exception:
                        break
            self._stop.wait(2.0)

    def get_peer_endpoints(self) -> list[str]:
        now = time.monotonic()
        endpoints: list[str] = [f"http://127.0.0.1:{self.port}/sync"]
        with self._lock:
            stale = [k for k, (_ip, _pt, ts) in self.discovered_peers.items() if now - ts > 12.0]
            for k in stale:
                del self.discovered_peers[k]
            for _pid, (ip, pt, _ts) in self.discovered_peers.items():
                url = f"http://{ip}:{pt}/sync"
                if url not in endpoints:
                    endpoints.append(url)
        return endpoints

    def start(self) -> bool:
        if self.started:
            return True
        self._stop.clear()
        outer = self

        class Handler(BaseHTTPRequestHandler):
            def do_GET(self) -> None:
                if self.path.startswith("/sync"):
                    with outer._lock:
                        payload = json.dumps(outer.local_state).encode("utf-8")
                    self.send_response(200)
                    self.send_header("Content-Type", "application/json")
                    self.send_header("Content-Length", str(len(payload)))
                    self.end_headers()
                    self.wfile.write(payload)
                else:
                    self.send_response(404)
                    self.end_headers()

            def do_POST(self) -> None:
                if self.path.startswith("/sync"):
                    length = int(self.headers.get("Content-Length", "0") or "0")
                    body = self.rfile.read(min(length, 65536)).decode("utf-8", errors="replace")
                    try:
                        data = json.loads(body)
                        if isinstance(data, dict):
                            with outer._lock:
                                outer.peer_updates.appendleft(data)
                                pid = str(data.get("node_id", ""))
                                pport = int(data.get("port", outer.port))
                                if pid and pid != outer.node_id:
                                    outer.discovered_peers[pid] = (self.client_address[0], pport, time.monotonic())
                    except Exception:
                        pass
                    resp = b'{"status":"ok"}'
                    self.send_response(200)
                    self.send_header("Content-Type", "application/json")
                    self.send_header("Content-Length", str(len(resp)))
                    self.end_headers()
                    self.wfile.write(resp)
                else:
                    self.send_response(404)
                    self.end_headers()

            def log_message(self, format: str, *args: Any) -> None:
                return

        for candidate_port in range(self.port, self.port + 11):
            try:
                self._server = ThreadingHTTPServer(("0.0.0.0", candidate_port), Handler)
                self.port = candidate_port
                self._http_thread = threading.Thread(target=self._server.serve_forever, daemon=True)
                self._http_thread.start()
                try:
                    udp = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
                    udp.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
                    udp.bind(("", self.discovery_port))
                    udp.settimeout(0.25)
                    self._udp_sock = udp
                except Exception:
                    self._udp_sock = None
                self._disc_thread = threading.Thread(target=self._discovery_loop, daemon=True)
                self._disc_thread.start()
                self.started = True
                return True
            except Exception:
                continue
        self.started = False
        return False

    def stop(self) -> None:
        self._stop.set()
        if self._udp_sock is not None:
            try:
                self._udp_sock.close()
            except Exception:
                pass
            self._udp_sock = None
        if self._server is not None:
            try:
                self._server.shutdown()
                self._server.server_close()
            except Exception:
                pass
            self._server = None
        self.started = False


class WebSamplerBotPool:
    """
    v2 4-Role Specialized Swarm:
      Bot #1 — Telemetry & Stress Harvester (live endpoint jitter/bursts into QueueIngress)
      Bot #2 — Research & Tuning Scout (root-cause queries -> LLM context)
      Bot #3 — Chaos / Red-Team Bot (timed adversarial scenarios + CoT recovery grading)
      Bot #4 — Peer-to-Peer Mesh Sync Bot (LAN discovery + localhost:8765/sync weight & rule merge)
    """

    ROOT_CAUSE_TOPICS = {
        "worker_fault_storm": "circuit breaker backoff retry storm isolation",
        "ingress_flood": "backpressure token bucket bounded queue shedding",
        "frequency_beat_congestion": "phase-locked loop jitter damping heterodyne beat cancellation",
        "os_cpu_starvation": "thread quantum pacing cpu affinity priority inversion",
        "nominal": "adaptive control loop predictive scheduling stability",
    }

    def __init__(self, num_bots: int = 4):
        self.num_bots = max(4, min(8, num_bots))
        self.enabled = False
        self.custom_query = ""
        self._cursor = 0
        self.samples: deque[str] = deque(maxlen=35)
        self.research_notes: deque[str] = deque(maxlen=15)
        self.chaos_grades: deque[str] = deque(maxlen=15)
        self.sample_count = 0
        self._lock = threading.Lock()
        self.mesh_server = MeshSyncHTTPServer(port=8765, discovery_port=8766)

    def set_custom_query(self, query_text: str) -> None:
        with self._lock:
            self.custom_query = query_text.strip()

    def _record_sample(self, text: str) -> str:
        with self._lock:
            self.sample_count += 1
            self.samples.appendleft(text)
        return text

    def run_bot1_harvester(self, ingress: QueueIngress) -> str:
        t0 = time.perf_counter()
        url = self.custom_query if self.custom_query.startswith(("http://", "https://")) else "https://api.github.com/events?per_page=10"
        payload_bytes = 256
        live_tag = "live_http"
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "TestBenchHarvester/2.0"})
            with urllib.request.urlopen(req, timeout=4.5) as resp:
                raw = resp.read(2048)
                payload_bytes = max(64, len(raw))
                if b"DOCTYPE html" in raw[:120] or len(raw) == 0:
                    raise ValueError("non-json/empty")
        except Exception:
            live_tag = "jitter_sim"
            payload_bytes = random.randint(180, 1400)

        jitter_ms = round((time.perf_counter() - t0) * 1000.0, 2)
        burst_n = max(3, min(22, int(payload_bytes / 110) + int(jitter_ms / 40)))
        for idx in range(burst_n):
            ingress.push_external(
                {
                    "source": "bot1_harvester",
                    "mode": live_tag,
                    "jitter_ms": jitter_ms,
                    "bytes": payload_bytes,
                    "value": 1 + (idx % 7),
                    "anomaly_hint": burst_n >= 16 and idx == 0,
                },
                priority=7 if burst_n >= 16 else 3,
            )
        return self._record_sample(f"[Bot#1 Harvester:{live_tag}] {burst_n} pkts jitter={jitter_ms}ms bytes={payload_bytes}")

    def run_bot2_research_scout(self, root_cause: str) -> str:
        with self._lock:
            q = self.custom_query if (self.custom_query and not self.custom_query.startswith("http")) else self.ROOT_CAUSE_TOPICS.get(root_cause, self.ROOT_CAUSE_TOPICS["nominal"])
        encoded = urllib.parse.quote(q)
        url = f"https://api.duckduckgo.com/?q={encoded}&format=json&no_html=1&skip_disambig=1"
        summary = f"[Bot#2 Scout:{root_cause}] '{q[:32]}' -> damp high-freq beat & bound queue depth"
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "TestBenchScout/2.0"})
            with urllib.request.urlopen(req, timeout=4.5) as resp:
                data = json.loads(resp.read().decode("utf-8", errors="replace"))
            abstract = (data.get("AbstractText") or data.get("Answer") or "").strip()
            if abstract:
                summary = f"[Bot#2 Scout:{root_cause}] {abstract[:95]}"
        except Exception:
            pass
        with self._lock:
            self.research_notes.appendleft(summary)
        return self._record_sample(summary)

    def run_bot3_chaos_redteam(self, engine: "UnifiedTestBenchEngine") -> str:
        scenario = random.choice(["delay_creep", "drought_then_spike", "clock_drift"])
        pre_heals = engine.ai.self_heal_count
        if scenario == "delay_creep":
            engine.worker.artificial_delay_s = min(0.012, engine.worker.artificial_delay_s + 0.004)
            for k in range(18):
                engine.ingress.push_external({"source": "chaos_bot3", "scenario": scenario, "value": k + 1}, priority=7)
        elif scenario == "drought_then_spike":
            for k in range(36):
                engine.ingress.push_external({"source": "chaos_bot3", "scenario": scenario, "value": 10 + k}, priority=9, timing_offset_s=-0.03)
        else:
            engine.inject_sim_clock_skew(random.choice([-25.0, +30.0]))

        time.sleep(0.25)
        post_heals = engine.ai.self_heal_count
        recovered_fast = (post_heals > pre_heals) or (engine.lookahead.predictor.regime != "SATURATION_CLIFF")
        grade = "A (fast CoT adaptation)" if recovered_fast else "B (absorbing under load)"
        msg = f"[Bot#3 Chaos:{scenario}] Grade={grade} heals={pre_heals}->{post_heals}"
        with self._lock:
            self.chaos_grades.appendleft(msg)
        return self._record_sample(msg)

    def run_bot4_mesh_sync(self, engine: "UnifiedTestBenchEngine") -> str:
        self.mesh_server.start()
        with engine._lock:
            mat = [list(row) for row in engine.ai.band_regime_matrix]
            rules = list(engine.ai.custom_rules[:8])
        self.mesh_server.update_local_state(mat, rules)

        peers = self.mesh_server.get_peer_endpoints()
        synced_rules = 0
        merged_peers = 0
        body = json.dumps(self.mesh_server.local_state).encode("utf-8")

        for peer_url in peers:
            try:
                req = urllib.request.Request(peer_url, data=body, headers={"Content-Type": "application/json"}, method="POST")
                with urllib.request.urlopen(req, timeout=2.5) as _resp:
                    pass
                with urllib.request.urlopen(peer_url, timeout=2.5) as resp2:
                    remote = json.loads(resp2.read().decode("utf-8", errors="replace"))
                if isinstance(remote, dict):
                    with engine._lock:
                        new_mat, new_rules, added = self.mesh_server.merge_matrix_and_rules(
                            engine.ai.band_regime_matrix,
                            engine.ai.custom_rules,
                            remote,
                            blend_alpha=0.25,
                        )
                        engine.ai.band_regime_matrix = new_mat
                        engine.ai.custom_rules = new_rules
                        synced_rules += added
                        merged_peers += 1
            except Exception:
                continue

        return self._record_sample(
            f"[Bot#4 LANMesh:{len(peers)} ep, merged={merged_peers}] shared {len(rules)} rules, +{synced_rules} new"
        )

    def sample_once(self, custom_query: str | None = None, engine: "UnifiedTestBenchEngine | None" = None) -> str:
        if custom_query is not None:
            self.set_custom_query(custom_query)
        with self._lock:
            slot = self._cursor % 4
            self._cursor += 1
        if engine is None:
            return self.run_bot2_research_scout("nominal")
        if slot == 0:
            return self.run_bot1_harvester(engine.ingress)
        if slot == 1:
            return self.run_bot2_research_scout(engine.ai.last_root_cause)
        if slot == 2:
            return self.run_bot3_chaos_redteam(engine)
        return self.run_bot4_mesh_sync(engine)

    def recent_samples(self) -> list[str]:
        with self._lock:
            return list(self.samples)

    def stop(self) -> None:
        self.mesh_server.stop()


class DefaultBackendWorker(BackendWorker):
    def __init__(self):
        self.artificial_delay_s = 0.0
        self.timing_jitter_ms = 0.0
        self.fault_rate = 0.0

    def execute(self, item: dict[str, Any], channel_id: int, freq_hz: float) -> dict[str, Any]:
        jitter_s = 0.0
        if self.timing_jitter_ms > 0.0:
            jitter_s = random.uniform(-self.timing_jitter_ms, self.timing_jitter_ms) / 1000.0
        sleep_s = max(0.0, self.artificial_delay_s + jitter_s)
        if sleep_s > 0.0:
            time.sleep(sleep_s)

        if self.fault_rate > 0.0 and random.random() < self.fault_rate:
            raise RuntimeError(f"Simulated worker fault on channel {channel_id}")

        payload = item.get("payload", {})
        val = payload.get("value", 1)
        ts_out = time.perf_counter()
        latency_ms = max(0.0, (ts_out - item["ts_in"]) * 1000.0)
        return {
            "id": item["id"],
            "priority": item.get("priority", 1),
            "channel_id": channel_id,
            "freq_hz": round(freq_hz, 2),
            "ai_injected": bool(payload.get("ai_foresight", False)),
            "ai_hint": payload.get("hint", ""),
            "ts_in": item["ts_in"],
            "ts_out": ts_out,
            "injected_jitter_ms": round(jitter_s * 1000.0, 3),
            "latency_ms": round(latency_ms, 3),
            "result": val * 2,
        }


class JsonlEgress(EgressSink):
    def __init__(self, filepath: str = "testbench_egress.jsonl", max_recent: int = 250, flush_interval_s: float = 0.25, batch_threshold: int = 100):
        self.filepath = filepath
        self.max_recent = max_recent
        self.flush_interval_s = flush_interval_s
        self.batch_threshold = batch_threshold
        self.recent: deque[dict[str, Any]] = deque(maxlen=max_recent)
        self._pending_lines: list[str] = []
        self._last_flush = time.monotonic()
        self._lock = threading.Lock()
        self._stop = threading.Event()
        self._flusher = threading.Thread(target=self._flush_loop, daemon=True)
        self._flusher.start()
        atexit.register(self.flush)

    def emit(self, record: dict[str, Any]) -> None:
        line = json.dumps(record) + "\n"
        should_flush = False
        with self._lock:
            self.recent.append(record)
            self._pending_lines.append(line)
            if len(self._pending_lines) >= self.batch_threshold or (time.monotonic() - self._last_flush) >= self.flush_interval_s:
                should_flush = True
        if should_flush:
            self.flush()

    def flush(self) -> None:
        with self._lock:
            if not self._pending_lines:
                self._last_flush = time.monotonic()
                return
            lines = self._pending_lines
            self._pending_lines = []
            self._last_flush = time.monotonic()
        try:
            with open(self.filepath, "a", encoding="utf-8") as f:
                f.writelines(lines)
        except Exception:
            pass

    def _flush_loop(self) -> None:
        while not self._stop.is_set():
            self._stop.wait(self.flush_interval_s)
            self.flush()

    def close(self) -> None:
        self._stop.set()
        self.flush()


class RunComparisonLogger:
    def __init__(self, jsonl_path: str = "testbench_runs.jsonl", csv_path: str = "testbench_runs.csv"):
        self.jsonl_path = jsonl_path
        self.csv_path = csv_path
        self._lock = threading.Lock()

    def record_run(self, summary: dict[str, Any]) -> None:
        with self._lock:
            with open(self.jsonl_path, "a", encoding="utf-8") as jf:
                jf.write(json.dumps(summary) + "\n")

            fieldnames = [
                "timestamp",
                "label",
                "workload",
                "regime",
                "resonance_lock",
                "winning_shadow",
                "ai_control_mode",
                "scheduler_mode",
                "ai_freq_mix",
                "foresight_inject_mode",
                "ai_injected_packets",
                "anomalies_detected",
                "web_samples_fetched",
                "duration_s",
                "ingress_pushed",
                "processed",
                "dropped",
                "worker_errors",
                "drop_rate",
                "throughput_per_s",
                "avg_latency_ms",
                "p95_latency_ms",
                "frame_time_ms",
                "cpu_gpu_skew_ms",
                "self_heal_actions",
                "top_reasoning_chain",
            ]
            write_header = False
            try:
                with open(self.csv_path, "r", encoding="utf-8") as rf:
                    if not rf.read(1):
                        write_header = True
            except FileNotFoundError:
                write_header = True

            row = {k: summary.get(k, "") for k in fieldnames}
            with open(self.csv_path, "a", newline="", encoding="utf-8") as cf:
                writer = csv.DictWriter(cf, fieldnames=fieldnames)
                if write_header:
                    writer.writeheader()
                writer.writerow(row)


# =====================================================================
# 8. Telemetry, Forecaster, 9-Stage Reflective CoT, TD(λ), Recipes & Rollback
# =====================================================================

class SystemTelemetryCollector:
    def __init__(self, web_probe: RealSystemAndWebTelemetryProbe | None = None):
        self._proc = psutil.Process() if psutil else None
        self.web_probe = web_probe
        if psutil:
            psutil.cpu_percent(interval=None)

    def collect(self, sim_frame_time_ms: float = 16.67, gpu_load_hint: float | None = None) -> dict[str, Any]:
        now = time.perf_counter()
        if psutil:
            cpu_total = float(psutil.cpu_percent(interval=None))
            vm = psutil.virtual_memory()
            mem_used_pct = float(vm.percent)
            mem_avail_gb = round(float(vm.available) / (1024 ** 3), 2)
            try:
                load_1m = float(psutil.getloadavg()[0])
            except (AttributeError, OSError):
                load_1m = cpu_total / 25.0
            try:
                proc_threads = int(self._proc.num_threads()) if self._proc else 1
            except Exception:
                proc_threads = 1
        else:
            cpu_total = min(100.0, max(5.0, (sim_frame_time_ms / 16.67) * 28.0 + random.uniform(-3.0, 3.0)))
            mem_used_pct = 52.0 + random.uniform(-1.5, 1.5)
            mem_avail_gb = 4.0
            load_1m = cpu_total / 30.0
            proc_threads = threading.active_count()

        web_snap = self.web_probe.snapshot() if self.web_probe else {
            "net_rx_kbps": 0.0,
            "net_tx_kbps": 0.0,
            "web_rtt_ms": 0.0,
            "web_avg_rtt_ms": 0.0,
            "web_reachable": False,
            "web_status": "disabled",
        }

        net_stress = min(18.0, (float(web_snap.get("net_rx_kbps", 0.0)) + float(web_snap.get("net_tx_kbps", 0.0))) / 512.0)
        rtt_stress = min(12.0, float(web_snap.get("web_rtt_ms", 0.0)) / 120.0) if web_snap.get("web_reachable") else 0.0

        if gpu_load_hint is not None:
            gpu_util = max(0.0, min(100.0, gpu_load_hint + net_stress * 0.5))
        else:
            gpu_util = max(0.0, min(100.0, 0.7 * cpu_total + 0.3 * min(100.0, sim_frame_time_ms * 3.2) + net_stress * 0.5))

        effective_ft = round(sim_frame_time_ms + net_stress * 0.25 + rtt_stress * 0.20, 2)
        cpu_gpu_skew_ms = max(0.1, abs(effective_ft - 16.67) + random.uniform(0.1, 1.4))

        return {
            "ts": now,
            "os": platform.system(),
            "cpu_pct": round(cpu_total, 2),
            "mem_pct": round(mem_used_pct, 2),
            "mem_avail_gb": mem_avail_gb,
            "load_1m": round(load_1m, 2),
            "threads": proc_threads,
            "gpu_util_pct": round(gpu_util, 2),
            "frame_time_ms": effective_ft,
            "cpu_gpu_skew_ms": round(cpu_gpu_skew_ms, 2),
            "net_rx_kbps": web_snap.get("net_rx_kbps", 0.0),
            "net_tx_kbps": web_snap.get("net_tx_kbps", 0.0),
            "web_rtt_ms": web_snap.get("web_rtt_ms", 0.0),
            "web_avg_rtt_ms": web_snap.get("web_avg_rtt_ms", 0.0),
            "web_reachable": bool(web_snap.get("web_reachable", False)),
            "web_status": str(web_snap.get("web_status", "unknown")),
        }


@dataclass
class TunableSetting:
    name: str
    value: float
    min_val: float
    max_val: float
    step: float
    has_frequency: bool = True
    description: str = ""


@dataclass
class PendingProposal:
    proposal_id: int
    setting_name: str
    old_value: float
    proposed_value: float
    verdict: str
    confidence: float
    reason: str
    patch_payload: dict[str, Any] = field(default_factory=dict)


@dataclass
class ReasoningStep:
    stage: str
    detail: str


@dataclass
class ActiveHealRecipe:
    name: str
    ticks_remaining: int
    buffer_bonus: float
    offset_delta_hz: float
    target_waveform: str
    pre_utility: float
    applied_at_tick: int
    prev_offset_hz: float
    prev_waveform: str
    prev_buffer_cap: float
    verified: bool = False
    status_tag: str = "PENDING_VERIFY"


class PredictiveForecaster:
    """
    Tracks both cumulative and sliding-window instantaneous arrival/egress rates
    alongside Holt double exponential smoothing for exogenous burst anticipation.
    """

    def __init__(self, horizon_s: float = 0.25, alpha: float = 0.45, beta: float = 0.25):
        self.horizon_s = horizon_s
        self.alpha = alpha
        self.beta = beta
        self._level: float | None = None
        self._trend: float = 0.0
        self._fill_history: deque[tuple[float, float]] = deque(maxlen=40)
        self._push_window: deque[tuple[float, int]] = deque(maxlen=30)
        self._proc_window: deque[tuple[float, int]] = deque(maxlen=30)
        self.instant_ingress_rate: float = 0.0
        self.instant_egress_rate: float = 0.0

    def reset(self) -> None:
        self._level = None
        self._trend = 0.0
        self._fill_history.clear()
        self._push_window.clear()
        self._proc_window.clear()
        self.instant_ingress_rate = 0.0
        self.instant_egress_rate = 0.0

    def set_horizon_s(self, horizon_s: float) -> None:
        self.horizon_s = max(0.02, min(2.0, horizon_s))

    def record_window_counts(self, now_mono: float, pushed_delta: int, processed_delta: int) -> tuple[float, float]:
        self._push_window.append((now_mono, max(0, pushed_delta)))
        self._proc_window.append((now_mono, max(0, processed_delta)))
        if len(self._push_window) >= 2:
            dt_w = max(0.05, self._push_window[-1][0] - self._push_window[0][0])
            sum_in = sum(c for _t, c in list(self._push_window)[1:])
            self.instant_ingress_rate = round(sum_in / dt_w, 2)
        if len(self._proc_window) >= 2:
            dt_p = max(0.05, self._proc_window[-1][0] - self._proc_window[0][0])
            sum_out = sum(c for _t, c in list(self._proc_window)[1:])
            self.instant_egress_rate = round(sum_out / dt_p, 2)
        return self.instant_ingress_rate, self.instant_egress_rate

    def update_and_predict(
        self,
        sim_time: float,
        fill_ratio: float,
        ingress_rate: float,
        egress_rate: float,
        capacity: int,
        exogenous_cadence: float = 0.0,
    ) -> tuple[float, float]:
        self._fill_history.append((sim_time, fill_ratio))
        if self._level is None:
            self._level = fill_ratio
            self._trend = 0.0
        else:
            prev_level = self._level
            new_level = self.alpha * fill_ratio + (1.0 - self.alpha) * (prev_level + self._trend)
            self._trend = self.beta * (new_level - prev_level) + (1.0 - self.beta) * self._trend
            self._level = new_level

        eff_in = 0.7 * self.instant_ingress_rate + 0.3 * ingress_rate if self.instant_ingress_rate > 0.0 else ingress_rate
        eff_out = 0.7 * self.instant_egress_rate + 0.3 * egress_rate if self.instant_egress_rate > 0.0 else egress_rate
        net_rate_vel = (eff_in - eff_out) / max(1, capacity)
        blended_vel = 0.50 * self._trend + 0.50 * net_rate_vel + exogenous_cadence * 0.04
        steps_equiv = max(1.0, self.horizon_s / 0.05)
        predicted_fill = max(0.0, min(1.25, (self._level or fill_ratio) + blended_vel * min(12.0, steps_equiv) * 0.05))
        return blended_vel, predicted_fill


class AdaptiveTweakAndHealingController:
    SCHEDULER_MODES = [
        "ai_predictive_weights",
        "latency_aware",
        "weighted_fair",
        "highest_freq_first",
        "lowest_freq_first",
    ]
    AI_CONTROL_MODES = [
        "ai_auto",
        "ai_plus_manual_bias",
        "manual_lock",
    ]

    def __init__(self, num_channels: int = 100):
        self.num_channels = num_channels
        self.channel_weights = [1.0 for _ in range(num_channels)]
        self.eligibility_traces = [0.0 for _ in range(num_channels)]
        self.td_lambda = 0.72
        self.band_regime_matrix: list[list[float]] = [[1.0 for _ in REGIMES] for _ in range(NUM_BANDS)]
        self.mode_weights = {m: 1.0 for m in self.SCHEDULER_MODES}
        self.mode_weights["ai_predictive_weights"] = 1.3

        self.objective_weights = ObjectiveWeights()
        self.learning_rate = 0.08
        self.manual_weight_bias = 0.0
        self.self_heal_count = 0
        self.last_healing_action = "None"
        self.last_root_cause = "nominal"
        self.last_tier_escalated = "Tier-0 Nominal"
        self.last_verification_tag = "NONE"
        self.reasoning_chain: list[ReasoningStep] = []
        self._prev_score: float | None = None
        self._action_history: deque[int] = deque(maxlen=12)
        self._step_counter = 0

        self.active_recipe: ActiveHealRecipe | None = None
        self.recipe_history: deque[str] = deque(maxlen=20)

        self.baseline_settings: dict[str, float] = {}
        self.baseline_metrics: dict[str, float] = {}
        self.has_baseline = False
        self.ask_user_enabled = True
        self.fluid_auto_apply = False
        self.cooldown_ticks = 0
        self.active_experiment: dict[str, Any] | None = None
        self.pending_proposals: deque[PendingProposal] = deque(maxlen=20)
        self.decision_history: deque[str] = deque(maxlen=40)
        self._prop_seq = 0
        self._tweak_cursor = 0

        self.telemetry_ring: deque[dict[str, Any]] = deque(maxlen=25)
        self.failed_rules_memory: list[str] = []
        self._rule_eval_tracker: dict[str, dict[str, Any]] = {}

        self.custom_rules: list[dict[str, Any]] = [
            {
                "name": "gaming_high_p95_beat_pulse",
                "workload": "gaming_cpu_gpu",
                "min_p95_ms": 50.0,
                "force_waveform": "beat_pulse",
                "source": "builtin",
                "uses": 0,
                "wins": 0,
                "win_rate": 0.5,
                "avg_utility_delta": 0.0,
            }
        ]

        self.tunable_settings: dict[str, TunableSetting] = {
            "sched_quantum_ms": TunableSetting("sched_quantum_ms", 20.0, 4.0, 80.0, 4.0, True, "Tick quantum freq"),
            "pipe_buffer_cap": TunableSetting("pipe_buffer_cap", 600.0, 150.0, 1600.0, 100.0, False, "Main pipe buffer capacity"),
            "cpu_gpu_pacing_bias": TunableSetting("cpu_gpu_pacing_bias", 0.0, -0.5, 0.5, 0.1, True, "CPU-GPU pacing freq"),
            "channel_weight_gain": TunableSetting("channel_weight_gain", 1.0, 0.4, 2.2, 0.15, True, "Channel gain freq"),
            "forecast_horizon_ms": TunableSetting("forecast_horizon_ms", 250.0, 60.0, 900.0, 70.0, True, "Forecast sampling freq"),
        }

    def reset(self) -> None:
        self.channel_weights = [1.0 for _ in range(self.num_channels)]
        self.eligibility_traces = [0.0 for _ in range(self.num_channels)]
        self.mode_weights = {m: 1.0 for m in self.SCHEDULER_MODES}
        self.mode_weights["ai_predictive_weights"] = 1.3
        self.self_heal_count = 0
        self.last_healing_action = "None"
        self.last_root_cause = "nominal"
        self.last_tier_escalated = "Tier-0 Nominal"
        self.last_verification_tag = "NONE"
        self.reasoning_chain = []
        self._prev_score = None
        self._action_history.clear()
        self.active_recipe = None
        self.active_experiment = None
        self.cooldown_ticks = 0
        self.pending_proposals.clear()
        self._rule_eval_tracker.clear()

    def record_channel_drain(self, ch_id: int, priority: int) -> None:
        if 0 <= ch_id < self.num_channels:
            prio_boost = 0.25 + 0.12 * max(1, min(10, priority))
            self.eligibility_traces[ch_id] = min(2.5, self.eligibility_traces[ch_id] + prio_boost)

    def decay_and_apply_td_lambda(self, td_error: float, regime: str) -> None:
        r_idx = REGIMES.index(regime) if regime in REGIMES else 1
        decay = max(0.1, min(0.95, self.td_lambda * 0.9))
        for i in range(self.num_channels):
            trace_val = self.eligibility_traces[i]
            if trace_val > 1e-4:
                b_idx = self._band_for_channel(i)
                delta_w = max(-0.08, min(0.08, self.learning_rate * td_error * trace_val * 0.35))
                self.channel_weights[i] = max(0.3, min(2.5, round(self.channel_weights[i] + delta_w, 4)))
                self.band_regime_matrix[b_idx][r_idx] = max(
                    0.4, min(2.2, round(self.band_regime_matrix[b_idx][r_idx] + delta_w * 0.25, 4))
                )
            self.eligibility_traces[i] = trace_val * decay

    def trigger_beat_lock_recipe(self, freq_bank: DualFrequencyGeneratorBank, pre_utility: float) -> ActiveHealRecipe:
        cap_st = self.tunable_settings["pipe_buffer_cap"]
        prev_cap = cap_st.value
        prev_off = freq_bank.ai_master_offset_hz
        prev_wave = freq_bank.ai_waveform

        bonus = round(cap_st.value * 0.15, 1)
        cap_st.value = min(cap_st.max_val, round(cap_st.value + bonus, 1))
        offset_d = -8.0 if freq_bank.ai_master_offset_hz >= 0 else +8.0
        freq_bank.nudge_ai_frequencies(delta_hz=offset_d)
        freq_bank.ai_waveform = "harmonic_step"

        rec = ActiveHealRecipe(
            name="BeatLockRecovery",
            ticks_remaining=10,
            buffer_bonus=bonus,
            offset_delta_hz=offset_d,
            target_waveform="harmonic_step",
            pre_utility=pre_utility,
            applied_at_tick=self._step_counter,
            prev_offset_hz=prev_off,
            prev_waveform=prev_wave,
            prev_buffer_cap=prev_cap,
        )
        self.active_recipe = rec
        self.recipe_history.appendleft(f"Started {rec.name} (+{bonus:.0f} cap for 10t, wave=harmonic_step)")
        return rec

    def step_active_recipe_and_verify(
        self,
        current_utility: float,
        resonance_lock: float,
        freq_bank: DualFrequencyGeneratorBank,
    ) -> str:
        rec = self.active_recipe
        if rec is None:
            return "NO_RECIPE"

        ticks_elapsed = self._step_counter - rec.applied_at_tick
        u_delta = current_utility - rec.pre_utility

        if ticks_elapsed >= 3 and not rec.verified and u_delta < -0.05:
            cap_st = self.tunable_settings["pipe_buffer_cap"]
            cap_st.value = rec.prev_buffer_cap
            freq_bank.ai_master_offset_hz = rec.prev_offset_hz
            freq_bank.ai_waveform = rec.prev_waveform
            fail_sig = f"AUTO_ROLLBACK {rec.name} at +{ticks_elapsed}t (du={u_delta:+.3f}, lock={resonance_lock:.2f})"
            self.failed_rules_memory.append(fail_sig)
            self.failed_rules_memory = self.failed_rules_memory[-12:]
            self.recipe_history.appendleft(fail_sig)
            self.active_recipe = None
            self.last_verification_tag = "AUTO_ROLLBACK"
            return "AUTO_ROLLBACK"

        if ticks_elapsed >= 2 and not rec.verified:
            rec.verified = True
            self.last_verification_tag = "VERIFIED_HEAL" if u_delta >= -0.02 else "FALSE_POSITIVE"
            rec.status_tag = self.last_verification_tag

        cap_st = self.tunable_settings["pipe_buffer_cap"]
        if resonance_lock > 0.85 and rec.buffer_bonus > 0.0:
            decay_amt = min(rec.buffer_bonus, max(10.0, rec.buffer_bonus * 0.35))
            cap_st.value = max(cap_st.min_val, round(cap_st.value - decay_amt, 1))
            rec.buffer_bonus = max(0.0, round(rec.buffer_bonus - decay_amt, 1))

        rec.ticks_remaining -= 1
        if rec.ticks_remaining <= 0:
            if rec.buffer_bonus > 0.0:
                cap_st.value = max(cap_st.min_val, round(cap_st.value - rec.buffer_bonus, 1))
            self.recipe_history.appendleft(f"Completed {rec.name} [{rec.status_tag}, du={u_delta:+.3f}]")
            self.active_recipe = None
        return self.last_verification_tag

    def _band_for_channel(self, ch_id: int) -> int:
        return min(NUM_BANDS - 1, max(0, (ch_id * NUM_BANDS) // max(1, self.num_channels)))

    def effective_channel_weights(self, regime: str = "STEADY") -> list[float]:
        r_idx = REGIMES.index(regime) if regime in REGIMES else 1
        out: list[float] = []
        for i, w in enumerate(self.channel_weights):
            b_idx = self._band_for_channel(i)
            matrix_factor = self.band_regime_matrix[b_idx][r_idx]
            out.append(max(0.1, min(3.0, w * matrix_factor + self.manual_weight_bias)))
        return out

    def apply_weight_preset(self, preset: str) -> None:
        if preset == "flat_1.0":
            self.channel_weights = [1.0 for _ in range(self.num_channels)]
            self.manual_weight_bias = 0.0
        elif preset == "low_band_boost":
            self.channel_weights = [1.6 if i < 35 else (1.0 if i < 70 else 0.6) for i in range(self.num_channels)]
        elif preset == "high_band_boost":
            self.channel_weights = [0.6 if i < 35 else (1.0 if i < 70 else 1.6) for i in range(self.num_channels)]
        elif preset == "wave_pattern":
            self.channel_weights = [1.0 + 0.5 * math.sin(i * 0.15) for i in range(self.num_channels)]

    def queue_external_patch_proposal(self, patch: dict[str, Any], source_label: str = "clipboard_llm") -> PendingProposal:
        self._prop_seq += 1
        cap_st = self.tunable_settings["pipe_buffer_cap"]
        if "param" in patch and "delta" in patch:
            setting_lbl = f"{patch['param']}({float(patch['delta']):+.3f})[{source_label}]"
            prop_val = round(float(patch["delta"]), 4)
        else:
            setting_lbl = f"patch[{source_label}]"
            prop_val = round(float(patch.get("pipe_buffer_cap", cap_st.value)), 2)
        prop = PendingProposal(
            proposal_id=self._prop_seq,
            setting_name=setting_lbl,
            old_value=round(cap_st.value, 2),
            proposed_value=prop_val,
            verdict="LLM_PATCH",
            confidence=0.84,
            reason=str(patch.get("reason") or patch.get("rationale") or f"keys={list(patch.keys())}")[:110],
            patch_payload=dict(patch),
        )
        self.pending_proposals.appendleft(prop)
        self.decision_history.appendleft(f"Queued #{prop.proposal_id} from {source_label}: {prop.reason}")
        return prop

    def synthesize_rule_from_anomaly(
        self,
        alert: AnomalyAlert,
        regime: str,
        skew_ms: float,
        p95_lat_ms: float,
        llm_bridge: WebLLMHelperBridge | None = None,
    ) -> dict[str, Any]:
        rule_name = f"auto_rule_{len(self.custom_rules) + 1}_{regime.lower()}"
        new_rule: dict[str, Any] = {
            "name": rule_name,
            "workload": "*",
            "regime": regime,
            "min_p95_ms": round(max(45.0, p95_lat_ms * 0.85), 1),
            "shift_ai_offset_hz": -12.0 if skew_ms > 6.5 else -6.0,
            "force_waveform": "harmonic_step" if skew_ms > 6.5 else "beat_pulse",
            "source": "auto_anomaly_synthesis",
            "reason": alert.reason,
            "uses": 0,
            "wins": 0,
            "win_rate": 0.5,
            "avg_utility_delta": 0.0,
        }
        if llm_bridge and llm_bridge.api_endpoint.strip():
            recent_10 = list(self.telemetry_ring)[-10:]
            cot_txt = " -> ".join(f"{s.stage}:{s.detail}" for s in self.reasoning_chain)
            prompt = (
                f"Anomaly={alert.reason}, regime={regime}, skew={skew_ms:.2f}ms, p95={p95_lat_ms:.1f}ms.\n"
                f"Last10={recent_10[-3:]}\nCoT={cot_txt}\n"
                f"Return JSON {{\"custom_rule\": {{\"name\": \"{rule_name}\", \"regime\": \"{regime}\", \"min_p95_ms\": 60.0, \"shift_ai_offset_hz\": -10.0, \"force_waveform\": \"harmonic_step\"}}}}."
            )
            parsed = extract_and_validate_patch(llm_bridge.query_openai_compatible_api(prompt))
            if parsed and isinstance(parsed.get("custom_rule"), dict):
                merged = dict(new_rule)
                merged.update(parsed["custom_rule"])
                merged["name"] = str(merged.get("name", rule_name))
                new_rule = merged

        self.custom_rules = [r for r in self.custom_rules if r.get("name") != new_rule["name"]]
        self.custom_rules.append(new_rule)
        if len(self.custom_rules) > 14:
            self.custom_rules.pop(0)
        self.decision_history.appendleft(f"Synthesized rule '{new_rule['name']}' ({new_rule.get('force_waveform')}, offset={new_rule.get('shift_ai_offset_hz')})")
        return new_rule

    def score_and_prune_rules(self, current_score: float, score_delta: float, p95_lat_ms: float, resonance_lock: float) -> None:
        now = time.monotonic()
        for rule in list(self.custom_rules):
            if not isinstance(rule, dict):
                continue
            rname = str(rule.get("name", "unnamed"))
            ev = self._rule_eval_tracker.get(rname)
            if ev is None:
                continue
            if now - ev["ts"] < 1.2:
                continue
            del self._rule_eval_tracker[rname]
            uses = int(rule.get("uses", 0)) + 1
            wins = int(rule.get("wins", 0))
            prev_avg = float(rule.get("avg_utility_delta", 0.0))
            u_delta = current_score - float(ev["pre_score"])
            improved = (u_delta > 0.02) or (score_delta > 0.05 and resonance_lock >= 0.45)
            if improved:
                wins += 1
            new_avg = round(((prev_avg * (uses - 1)) + u_delta) / max(1, uses), 4)
            win_rate = round(wins / max(1, uses), 3)
            rule["uses"] = uses
            rule["wins"] = wins
            rule["win_rate"] = win_rate
            rule["avg_utility_delta"] = new_avg

            if rule.get("source") != "builtin" and uses >= 3 and (win_rate < 0.30 or new_avg < -0.15):
                self.custom_rules.remove(rule)
                fail_note = f"Rule '{rname}' pruned: win_rate={win_rate:.0%}, avg_u_delta={new_avg:+.2f}, p95={p95_lat_ms:.0f}ms"
                self.failed_rules_memory.append(fail_note)
                self.failed_rules_memory = self.failed_rules_memory[-12:]
                self.decision_history.appendleft(fail_note)

    def capture_baseline(self, metrics: dict[str, Any]) -> None:
        self.baseline_settings = {k: v.value for k, v in self.tunable_settings.items()}
        self.baseline_metrics = {
            "cpu_pct": float(metrics.get("cpu_pct", 0.0)),
            "gpu_util_pct": float(metrics.get("gpu_util_pct", 0.0)),
            "frame_time_ms": float(metrics.get("frame_time_ms", 16.67)),
            "cpu_gpu_skew_ms": float(metrics.get("cpu_gpu_skew_ms", 1.0)),
            "drop_rate": float(metrics.get("drop_rate", 0.0)),
            "throughput": float(metrics.get("throughput", 0.0)),
        }
        self.has_baseline = True
        self.active_experiment = None
        self.cooldown_ticks = 3
        self.decision_history.appendleft(
            f"Baseline captured: frame={self.baseline_metrics['frame_time_ms']:.1f}ms, skew={self.baseline_metrics['cpu_gpu_skew_ms']:.2f}ms"
        )

    def start_next_tweak(self, metrics: dict[str, Any]) -> None:
        if not self.has_baseline:
            self.capture_baseline(metrics)
            return
        keys = list(self.tunable_settings.keys())
        name = keys[self._tweak_cursor % len(keys)]
        self._tweak_cursor += 1
        setting = self.tunable_settings[name]
        direction = 1.0 if (self._tweak_cursor % 2 == 1) else -1.0
        new_val = max(setting.min_val, min(setting.max_val, round(setting.value + direction * setting.step, 3)))
        if abs(new_val - setting.value) < 1e-9:
            new_val = max(setting.min_val, min(setting.max_val, round(setting.value - direction * setting.step, 3)))

        old_val = setting.value
        setting.value = new_val
        self.active_experiment = {
            "setting_name": name,
            "old_value": old_val,
            "new_value": new_val,
            "pre_metrics": dict(metrics),
            "samples": [],
            "ticks_left": 7,
        }

    def _step_tweak_experiment(self, metrics: dict[str, Any]) -> None:
        if not self.has_baseline:
            return
        if self.cooldown_ticks > 0:
            self.cooldown_ticks -= 1
            return
        if self.active_experiment is None:
            self.start_next_tweak(metrics)
            return

        exp = self.active_experiment
        exp["samples"].append(dict(metrics))
        exp["ticks_left"] -= 1

        cur_ft = float(metrics.get("frame_time_ms", 16.67))
        base_ft = max(8.0, self.baseline_metrics.get("frame_time_ms", 16.67))
        if cur_ft > base_ft * 1.65 and len(exp["samples"]) >= 2:
            exp["ticks_left"] = 0

        if exp["ticks_left"] > 0:
            return

        samples = exp["samples"]
        avg_post = {
            k: statistics.mean(float(s.get(k, 0.0)) for s in samples)
            for k in ("frame_time_ms", "cpu_gpu_skew_ms", "drop_rate", "throughput")
        }
        pre = exp["pre_metrics"]
        ft_delta = avg_post["frame_time_ms"] - float(pre.get("frame_time_ms", 16.67))
        skew_delta = avg_post["cpu_gpu_skew_ms"] - float(pre.get("cpu_gpu_skew_ms", 1.0))
        drop_delta = avg_post["drop_rate"] - float(pre.get("drop_rate", 0.0))
        thr_delta = avg_post["throughput"] - float(pre.get("throughput", 0.0))

        score_delta = (thr_delta / 250.0) - (ft_delta / 10.0) - (skew_delta / 3.0) - (drop_delta * 15.0)
        if score_delta > 0.12 and ft_delta <= 1.2 and drop_delta <= 0.02:
            verdict = "GOOD"
            reason = f"Frame {ft_delta:+.1f}ms, skew {skew_delta:+.2f}ms, drops {drop_delta:+.1%}."
        elif score_delta < -0.12 or ft_delta > 2.5 or drop_delta > 0.03:
            verdict = "BAD"
            reason = f"Degraded: frame {ft_delta:+.1f}ms, skew {skew_delta:+.2f}ms, drops {drop_delta:+.1%}."
        else:
            verdict = "NEUTRAL"
            reason = f"Marginal change: frame {ft_delta:+.1f}ms, skew {skew_delta:+.2f}ms."

        setting = self.tunable_settings[exp["setting_name"]]
        conf = min(0.99, max(0.35, 0.5 + abs(score_delta)))

        if verdict == "BAD" and not self.fluid_auto_apply:
            setting.value = exp["old_value"]
            self.decision_history.appendleft(f"BAD -> Reverted {exp['setting_name']} to {exp['old_value']}")
        elif self.fluid_auto_apply and verdict in ("GOOD", "NEUTRAL"):
            self.decision_history.appendleft(f"{verdict} -> Fluidly kept {exp['setting_name']}={exp['new_value']}")
        elif self.ask_user_enabled:
            self._prop_seq += 1
            self.pending_proposals.append(
                PendingProposal(
                    proposal_id=self._prop_seq,
                    setting_name=exp["setting_name"],
                    old_value=exp["old_value"],
                    proposed_value=exp["new_value"],
                    verdict=verdict,
                    confidence=conf,
                    reason=reason,
                    patch_payload={exp["setting_name"]: exp["new_value"]},
                )
            )
            self.decision_history.appendleft(
                f"ASK USER #{self._prop_seq}: {exp['setting_name']}={exp['new_value']} [{verdict}]"
            )
        else:
            self.decision_history.appendleft(f"{verdict} -> Kept {exp['setting_name']}={exp['new_value']}")

        self.active_experiment = None
        self.cooldown_ticks = 3

    def resolve_proposal(self, proposal_id: int, accept: bool, apply_patch_fn: Callable[[dict[str, Any]], None] | None = None) -> str:
        target: PendingProposal | None = None
        kept: deque[PendingProposal] = deque(maxlen=20)
        while self.pending_proposals:
            p = self.pending_proposals.popleft()
            if p.proposal_id == proposal_id and target is None:
                target = p
            else:
                kept.append(p)
        self.pending_proposals = kept
        if target is None:
            return f"Proposal #{proposal_id} not found."

        if accept:
            if target.patch_payload and apply_patch_fn is not None:
                apply_patch_fn(target.patch_payload)
            elif target.setting_name in self.tunable_settings:
                self.tunable_settings[target.setting_name].value = target.proposed_value
            msg = f"Accepted #{proposal_id}: {target.setting_name} -> {target.proposed_value}"
        else:
            if target.setting_name in self.tunable_settings:
                self.tunable_settings[target.setting_name].value = target.old_value
            msg = f"Rejected #{proposal_id}: reverted {target.setting_name}"
        self.decision_history.appendleft(msg)
        return msg

    def _utility_score(
        self,
        ingress_rate: float,
        egress_rate: float,
        fill_ratio: float,
        drop_rate: float,
        avg_lat_ms: float,
        errors: int,
        thermal_stress: float = 0.25,
    ) -> float:
        wl, wt, wr, wth = self.objective_weights.normalized()
        norm_thr = min(1.0, egress_rate / max(1.0, ingress_rate + 50.0))
        lat_pen = min(1.0, avg_lat_ms / 250.0)
        drop_pen = min(1.0, drop_rate * 10.0)
        fill_pen = max(0.0, fill_ratio - 0.75) * 2.0
        err_pen = min(1.0, errors * 0.05)
        thm_pen = max(0.0, min(1.0, thermal_stress))

        return (
            (1.6 * wt) * norm_thr
            - (1.4 * wl) * lat_pen
            - (2.2 * wr) * (drop_pen + 0.4 * fill_pen + 0.4 * err_pen)
            - (1.5 * wth) * thm_pen
        )

    def _attribute_root_cause(
        self,
        ingress_rate: float,
        egress_rate: float,
        errors: int,
        max_freq_gap_hz: float,
        cpu_pct: float,
        avg_lat_ms: float,
        max_beat_hz: float = 0.0,
    ) -> str:
        if errors > 0:
            return "worker_fault_storm"
        if ingress_rate > egress_rate * 1.35 + 20.0:
            return "ingress_flood"
        if max_freq_gap_hz > 65.0 or max_beat_hz > 85.0:
            return "frequency_beat_congestion"
        if cpu_pct > 88.0 or avg_lat_ms > 150.0:
            return "os_cpu_starvation"
        return "nominal"

    def _is_oscillating(self) -> bool:
        recent = [a for a in list(self._action_history)[-8:] if a != 0]
        if len(recent) < 4:
            return False
        flips = sum(1 for i in range(1, len(recent)) if recent[i] != recent[i - 1])
        return flips >= 3

    def apply_custom_rules(
        self,
        workload: str,
        regime: str,
        p95_lat_ms: float,
        fill_ratio: float,
        freq_bank: DualFrequencyGeneratorBank,
        current_score: float = 0.0,
    ) -> list[str]:
        triggered: list[str] = []
        for rule in self.custom_rules:
            if not isinstance(rule, dict):
                continue
            r_wl = rule.get("workload")
            if r_wl and r_wl != "*" and r_wl != workload:
                continue
            r_reg = rule.get("regime")
            if r_reg and r_reg != "*" and r_reg != regime:
                continue
            if "min_p95_ms" in rule and p95_lat_ms < float(rule["min_p95_ms"]):
                continue
            if "min_fill" in rule and fill_ratio < float(rule["min_fill"]):
                continue

            rname = str(rule.get("name", "rule"))
            if rname not in self._rule_eval_tracker:
                self._rule_eval_tracker[rname] = {"ts": time.monotonic(), "pre_score": current_score}

            if "force_waveform" in rule and rule["force_waveform"] in ("sine_fm", "harmonic_step", "beat_pulse"):
                freq_bank.ai_waveform = str(rule["force_waveform"])
                triggered.append(f"{rname}->wave={freq_bank.ai_waveform}")
            if "shift_ai_offset_hz" in rule:
                freq_bank.nudge_ai_frequencies(delta_hz=float(rule["shift_ai_offset_hz"]) * 0.25)
                triggered.append(f"{rname}->off={float(rule['shift_ai_offset_hz']):+.0f}Hz")
            if "boost_buffer" in rule:
                cap_st = self.tunable_settings["pipe_buffer_cap"]
                cap_st.value = min(cap_st.max_val, cap_st.value + float(rule["boost_buffer"]))
                triggered.append(f"{rname}->cap={cap_st.value:.0f}")
        return triggered

    def evaluate_step(
        self,
        ingress_rate: float,
        egress_rate: float,
        fill_ratio: float,
        pipe_velocity: float,
        predicted_fill_ratio: float,
        drop_rate: float,
        avg_lat_ms: float,
        p95_lat_ms: float,
        errors: int,
        rate_multipliers: list[float],
        current_mode: str,
        ai_control_mode: str,
        allow_mode_auto_switch: bool,
        sys_metrics: dict[str, Any],
        freq_bank: DualFrequencyGeneratorBank,
        ahead_frames: list[ForesightFrame],
        lookahead_engine: LookaheadForesightEngine | None = None,
        os_lease_callback: Callable[[str, float], str] | None = None,
        cpfr_crystal: CausalPhaseFoldingCrystal | None = None,
    ) -> tuple[list[float], str, float]:
        self._step_counter += 1
        self.telemetry_ring.append(
            {
                "fill": round(fill_ratio, 3),
                "p95_ms": round(p95_lat_ms, 1),
                "frame_ms": float(sys_metrics.get("frame_time_ms", 16.67)),
                "skew_ms": float(sys_metrics.get("cpu_gpu_skew_ms", 1.0)),
            }
        )
        self._step_tweak_experiment(sys_metrics)

        regime = lookahead_engine.predictor.regime if lookahead_engine else "STEADY"
        r_idx = REGIMES.index(regime) if regime in REGIMES else 1
        res_lock = lookahead_engine.resonance_lock if lookahead_engine else 0.5
        winner_key = lookahead_engine.winning_shadow if lookahead_engine else "gamma"
        winner_obj = lookahead_engine.shadow_results.get(winner_key) if lookahead_engine else None
        pred_err = lookahead_engine.predictor.last_prediction_error if lookahead_engine else 0.0
        w_map = lookahead_engine.predictor.weights if lookahead_engine else {"trend": 0.25, "harmonic": 0.25, "burst": 0.25, "markov_regime": 0.25}
        next_reg = lookahead_engine.predictor.predicted_next_regime if lookahead_engine else regime
        cliff_eta = lookahead_engine.predictor.cliff_eta_ticks if lookahead_engine else None
        exp_hit = lookahead_engine.predictor.expected_cliff_hitting_ticks if lookahead_engine else None
        dwell_t = lookahead_engine.predictor.regime_dwell_ticks.get(regime, 0) if lookahead_engine else 0
        cp_msg = lookahead_engine.predictor.last_changepoint_msg if lookahead_engine else "none"
        p90_breach = bool(lookahead_engine.p90_breach_warning) if lookahead_engine else False

        max_gap = max((abs(st.ai_freq_hz - st.sys_freq_hz) for st in freq_bank.streams.values()), default=0.0)
        max_beat = cpfr_crystal.max_beat_hz if cpfr_crystal else max_gap
        beat_eta = cpfr_crystal.collision_in_steps if cpfr_crystal else None
        thermal_stress = min(1.0, (float(sys_metrics.get("gpu_util_pct", 30.0)) / 100.0) * 0.6 + (float(sys_metrics.get("cpu_pct", 20.0)) / 100.0) * 0.4)

        score = self._utility_score(ingress_rate, egress_rate, fill_ratio, drop_rate, avg_lat_ms, errors, thermal_stress=thermal_stress)
        delta = 0.0 if self._prev_score is None else (score - self._prev_score)
        self._prev_score = score

        s1 = ReasoningStep(
            "1. Perception",
            f"regime={regime}(dwell={dwell_t}t,cp={cp_msg}) cpu={sys_metrics.get('cpu_pct',0):.0f}% mem={sys_metrics.get('mem_pct',0):.0f}% "
            f"net={sys_metrics.get('net_rx_kbps',0):.0f}KB/s rtt={sys_metrics.get('web_rtt_ms',0):.0f}ms "
            f"beat_max={max_beat:.1f}Hz(eta={beat_eta if beat_eta else 'none'}) p95={p95_lat_ms:.1f}ms",
        )

        f1 = ahead_frames[0] if ahead_frames else None
        f1_hint = f1.injected_hint if f1 else "nominal"
        p90_str = f"p90(ft={f1.ft_p90_ms:.1f}ms,fl={f1.fill_p90:.0%},conf={f1.confidence:.0%})" if f1 else ""
        cliff_str = f"cliff_eta={cliff_eta}t/E={exp_hit}" if cliff_eta is not None else "no_cliff"
        s2 = ReasoningStep(
            "2. Markov & P90",
            f"next={next_reg}({cliff_str}) {p90_str} vel={pipe_velocity:+.2f}/s "
            f"4h(T={w_map.get('trend',0):.2f},H={w_map.get('harmonic',0):.2f},B={w_map.get('burst',0):.2f},M={w_map.get('markov_regime',0):.2f}) | {f1_hint}",
        )

        root_cause = self._attribute_root_cause(
            ingress_rate=ingress_rate,
            egress_rate=egress_rate,
            errors=errors,
            max_freq_gap_hz=max_gap,
            cpu_pct=float(sys_metrics.get("cpu_pct", 0.0)),
            avg_lat_ms=avg_lat_ms,
            max_beat_hz=max_beat,
        )
        self.last_root_cause = root_cause
        s3 = ReasoningStep(
            "3. Causal Attr",
            f"cause={root_cause} in={ingress_rate:.1f}/s out={egress_rate:.1f}/s drops={drop_rate:.1%} errs={errors} beat={max_beat:.1f}Hz",
        )

        shadow_scores_str = (
            " ".join(
                f"{sk[0]}={sv.calibrated_utility:+.2f}(mae={sv.calibration_mae:.2f})"
                for sk, sv in lookahead_engine.shadow_results.items()
            )
            if lookahead_engine and lookahead_engine.shadow_results
            else "n/a"
        )
        s4 = ReasoningStep("4. Calib CHCR", f"winner={winner_key.upper()} [{shadow_scores_str}]")

        proj_ft_90 = max((f.ft_p90_ms for f in ahead_frames), default=float(sys_metrics.get("frame_time_ms", 16.67)))
        proj_fill_90 = max((f.fill_p90 for f in ahead_frames), default=fill_ratio)
        safety_margin = round(max(0.0, min(1.0, 1.0 - max(0.0, (proj_ft_90 - 26.0) / 38.0) - max(0.0, (proj_fill_90 - 0.80) * 1.4))), 2)
        premortem_note = "HIGH_MARGIN" if safety_margin >= 0.65 else ("P90_BREACH->DAMPEN" if (p90_breach or safety_margin < 0.35) else "MODERATE_MARGIN")
        s5 = ReasoningStep(
            "5. Pre-Mortem",
            f"p90_peak(ft={proj_ft_90:.1f}ms,fill={proj_fill_90:.0%}) safety_margin={safety_margin:.2f} [{premortem_note}]",
        )

        oscillating = self._is_oscillating()
        damping_factor = 0.5 if oscillating else 1.0
        if premortem_note == "P90_BREACH->DAMPEN":
            damping_factor *= 0.70
        s6 = ReasoningStep(
            "6. Hysteresis Gate",
            f"{'OSCILLATION_DAMP(0.5x)' if oscillating else 'HYSTERESIS_OK'} eff_damp={damping_factor:.2f} (lock={res_lock:.2f})",
        )

        self.score_and_prune_rules(score, delta, p95_lat_ms, res_lock)
        if ai_control_mode == "manual_lock":
            self._action_history.append(0)
            ver_tag = self.step_active_recipe_and_verify(score, res_lock, freq_bank)
            self.decay_and_apply_td_lambda(delta, regime)
            s7 = ReasoningStep("7. Repair Exec", f"manual_lock hold | {self.last_healing_action}")
            s8 = ReasoningStep("8. Post-Verify", f"status={ver_tag} pred_err={pred_err:.3f}")
            s9 = ReasoningStep("9. Backprop", f"utility={score:+.2f} (weights locked)")
            self.reasoning_chain = [s1, s2, s3, s4, s5, s6, s7, s8, s9]
            return list(rate_multipliers), current_mode, 0.0

        lr = max(0.0, min(0.5, self.learning_rate)) * damping_factor
        if current_mode in self.mode_weights:
            self.mode_weights[current_mode] = max(
                0.2, min(3.0, self.mode_weights[current_mode] + max(-0.25, min(0.25, lr * (score + 0.5 * delta))))
            )

        new_mults = list(rate_multipliers)
        next_mode = current_mode
        ai_learn_signal = max(-1.5, min(1.5, score + 0.5 * delta))
        rule_hits = self.apply_custom_rules(str(sys_metrics.get("workload", "")), regime, p95_lat_ms, fill_ratio, freq_bank, score)

        if cpfr_crystal and beat_eta is not None and cpfr_crystal.collision_risk >= 0.45:
            shifted_rad = cpfr_crystal.pre_shift_anti_beat_phase(freq_bank.streams)
            if shifted_rad > 0.0 and self.active_recipe is None:
                self.trigger_beat_lock_recipe(freq_bank, pre_utility=score)

        cap_setting = self.tunable_settings["pipe_buffer_cap"]
        frame_ms = float(sys_metrics.get("frame_time_ms", 16.67))

        if frame_ms > 38.0 or (errors > 2 and predicted_fill_ratio > 0.90):
            self._action_history.append(-1)
            self.self_heal_count += 1
            self.last_tier_escalated = "Tier-3 OS Lease"
            if self.active_recipe is None:
                self.trigger_beat_lock_recipe(freq_bank, pre_utility=score)
            freq_bank.nudge_ai_frequencies(delta_hz=-10.0 * damping_factor, harmonic_delta=-0.05)
            cap_setting.value = min(cap_setting.max_val, cap_setting.value + 100.0)
            for i in range(self.num_channels):
                b_idx = self._band_for_channel(i)
                self.band_regime_matrix[b_idx][r_idx] = max(0.4, min(2.2, self.band_regime_matrix[b_idx][r_idx] - 0.03 * lr))
                new_mults[i] = max(0.20, new_mults[i] * (1.0 - 0.12 * damping_factor))
            lease_msg = f" | {os_lease_callback('above_normal', 15.0)}" if os_lease_callback else ""
            self.last_healing_action = f"Tier-3 Heal #{self.self_heal_count} [{root_cause}]: dampened + cap={cap_setting.value:.0f}{lease_msg}"
            if allow_mode_auto_switch:
                next_mode = "latency_aware"
        elif errors > 0 or predicted_fill_ratio > 0.85 or proj_fill_90 > 0.90 or drop_rate > 0.06 or avg_lat_ms > 130.0:
            self._action_history.append(-1)
            self.self_heal_count += 1
            self.last_tier_escalated = "Tier-2 Structural"
            if root_cause == "frequency_beat_congestion" and self.active_recipe is None:
                self.trigger_beat_lock_recipe(freq_bank, pre_utility=score)
            freq_bank.apply_shadow_directive(winner_obj)
            freq_bank.nudge_ai_frequencies(delta_hz=-6.0 * damping_factor, harmonic_delta=-0.02)
            if predicted_fill_ratio > 0.85 or proj_fill_90 > 0.90:
                cap_setting.value = min(cap_setting.max_val, cap_setting.value + 50.0)
            for i in range(self.num_channels):
                b_idx = self._band_for_channel(i)
                drop_step = 0.04 if i >= self.num_channels // 2 else 0.015
                self.band_regime_matrix[b_idx][r_idx] = max(0.4, min(2.2, self.band_regime_matrix[b_idx][r_idx] - drop_step * lr))
                new_mults[i] = max(0.20, new_mults[i] * (1.0 - (0.10 if i >= self.num_channels // 2 else 0.04) * damping_factor))
            self.last_healing_action = f"Tier-2 Heal #{self.self_heal_count} [{root_cause}]: {winner_key} shadow + cap={cap_setting.value:.0f}"
            if allow_mode_auto_switch:
                next_mode = "latency_aware"
        elif fill_ratio < 0.35 and predicted_fill_ratio < 0.50 and not p90_breach and ingress_rate > 0.5 and res_lock >= 0.45:
            self._action_history.append(+1)
            self.last_tier_escalated = "Tier-1 Soft Boost"
            freq_bank.apply_shadow_directive(winner_obj)
            freq_bank.nudge_ai_frequencies(delta_hz=+3.0 * damping_factor, harmonic_delta=+0.02)
            eff_w = self.effective_channel_weights(regime)
            for i in range(self.num_channels):
                b_idx = self._band_for_channel(i)
                reward_step = (0.04 if delta > 0 else 0.01) * lr
                self.band_regime_matrix[b_idx][r_idx] = max(0.4, min(2.2, self.band_regime_matrix[b_idx][r_idx] + reward_step))
                self.channel_weights[i] = min(2.5, self.channel_weights[i] * (1.0 + 0.25 * lr * delta if delta > 0 else 1.0))
                new_mults[i] = min(2.5, new_mults[i] * (1.0 + 0.05 * min(2.0, eff_w[i]) * damping_factor))
            self.last_healing_action = f"Tier-1 Nominal [{regime}]: boosted AI freq & {winner_key} weights"
        else:
            self._action_history.append(0)
            self.last_tier_escalated = "Tier-0 Equilibrium"
            for i in range(self.num_channels):
                b_idx = self._band_for_channel(i)
                self.band_regime_matrix[b_idx][r_idx] = max(0.4, min(2.2, self.band_regime_matrix[b_idx][r_idx] + 0.02 * lr * delta))
                self.channel_weights[i] = max(0.3, min(2.5, self.channel_weights[i] + 0.1 * lr * delta))
            self.last_healing_action = f"Tier-0 Equilibrium [{regime}]: holding lock={res_lock:.2f}"

        if rule_hits:
            self.last_healing_action += f" | Rule:{','.join(rule_hits[:3])}"

        if cpfr_crystal:
            lucid_adj = cpfr_crystal.consume_lucid_adjustment()
            if lucid_adj is not None:
                l_delta, _l_note = lucid_adj
                self.manual_weight_bias = max(-1.0, min(1.5, round(self.manual_weight_bias + l_delta * 0.2, 4)))

        td_err = delta + 0.25 * (res_lock - 0.5) - pred_err
        self.decay_and_apply_td_lambda(td_err, regime)

        ver_status = self.step_active_recipe_and_verify(score, res_lock, freq_bank)
        rec_tag = f"recipe={self.active_recipe.name}({self.active_recipe.ticks_remaining}t)" if self.active_recipe else "recipe=idle"
        exp_note = f" | Tweaking {self.active_experiment['setting_name']} ({self.active_experiment['ticks_left']} left)" if self.active_experiment else ""

        s7 = ReasoningStep("7. Repair Exec", f"{self.last_tier_escalated} | {rec_tag} | {self.last_healing_action}{exp_note}")
        s8 = ReasoningStep("8. Post-Verify", f"verify={ver_status} du={delta:+.3f} td_err={td_err:+.3f} pred_err={pred_err:.3f}")
        s9 = ReasoningStep(
            "9. Backprop",
            f"utility={score:+.2f} matrix[{regime}]_avg={statistics.mean(self.band_regime_matrix[b][r_idx] for b in range(NUM_BANDS)):.2f} "
            f"trace_max={max(self.eligibility_traces):.2f}",
        )

        self.reasoning_chain = [s1, s2, s3, s4, s5, s6, s7, s8, s9]
        return new_mults, next_mode, ai_learn_signal


# =====================================================================
# 9. Unified Engine + Macro Sequencer + CPFR + Council + Swarm + Keep-Alive
# =====================================================================

class UnifiedTestBenchEngine:
    FORESIGHT_INJECT_MODES = ("off", "prefetch_hints_only", "foresight_packets")
    MACRO_PLAYLIST: list[tuple[str, int, bool]] = [
        ("idle_desktop", 12, False),
        ("web_browsing", 14, False),
        ("gaming_cpu_gpu", 16, True),
    ]

    def __init__(
        self,
        ingress: QueueIngress,
        worker: DefaultBackendWorker,
        egress: JsonlEgress,
        run_logger: RunComparisonLogger,
        rollback_guard: RollbackGuard,
        settings_store: PersistentSettingsStore,
        game_feed: GameStreamerFeedAdapter | None = None,
        sampler_bots: WebSamplerBotPool | None = None,
        llm_bridge: WebLLMHelperBridge | None = None,
        egress_dir: str = ".",
    ):
        self.ingress = ingress
        self.game_feed = game_feed or GameStreamerFeedAdapter()
        self.worker = worker
        self.egress = egress
        self.run_logger = run_logger
        self.guard = rollback_guard
        self.settings_store = settings_store
        self.sampler_bots = sampler_bots or WebSamplerBotPool(num_bots=4)
        self.llm_bridge = llm_bridge or WebLLMHelperBridge()
        self.copilot_bridge = WindowsCopilotBridge()
        self.scanner = LocalLLMScanner()
        self.broadcaster = SwarmBroadcaster(self.scanner)
        self.cpfr = CausalPhaseFoldingCrystal()
        self.web_probe = RealSystemAndWebTelemetryProbe(poll_interval_s=8.0)
        self.egress_dir = Path(egress_dir)
        self.egress_dir.mkdir(parents=True, exist_ok=True)
        self.patch_history: deque[dict[str, Any]] = deque(maxlen=100)

        self.prio_ctrl: SafeProcessPriorityController | None = None
        if psutil is not None:
            try:
                self.prio_ctrl = SafeProcessPriorityController(self.guard)
            except Exception:
                self.prio_ctrl = None
        self.power_ctrl = SafePowerProfileController(self.guard)

        self.num_channels = 100
        self.base_freqs = [100.0 * (i + 1) for i in range(self.num_channels)]
        self.rate_multipliers = [1.0 for _ in range(self.num_channels)]
        self.manual_rate_scale = 1.0

        self.stage1_capacity = 300
        self.stage1_queue: list[dict[str, Any]] = []
        self.pipe_queue: list[dict[str, Any]] = []

        self.workload_profile = "gaming_cpu_gpu"
        self.scheduler_mode = "ai_predictive_weights"
        self.ai_control_mode = "ai_auto"
        self.foresight_inject_mode = "foresight_packets"
        self.auto_switch_mode = False
        self.keep_alive_enabled = True
        self.council_auto_enabled = True
        self.real_os_leases_enabled = False
        self._last_auto_lease_mono = 0.0
        self._last_council_mono = 0.0
        self._council_inflight = False

        self.macro_running = False
        self.macro_status = "Macro sequencer idle."
        self.last_macro_comparison: str = "No macro benchmark run yet."

        self.sim_time = 0.0
        self.dt = 0.02
        self.sim_clock_jitter_ms = 0.0
        self.injected_cpu_gpu_skew_ms = 0.0
        self.injected_gpu_stress_pct = 0.0

        self.run_start_time = time.perf_counter()
        self.run_label = "persistent_run"
        self.pushed = 0
        self.processed = 0
        self.dropped = 0
        self.ai_injected_packets = 0
        self.worker_errors = 0
        self.keep_alive_revivals = 0
        self._latencies_ms: deque[float] = deque(maxlen=1000)

        self.telemetry = SystemTelemetryCollector(web_probe=self.web_probe)
        self.forecaster = PredictiveForecaster(horizon_s=0.25)
        self.lookahead = LookaheadForesightEngine(steps_ahead=4)
        self.anomaly_detector = UnusualActivityDetector(hold_duration_s=1.6)
        self.ai = AdaptiveTweakAndHealingController(num_channels=self.num_channels)
        self.freq_bank = DualFrequencyGeneratorBank(ai_mix=0.45)
        self.latest_sys_metrics: dict[str, Any] = {}

        # Re-entrant lock prevents deadlocks when step() triggers callbacks or snapshots
        self._lock = threading.RLock()
        self._stop_event = threading.Event()
        self._paused = False
        self._heap: list[tuple[float, int]] = []
        self._load_persisted_settings()
        self._reset_heap()

    def _exogenous_cadence_factor(self) -> float:
        cadence = 0.0
        if self.macro_running:
            cadence += 0.35
        if self.game_feed.enabled:
            cadence += 0.55 if self.game_feed.shock_burst_mode else 0.25
        if self.sampler_bots.enabled:
            cadence += 0.20
        if self.latest_sys_metrics.get("web_reachable"):
            rtt = float(self.latest_sys_metrics.get("web_rtt_ms", 0.0))
            cadence += min(0.25, rtt / 600.0)
        return round(min(1.0, cadence), 3)

    def set_objective_weights(self, latency: float, throughput: float, reliability: float, thermal: float) -> None:
        with self._lock:
            ow = ObjectiveWeights(latency=latency, throughput=throughput, reliability=reliability, thermal=thermal)
            self.ai.objective_weights = ow
            self.lookahead.objective_weights = ow

    def _load_persisted_settings(self) -> None:
        saved = self.settings_store.load()
        if not saved:
            return
        self.workload_profile = saved.get("workload_profile", self.workload_profile)
        self.scheduler_mode = saved.get("scheduler_mode", self.scheduler_mode)
        self.ai_control_mode = saved.get("ai_control_mode", self.ai_control_mode)
        self.foresight_inject_mode = saved.get("foresight_inject_mode", self.foresight_inject_mode)
        self.run_label = saved.get("run_label", self.run_label)
        self.keep_alive_enabled = bool(saved.get("keep_alive_enabled", True))
        self.council_auto_enabled = bool(saved.get("council_auto_enabled", True))
        self.game_feed.enabled = bool(saved.get("game_feed_enabled", False))
        self.sampler_bots.enabled = bool(saved.get("sampler_bots_enabled", False))
        self.sampler_bots.custom_query = str(saved.get("sampler_custom_query", ""))
        self.llm_bridge.target_url = saved.get("llm_target_url", self.llm_bridge.target_url)
        self.llm_bridge.api_endpoint = saved.get("llm_api_endpoint", self.llm_bridge.api_endpoint)
        self.llm_bridge.api_key_env = saved.get("llm_api_key_env", self.llm_bridge.api_key_env)
        self.llm_bridge.default_model = saved.get("llm_default_model", self.llm_bridge.default_model)

        self.freq_bank.ai_mix = float(saved.get("ai_mix", self.freq_bank.ai_mix))
        self.freq_bank.ai_waveform = saved.get("ai_waveform", self.freq_bank.ai_waveform)
        self.freq_bank.ai_master_offset_hz = float(saved.get("ai_master_offset_hz", 0.0))

        self.ai.learning_rate = float(saved.get("learning_rate", self.ai.learning_rate))
        self.ai.manual_weight_bias = float(saved.get("manual_weight_bias", 0.0))
        self.manual_rate_scale = float(saved.get("manual_rate_scale", 1.0))
        self.sim_clock_jitter_ms = float(saved.get("sim_clock_jitter_ms", 0.0))
        self.injected_cpu_gpu_skew_ms = float(saved.get("injected_cpu_gpu_skew_ms", 0.0))
        self.injected_gpu_stress_pct = float(saved.get("injected_gpu_stress_pct", 0.0))

        saved_obj = saved.get("objective_weights")
        if isinstance(saved_obj, dict):
            self.set_objective_weights(
                float(saved_obj.get("latency", 0.25)),
                float(saved_obj.get("throughput", 0.30)),
                float(saved_obj.get("reliability", 0.25)),
                float(saved_obj.get("thermal", 0.20)),
            )

        saved_matrix = saved.get("band_regime_matrix")
        if isinstance(saved_matrix, list) and len(saved_matrix) == NUM_BANDS:
            for b in range(NUM_BANDS):
                if isinstance(saved_matrix[b], list) and len(saved_matrix[b]) == len(REGIMES):
                    for r in range(len(REGIMES)):
                        self.ai.band_regime_matrix[b][r] = max(0.4, min(2.2, float(saved_matrix[b][r])))

        saved_rules = saved.get("custom_rules")
        if isinstance(saved_rules, list) and saved_rules:
            self.ai.custom_rules = saved_rules

        saved_failed = saved.get("failed_rules_memory")
        if isinstance(saved_failed, list):
            self.ai.failed_rules_memory = [str(x) for x in saved_failed[-12:]]

        saved_tpls = saved.get("prompt_templates")
        if isinstance(saved_tpls, list) and saved_tpls:
            loaded = [PromptTemplateRecord.from_dict(x) for x in saved_tpls if isinstance(x, dict)]
            if loaded:
                self.llm_bridge.prompt_evolution.templates = loaded

        saved_roles = saved.get("council_roles")
        if isinstance(saved_roles, dict):
            for rk, rval in saved_roles.items():
                if rk in self.llm_bridge.council_roles and isinstance(rval, dict):
                    fb = self.llm_bridge.council_roles[rk]
                    self.llm_bridge.council_roles[rk] = CouncilEndpointConfig.from_dict(rval, fb.role, fb.label)

        for k, val in (saved.get("tunables") or {}).items():
            if k in self.ai.tunable_settings:
                st = self.ai.tunable_settings[k]
                st.value = max(st.min_val, min(st.max_val, float(val)))

    def save_persistent_settings(self) -> bool:
        with self._lock:
            ow = self.ai.objective_weights
            payload = {
                "workload_profile": self.workload_profile,
                "scheduler_mode": self.scheduler_mode,
                "ai_control_mode": self.ai_control_mode,
                "foresight_inject_mode": self.foresight_inject_mode,
                "run_label": self.run_label,
                "keep_alive_enabled": self.keep_alive_enabled,
                "council_auto_enabled": self.council_auto_enabled,
                "game_feed_enabled": self.game_feed.enabled,
                "sampler_bots_enabled": self.sampler_bots.enabled,
                "sampler_custom_query": self.sampler_bots.custom_query,
                "llm_target_url": self.llm_bridge.target_url,
                "llm_api_endpoint": self.llm_bridge.api_endpoint,
                "llm_api_key_env": self.llm_bridge.api_key_env,
                "llm_default_model": self.llm_bridge.default_model,
                "ai_mix": self.freq_bank.ai_mix,
                "ai_waveform": self.freq_bank.ai_waveform,
                "ai_master_offset_hz": self.freq_bank.ai_master_offset_hz,
                "learning_rate": self.ai.learning_rate,
                "manual_weight_bias": self.ai.manual_weight_bias,
                "manual_rate_scale": self.manual_rate_scale,
                "sim_clock_jitter_ms": self.sim_clock_jitter_ms,
                "injected_cpu_gpu_skew_ms": self.injected_cpu_gpu_skew_ms,
                "injected_gpu_stress_pct": self.injected_gpu_stress_pct,
                "objective_weights": {
                    "latency": ow.latency,
                    "throughput": ow.throughput,
                    "reliability": ow.reliability,
                    "thermal": ow.thermal,
                },
                "band_regime_matrix": self.ai.band_regime_matrix,
                "custom_rules": self.ai.custom_rules,
                "failed_rules_memory": self.ai.failed_rules_memory,
                "prompt_templates": [t.to_dict() for t in self.llm_bridge.prompt_evolution.templates],
                "council_roles": {k: v.to_dict() for k, v in self.llm_bridge.council_roles.items()},
                "tunables": {k: v.value for k, v in self.ai.tunable_settings.items()},
            }
        return self.settings_store.save(payload)

    def scan_local_collaborators(self) -> list[CollaboratorNode]:
        return self.scanner.scan_all(own_mesh_port=self.sampler_bots.mesh_server.port)

    def broadcast_to_swarm(
        self,
        prompt: str,
        crowd_multiplier: int = 2,
        include_telemetry: bool = True,
        on_reply: Callable[[SwarmReply], None] | None = None,
        on_complete: Callable[[str, dict[str, Any] | None], None] | None = None,
    ) -> int:
        snap = self.snapshot()
        ctx = json.dumps({
            "workload": snap["workload"],
            "regime": snap["regime"],
            "cliff_eta": snap["cliff_eta"],
            "expected_cliff_ticks": snap["expected_cliff_ticks"],
            "resonance_lock": snap["resonance_lock"],
            "pred_err": self.lookahead.predictor.last_prediction_error,
            "pipe": f"{snap['pipe_used']}/{snap['pipe_cap']}",
            "p95_lat_ms": round(snap["p95_lat"], 1),
        }) if include_telemetry else ""

        def _shadow_gate(cand: dict[str, Any]) -> tuple[bool, float]:
            ok, gain, _info = self.evaluate_shadow_delta_candidate(cand)
            return ok, gain

        return self.broadcaster.broadcast_async(
            user_prompt=prompt,
            telemetry_ctx=ctx,
            latest_snap=snap,
            crowd_multiplier=crowd_multiplier,
            on_reply=on_reply,
            on_complete=on_complete,
            shadow_verifier=_shadow_gate,
        )

    def evaluate_shadow_delta_candidate(self, candidate: dict[str, Any]) -> tuple[bool, float, dict[str, Any]]:
        with self._lock:
            ft = float(self.latest_sys_metrics.get("frame_time_ms", 16.67))
            fl = len(self.pipe_queue) / max(1, self._pipe_cap())
            sched_st = self.freq_bank.streams["sched_quantum_ms"]
            delta_res = self.lookahead.evaluate_shadow_delta_patch(candidate, ft, fl, sched_st.sys_freq_hz, sched_st.ai_freq_hz)
            self.lookahead.candidate_llm_patch = candidate
            shadows = self.lookahead.shadow_results
            math_best = max((shadows[k].calibrated_utility for k in ("alpha", "beta", "gamma") if k in shadows), default=0.0)
            gain = round(delta_res.calibrated_utility - math_best, 4)
            accepted = delta_res.calibrated_utility >= math_best - 0.05
            if accepted:
                applied = self.apply_patch_dict(candidate, source="ShadowDelta")
                return True, gain, {"status": "applied", "detail": applied, "utility": delta_res.calibrated_utility}
            return False, gain, {"status": "rejected", "utility": delta_res.calibrated_utility, "math_best": math_best}

    def apply_patch_dict(self, patch: dict[str, Any], source: str = "Council") -> str:
        with self._lock:
            applied_parts: list[str] = []
            if "param" in patch and "delta" in patch:
                param = str(patch["param"])
                delta = float(patch["delta"])
                if param == "lr":
                    old_v = self.ai.learning_rate
                    self.ai.learning_rate = round(max(0.0, min(0.5, old_v + delta)), 4)
                    applied_parts.append(f"lr:{old_v:.3f}->{self.ai.learning_rate:.3f}")
                elif param == "damping_factor":
                    old_v = self.freq_bank.ai_mix
                    self.freq_bank.ai_mix = round(max(0.0, min(1.0, old_v - delta)), 3)
                    applied_parts.append(f"ai_mix:{old_v:.2f}->{self.freq_bank.ai_mix:.2f}")
                elif param == "chaos_injection_prob":
                    old_v = self.worker.fault_rate
                    self.worker.fault_rate = round(max(0.0, min(0.25, old_v + max(0.0, delta * 0.25))), 4)
                    applied_parts.append(f"fault_rate:{old_v:.3f}->{self.worker.fault_rate:.3f}")
                elif param in self.ai.tunable_settings:
                    st = self.ai.tunable_settings[param]
                    old_v = st.value
                    st.value = max(st.min_val, min(st.max_val, round(old_v + delta * st.step * 5.0, 3)))
                    applied_parts.append(f"{param}:{old_v:.2f}->{st.value:.2f}")
            if "ai_mix" in patch:
                self.freq_bank.ai_mix = max(0.0, min(1.0, float(patch["ai_mix"])))
                applied_parts.append(f"ai_mix={self.freq_bank.ai_mix:.2f}")
            if "waveform" in patch and patch["waveform"] in ("sine_fm", "harmonic_step", "beat_pulse"):
                self.freq_bank.ai_waveform = str(patch["waveform"])
                applied_parts.append(f"wave={self.freq_bank.ai_waveform}")
            if "ai_offset_delta_hz" in patch:
                self.freq_bank.nudge_ai_frequencies(delta_hz=float(patch["ai_offset_delta_hz"]))
                applied_parts.append(f"off_delta={float(patch['ai_offset_delta_hz']):+.1f}Hz")
            for k in ("pipe_buffer_cap", "sched_quantum_ms", "cpu_gpu_pacing_bias", "channel_weight_gain"):
                if k in patch and k in self.ai.tunable_settings:
                    st = self.ai.tunable_settings[k]
                    st.value = max(st.min_val, min(st.max_val, float(patch[k])))
                    applied_parts.append(f"{k}={st.value:.2f}")
            if isinstance(patch.get("custom_rule"), dict):
                cr = dict(patch["custom_rule"])
                cr.setdefault("uses", 0)
                cr.setdefault("wins", 0)
                cr.setdefault("win_rate", 0.5)
                cr.setdefault("avg_utility_delta", 0.0)
                self.ai.custom_rules.append(cr)
                applied_parts.append(f"rule:{cr.get('name', 'patch_rule')}")
            summary_str = ", ".join(applied_parts) if applied_parts else "no-op"
            self.patch_history.append({"ts": time.time(), "source": source, "applied": summary_str})
            self.ai.decision_history.appendleft(f"[{source}] {summary_str}")
            self.llm_bridge.prompt_evolution.record_outcome(self.lookahead.predictor.last_prediction_error)
            return summary_str

    def trigger_council_debate_async(self, reason: str = "manual") -> None:
        with self._lock:
            if self._council_inflight:
                return
            self._council_inflight = True
            p95 = (
                sorted(self._latencies_ms)[min(len(self._latencies_ms) - 1, int(0.95 * len(self._latencies_ms)))]
                if self._latencies_ms
                else 0.0
            )
            ctx = {
                "reason": reason,
                "regime": self.lookahead.predictor.regime,
                "p95_lat_ms": p95,
                "skew_ms": float(self.latest_sys_metrics.get("cpu_gpu_skew_ms", 1.0)),
                "pipe_fill": len(self.pipe_queue) / max(1, self._pipe_cap()),
                "ai_mix": self.freq_bank.ai_mix,
                "pipe_buffer_cap": self.ai.tunable_settings["pipe_buffer_cap"].value,
                "cot_summary": " -> ".join(f"{s.stage}:{s.detail}" for s in self.ai.reasoning_chain),
            }
            failed_fb = list(self.ai.failed_rules_memory)
            research_fb = list(self.sampler_bots.research_notes)

        def _worker() -> None:
            try:
                patch, summary = self.llm_bridge.deliberate_council(ctx, failed_fb, research_fb)
                with self._lock:
                    self.lookahead.candidate_llm_patch = patch
                    ft = float(self.latest_sys_metrics.get("frame_time_ms", 16.67))
                    fl = len(self.pipe_queue) / max(1, self._pipe_cap())
                    sched_st = self.freq_bank.streams["sched_quantum_ms"]
                    delta_res = self.lookahead.evaluate_shadow_delta_patch(patch, ft, fl, sched_st.sys_freq_hz, sched_st.ai_freq_hz)
                    shadows = self.lookahead.shadow_results
                    math_best = max((shadows[k].calibrated_utility for k in ("alpha", "beta", "gamma") if k in shadows), default=-99.0)
                    if delta_res.calibrated_utility > math_best:
                        self.lookahead.delta_accepted_count += 1
                        applied_str = self.apply_patch_dict(patch, source="CouncilDelta")
                        self.ai.last_healing_action = f"Shadow Delta WON ({delta_res.calibrated_utility:+.2f} > {math_best:+.2f}): {applied_str}"
                    else:
                        self.lookahead.delta_rejected_count += 1
                        self.ai.failed_rules_memory.append(f"Shadow Delta ({delta_res.calibrated_utility:+.2f}) trailed math ({math_best:+.2f})")
                        self.ai.failed_rules_memory = self.ai.failed_rules_memory[-12:]
                        self.ai.last_healing_action = f"Shadow Delta trailed ({delta_res.calibrated_utility:+.2f} <= {math_best:+.2f}); kept math shadow"
                    self.ai.decision_history.appendleft(summary[:90])
            finally:
                with self._lock:
                    self._council_inflight = False

        threading.Thread(target=_worker, daemon=True).start()

    def run_workload_macro_sequence_async(
        self,
        cycles: int = 1,
        on_done: Callable[[str], None] | None = None,
    ) -> None:
        if self.macro_running:
            return
        self.macro_running = True

        def _worker() -> None:
            try:
                before_mat = [[round(v, 3) for v in row] for row in self.ai.band_regime_matrix]
                before_thr = self.snapshot()["out_rate"]
                for cyc in range(max(1, cycles)):
                    for wl, ticks, with_shock in self.MACRO_PLAYLIST:
                        with self._lock:
                            self.workload_profile = wl
                            self.macro_status = f"Cycle {cyc+1}/{cycles}: {wl} ({ticks}t)"
                        if with_shock:
                            self.game_feed.trigger_shock_spike()
                        for _ in range(ticks):
                            for k in range(10):
                                self.ingress.push_external({"macro": wl, "value": 1 + (k % 5)}, priority=6 if with_shock else 3)
                            self.step()
                            time.sleep(0.03)
                after_thr = self.snapshot()["out_rate"]
                after_mat = [[round(v, 3) for v in row] for row in self.ai.band_regime_matrix]
                comp = (
                    f"Macro({cycles}x) thr {before_thr:.1f}->{after_thr:.1f}/s | "
                    f"matrix[0] {before_mat[0]} -> {after_mat[0]}"
                )
                with self._lock:
                    self.last_macro_comparison = comp
                    self.macro_status = f"Completed {cycles} cycle(s)."
                if on_done is not None:
                    on_done(comp)
            finally:
                with self._lock:
                    self.macro_running = False

        threading.Thread(target=_worker, daemon=True).start()

    def apply_safe_os_lease(self, priority_level: str = "above_normal", ttl_s: float = 15.0, power_profile: str | None = None) -> str:
        msgs: list[str] = []
        if self.prio_ctrl is not None:
            try:
                res = self.prio_ctrl.apply_with_rollback(os.getpid(), priority_level, ttl_s=ttl_s)
                msgs.append(f"prio={res['status']}({priority_level},{ttl_s:.0f}s)")
            except Exception as exc:
                msgs.append(f"prio_err({exc})")
        if power_profile:
            try:
                pres = self.power_ctrl.apply_with_rollback(power_profile, ttl_s=ttl_s)
                msgs.append(f"pwr={pres['status']}({power_profile},{ttl_s:.0f}s)")
            except Exception as exc:
                msgs.append(f"pwr_err({exc})")
        return ", ".join(msgs) if msgs else "OS lease unavailable"

    def build_copilot_diagnostic_prompt(self) -> str:
        snap = self.snapshot()
        cot_lines = "\n".join(f"  - {s.stage}: {s.detail}" for s in self.ai.reasoning_chain)
        forecasts = ", ".join(
            f"t+{f.horizon_step}:{f.predicted_frame_time_ms:.1f}ms(p90={f.ft_p90_ms:.1f}ms)/{f.predicted_pipe_fill:.0%}"
            for f in self.lookahead.latest_forecasts
        )
        return (
            "You are assisting with a live Unified Test Bench & Adaptive AI controller.\n"
            f"Workload={snap['workload']} | Regime={snap['regime']} | CliffETA={snap['cliff_eta']}t | Lock={snap['resonance_lock']:.3f}\n"
            f"Throughput={snap['out_rate']:.1f}/s | P95 Lat={snap['p95_lat']:.1f}ms | Frame={snap['frame_time_ms']:.1f}ms | Skew={snap['cpu_gpu_skew_ms']:.2f}ms\n"
            f"Net={snap['net_rx_kbps']:.0f}KB/s | WebRTT={snap['web_rtt_ms']:.0f}ms | BeatMax={snap['max_beat_hz']:.1f}Hz\n"
            f"Forecasts: {forecasts}\n"
            f"9-Stage CoT:\n{cot_lines}\n"
            "Provide a concise diagnosis and, if helpful, a single JSON patch with keys from:\n"
            '{"ai_mix": 0.45, "waveform": "sine_fm|harmonic_step|beat_pulse", "ai_offset_delta_hz": 0.0, "pipe_buffer_cap": 600.0, "channel_weight_gain": 1.0, "rationale": "..."}'
        )

    def _pipe_cap(self) -> int:
        return max(100, int(self.ai.tunable_settings["pipe_buffer_cap"].value))

    def _sync_tunables_to_subsystems(self) -> None:
        q_val = self.ai.tunable_settings["sched_quantum_ms"].value
        self.dt = max(0.005, min(0.08, q_val / 1000.0))
        h_val = self.ai.tunable_settings["forecast_horizon_ms"].value
        self.forecaster.set_horizon_s(h_val / 1000.0)
        gain_val = self.ai.tunable_settings["channel_weight_gain"].value
        self.manual_rate_scale = max(0.3, min(2.5, gain_val * (20.0 / max(4.0, q_val))))

    def _reset_heap(self) -> None:
        self._heap = []
        now = self.sim_time
        for ch_id in range(self.num_channels):
            freq = max(1.0, self.base_freqs[ch_id] * self.rate_multipliers[ch_id] * self.manual_rate_scale)
            heapq.heappush(self._heap, (now + 1.0 / freq, ch_id))

    def set_workload(self, profile: str) -> None:
        with self._lock:
            self.workload_profile = profile
            if profile == "idle_desktop":
                self.worker.artificial_delay_s = 0.0005
                self.worker.timing_jitter_ms = 0.5
                self.worker.fault_rate = 0.0
                self.injected_cpu_gpu_skew_ms = 0.0
                self.injected_gpu_stress_pct = 0.0
            elif profile == "web_browsing":
                self.worker.artificial_delay_s = 0.002
                self.worker.timing_jitter_ms = 2.5
                self.worker.fault_rate = 0.005
                self.injected_cpu_gpu_skew_ms = 1.5
                self.injected_gpu_stress_pct = 12.0
            elif profile == "gaming_cpu_gpu":
                self.worker.artificial_delay_s = 0.004
                self.worker.timing_jitter_ms = 5.0
                self.worker.fault_rate = 0.015
                self.injected_cpu_gpu_skew_ms = 4.5
                self.injected_gpu_stress_pct = 38.0
            self.save_persistent_settings()

    def inject_sim_clock_skew(self, skew_ms: float) -> None:
        with self._lock:
            self.sim_clock_jitter_ms = max(-100.0, min(100.0, self.sim_clock_jitter_ms + skew_ms))

    def inject_cpu_gpu_skew(self, skew_ms: float) -> None:
        with self._lock:
            self.injected_cpu_gpu_skew_ms = max(0.0, min(40.0, self.injected_cpu_gpu_skew_ms + skew_ms))
            self.injected_gpu_stress_pct = max(0.0, min(65.0, self.injected_gpu_stress_pct + max(0.0, skew_ms * 1.8)))

    def trigger_shock_spike(self) -> None:
        with self._lock:
            self.game_feed.trigger_shock_spike()
            for i in range(45):
                self.ingress.push_external({"shock": True, "value": 10 + i, "anomaly_hint": True}, priority=9)

    def reset_metrics(self) -> None:
        with self._lock:
            self.guard.rollback_all(reason="reset_metrics")
            self.pushed = 0
            self.processed = 0
            self.dropped = 0
            self.ai_injected_packets = 0
            self.worker_errors = 0
            self.keep_alive_revivals = 0
            self.sim_time = 0.0
            self.sim_clock_jitter_ms = 0.0
            self.injected_cpu_gpu_skew_ms = 0.0
            self.injected_gpu_stress_pct = 0.0
            self.run_start_time = time.perf_counter()
            self._latencies_ms.clear()
            self.stage1_queue.clear()
            self.pipe_queue.clear()
            self.rate_multipliers = [1.0 for _ in range(self.num_channels)]
            self.manual_rate_scale = 1.0
            self.forecaster.reset()
            self.lookahead.reset()
            self.anomaly_detector.reset()
            self.ai.reset()
            self.freq_bank.reset()
            self._reset_heap()

    def set_paused(self, paused: bool) -> None:
        with self._lock:
            self._paused = paused

    def is_paused(self) -> bool:
        with self._lock:
            return self._paused

    def stop(self) -> None:
        self._stop_event.set()
        self.save_persistent_settings()
        self.copilot_bridge.stop()
        self.cpfr.stop()
        self.web_probe.stop()
        self.sampler_bots.stop()
        self.guard.stop()
        self.egress.close()

    def _choose_channel(self, regime: str = "STEADY") -> int:
        eff_weights = self.ai.effective_channel_weights(regime)
        if self.scheduler_mode == "highest_freq_first":
            return max(range(self.num_channels), key=lambda c: self.base_freqs[c] * self.rate_multipliers[c])
        if self.scheduler_mode == "lowest_freq_first":
            return min(range(self.num_channels), key=lambda c: self.base_freqs[c] * self.rate_multipliers[c])
        if self.scheduler_mode == "latency_aware":
            recent_avg = statistics.mean(self._latencies_ms) if self._latencies_ms else 0.0
            if recent_avg > 80.0:
                return min(range(self.num_channels), key=lambda c: self.base_freqs[c] * self.rate_multipliers[c])
        if self.scheduler_mode in ("ai_predictive_weights", "weighted_fair"):
            top_k = 12
            candidates = sorted(range(self.num_channels), key=lambda c: eff_weights[c], reverse=True)[:top_k]
            total_w = sum(max(0.05, eff_weights[c]) for c in candidates)
            r = random.uniform(0.0, total_w)
            acc = 0.0
            for c in candidates:
                acc += max(0.05, eff_weights[c])
                if acc >= r:
                    return c
        return random.randrange(self.num_channels)

    def _service_heap_until(self, target_time: float, max_events: int = 400) -> int:
        events = 0
        while self._heap and self._heap[0][0] <= target_time and events < max_events:
            t_ev, ch_id = heapq.heappop(self._heap)
            events += 1
            st_name = ("sched_quantum_ms", "cpu_gpu_pacing_bias", "forecast_horizon_ms", "channel_weight_gain")[ch_id % 4]
            st = self.freq_bank.streams[st_name]
            eff_freq = max(1.0, self.base_freqs[ch_id] * self.rate_multipliers[ch_id] * self.manual_rate_scale * (st.blended_freq_hz / max(1.0, st.sys_base_hz)))
            heapq.heappush(self._heap, (t_ev + 1.0 / eff_freq, ch_id))

            if self.stage1_queue:
                self.stage1_queue.sort(key=lambda x: (-int(x.get("priority", 1)), x.get("ts_in", 0.0)))
                item = self.stage1_queue.pop(0)
                if len(self.pipe_queue) < self._pipe_cap():
                    self.pipe_queue.append(item)
                else:
                    self.dropped += 1

            if self.pipe_queue:
                ch_pick = self._choose_channel(self.lookahead.predictor.regime)
                item = self.pipe_queue.pop(0)
                self.ai.record_channel_drain(ch_pick, int(item.get("priority", 1)))
                try:
                    rec = self.worker.execute(item, ch_pick, eff_freq)
                    self.processed += 1
                    self._latencies_ms.append(rec["latency_ms"])
                    if rec["ai_injected"]:
                        self.ai_injected_packets += 1
                    self.egress.emit(rec)
                except Exception as exc:
                    self.worker_errors += 1
                    self.egress.emit({"id": item.get("id"), "error": str(exc), "channel_id": ch_pick})
        return events

    def step(self) -> dict[str, Any]:
        with self._lock:
            now_mono = time.monotonic()
            if self._paused:
                return self.snapshot()

            if self.keep_alive_enabled and not self.guard._stop.is_set() and self.guard._thread is not None and not self.guard._thread.is_alive():
                self.guard._thread = threading.Thread(target=self.guard._watch_loop, daemon=True)
                self.guard._thread.start()
                self.keep_alive_revivals += 1

            self._sync_tunables_to_subsystems()
            prev_pushed = self.pushed
            prev_processed = self.processed

            ext_items = self.ingress.poll_batch(max_items=256)
            feed_items = self.game_feed.poll_batch(max_items=128)
            all_new = ext_items + feed_items
            high_prio_seen = False
            for it in all_new:
                if int(it.get("priority", 1)) >= 8 or bool(it.get("payload", {}).get("anomaly_hint", False)):
                    high_prio_seen = True
                if len(self.stage1_queue) < self.stage1_capacity:
                    self.stage1_queue.append(it)
                    self.pushed += 1
                else:
                    self.dropped += 1

            pushed_delta = max(0, self.pushed - prev_pushed)
            processed_delta = max(0, self.processed - prev_processed)
            inst_in_rate, inst_out_rate = self.forecaster.record_window_counts(now_mono, pushed_delta, processed_delta)
            exog_cadence = self._exogenous_cadence_factor()

            clock_offset_s = self.sim_clock_jitter_ms / 1000.0
            self.sim_time += self.dt
            self._service_heap_until(self.sim_time + clock_offset_s, max_events=450)

            elapsed = max(1e-6, time.perf_counter() - self.run_start_time)
            in_rate = self.pushed / elapsed
            out_rate = self.processed / elapsed
            cap = self._pipe_cap()
            fill_ratio = len(self.pipe_queue) / max(1, cap)
            drop_rate = self.dropped / max(1, self.pushed + self.dropped)
            avg_lat = statistics.mean(self._latencies_ms) if self._latencies_ms else 0.0
            p95_lat = (
                sorted(self._latencies_ms)[min(len(self._latencies_ms) - 1, int(0.95 * len(self._latencies_ms)))]
                if self._latencies_ms
                else 0.0
            )

            base_ft = max(8.0, 16.67 + max(0.0, fill_ratio - 0.5) * 24.0 + self.injected_cpu_gpu_skew_ms)
            gpu_hint = min(100.0, 25.0 + fill_ratio * 55.0 + self.injected_gpu_stress_pct)
            sys_m = self.telemetry.collect(sim_frame_time_ms=base_ft, gpu_load_hint=gpu_hint)
            sys_m["cpu_gpu_skew_ms"] = round(float(sys_m["cpu_gpu_skew_ms"]) + self.injected_cpu_gpu_skew_ms, 2)
            sys_m["drop_rate"] = drop_rate
            sys_m["throughput"] = out_rate
            sys_m["workload"] = self.workload_profile
            self.latest_sys_metrics = sys_m

            pipe_vel, pred_fill = self.forecaster.update_and_predict(
                sim_time=self.sim_time,
                fill_ratio=fill_ratio,
                ingress_rate=in_rate,
                egress_rate=out_rate,
                capacity=cap,
                exogenous_cadence=exog_cadence,
            )

            sched_st = self.freq_bank.streams["sched_quantum_ms"]
            actual_util_prev = self.ai._prev_score
            ahead_frames = self.lookahead.forecast(
                frame_time_ms=float(sys_m["frame_time_ms"]),
                skew_ms=float(sys_m["cpu_gpu_skew_ms"]),
                pipe_fill=fill_ratio,
                workload=self.workload_profile,
                p95_lat_ms=p95_lat,
                pushed_delta=pushed_delta,
                sys_hz=sched_st.sys_freq_hz,
                ai_hz=sched_st.ai_freq_hz,
                instant_rate=inst_in_rate,
                exogenous_cadence=exog_cadence,
                actual_util=actual_util_prev,
            )

            stream_freqs = {
                k: (v.sys_freq_hz, v.ai_freq_hz, v.blended_freq_hz)
                for k, v in self.freq_bank.streams.items()
            }
            w_sample = self.ai.effective_channel_weights(self.lookahead.predictor.regime)[:20]
            self.cpfr.record_tick_phase(
                regime=self.lookahead.predictor.regime,
                stream_freqs=stream_freqs,
                weights_sample=w_sample,
                queue_vel=pipe_vel,
                skew_ms=float(sys_m["cpu_gpu_skew_ms"]),
                utility=float(actual_util_prev if actual_util_prev is not None else 0.0),
            )

            max_gap = max((abs(st.ai_freq_hz - st.sys_freq_hz) for st in self.freq_bank.streams.values()), default=0.0)
            cp_hit = self.lookahead.predictor.ph_detector.change_detected
            alert = self.anomaly_detector.observe(
                now_mono=now_mono,
                pushed_delta=pushed_delta,
                avg_lat_ms=avg_lat,
                p95_lat_ms=p95_lat,
                fill_ratio=fill_ratio,
                max_freq_gap_hz=max_gap,
                high_prio_seen=high_prio_seen,
                change_point_alert=cp_hit,
            )
            if alert.active:
                self.cpfr.capture_failure_snapshot(self.lookahead.predictor.regime, alert.reason)
                if self.anomaly_detector.newly_triggered_this_step:
                    self.ai.synthesize_rule_from_anomaly(
                        alert=alert,
                        regime=self.lookahead.predictor.regime,
                        skew_ms=float(sys_m["cpu_gpu_skew_ms"]),
                        p95_lat_ms=p95_lat,
                        llm_bridge=self.llm_bridge,
                    )

            if self.foresight_inject_mode == "foresight_packets" and (pred_fill > 0.65 or ahead_frames[0].ft_p90_ms > 24.0):
                payload = self.lookahead.build_injection_payload(self.workload_profile)
                self.ingress.push_external(payload, priority=4)

            def _os_lease_cb(prio_lvl: str, ttl: float) -> str:
                if not self.real_os_leases_enabled:
                    return "sim-lease"
                if (now_mono - self._last_auto_lease_mono) < 20.0:
                    return "lease-cooldown"
                self._last_auto_lease_mono = now_mono
                return self.apply_safe_os_lease(priority_level=prio_lvl, ttl_s=ttl)

            setting_vals = {k: v.value for k, v in self.ai.tunable_settings.items()}
            self.rate_multipliers, self.scheduler_mode, learn_sig = self.ai.evaluate_step(
                ingress_rate=in_rate,
                egress_rate=out_rate,
                fill_ratio=fill_ratio,
                pipe_velocity=pipe_vel,
                predicted_fill_ratio=pred_fill,
                drop_rate=drop_rate,
                avg_lat_ms=avg_lat,
                p95_lat_ms=p95_lat,
                errors=self.worker_errors,
                rate_multipliers=self.rate_multipliers,
                current_mode=self.scheduler_mode,
                ai_control_mode=self.ai_control_mode,
                allow_mode_auto_switch=self.auto_switch_mode,
                sys_metrics=sys_m,
                freq_bank=self.freq_bank,
                ahead_frames=ahead_frames,
                lookahead_engine=self.lookahead,
                os_lease_callback=_os_lease_cb,
                cpfr_crystal=self.cpfr,
            )
            self.freq_bank.tick(self.sim_time, self.dt, setting_vals, ai_learning_signal=learn_sig)

            if self.council_auto_enabled and (now_mono - self._last_council_mono) >= 12.0:
                if float(sys_m["frame_time_ms"]) > 28.0 or p95_lat > 75.0 or self.lookahead.predictor.regime == "SATURATION_CLIFF":
                    self._last_council_mono = now_mono
                    self.trigger_council_debate_async(reason="auto_threshold")

            return self.snapshot()

    def log_run_summary(self, label: str | None = None) -> dict[str, Any]:
        with self._lock:
            snap = self.snapshot()
            summary = {
                "timestamp": time.strftime("%Y-%m-%d %H:%M:%S"),
                "label": label or self.run_label,
                "workload": self.workload_profile,
                "regime": self.lookahead.predictor.regime,
                "resonance_lock": self.lookahead.resonance_lock,
                "winning_shadow": self.lookahead.winning_shadow,
                "ai_control_mode": self.ai_control_mode,
                "scheduler_mode": self.scheduler_mode,
                "ai_freq_mix": round(self.freq_bank.ai_mix, 2),
                "foresight_inject_mode": self.foresight_inject_mode,
                "ai_injected_packets": self.ai_injected_packets,
                "anomalies_detected": self.anomaly_detector.total_anomalies,
                "web_samples_fetched": self.sampler_bots.sample_count,
                "duration_s": round(snap["elapsed_s"], 2),
                "ingress_pushed": self.pushed,
                "processed": self.processed,
                "dropped": self.dropped,
                "worker_errors": self.worker_errors,
                "drop_rate": round(snap["drop_rate"], 4),
                "throughput_per_s": round(snap["out_rate"], 2),
                "avg_latency_ms": round(snap["avg_lat"], 2),
                "p95_latency_ms": round(snap["p95_lat"], 2),
                "frame_time_ms": round(snap["frame_time_ms"], 2),
                "cpu_gpu_skew_ms": round(snap["cpu_gpu_skew_ms"], 2),
                "self_heal_actions": self.ai.self_heal_count,
                "top_reasoning_chain": " -> ".join(f"{s.stage}:{s.detail}" for s in self.ai.reasoning_chain),
            }
            self.run_logger.record_run(summary)
            return summary

    def snapshot(self) -> dict[str, Any]:
        with self._lock:
            elapsed = max(1e-6, time.perf_counter() - self.run_start_time)
            avg_lat = statistics.mean(self._latencies_ms) if self._latencies_ms else 0.0
            p95_lat = (
                sorted(self._latencies_ms)[min(len(self._latencies_ms) - 1, int(0.95 * len(self._latencies_ms)))]
                if self._latencies_ms
                else 0.0
            )
            sys_m = self.latest_sys_metrics or {
                "cpu_pct": 0.0,
                "mem_pct": 0.0,
                "gpu_util_pct": 0.0,
                "frame_time_ms": 16.67,
                "cpu_gpu_skew_ms": 0.0,
                "net_rx_kbps": 0.0,
                "net_tx_kbps": 0.0,
                "web_rtt_ms": 0.0,
                "web_reachable": False,
                "web_status": "init",
            }
            alert = self.anomaly_detector.current_alert
            now_mono = time.monotonic()
            alert_active = alert.active and now_mono < alert.expires_at
            pred = self.lookahead.predictor
            return {
                "paused": self._paused,
                "elapsed_s": elapsed,
                "sim_time": self.sim_time,
                "workload": self.workload_profile,
                "regime": pred.regime,
                "next_regime": pred.predicted_next_regime,
                "cliff_eta": pred.cliff_eta_ticks,
                "expected_cliff_ticks": pred.expected_cliff_hitting_ticks,
                "changepoint": pred.last_changepoint_msg,
                "resonance_lock": self.lookahead.resonance_lock,
                "winning_shadow": self.lookahead.winning_shadow,
                "p90_breach_warning": self.lookahead.p90_breach_warning,
                "scheduler_mode": self.scheduler_mode,
                "ai_control_mode": self.ai_control_mode,
                "foresight_inject_mode": self.foresight_inject_mode,
                "ai_mix": self.freq_bank.ai_mix,
                "ai_waveform": self.freq_bank.ai_waveform,
                "ai_master_offset_hz": self.freq_bank.ai_master_offset_hz,
                "active_recipe": self.ai.active_recipe.name if self.ai.active_recipe else "none",
                "verification_tag": self.ai.last_verification_tag,
                "max_beat_hz": self.cpfr.max_beat_hz,
                "beat_collision_eta": self.cpfr.collision_in_steps,
                "lucid_cycles": self.cpfr.lucid_replay_cycles,
                "stage1_used": len(self.stage1_queue),
                "stage1_cap": self.stage1_capacity,
                "pipe_used": len(self.pipe_queue),
                "pipe_cap": self._pipe_cap(),
                "pushed": self.pushed,
                "processed": self.processed,
                "dropped": self.dropped,
                "ai_injected_packets": self.ai_injected_packets,
                "errors": self.worker_errors,
                "keep_alive_revivals": self.keep_alive_revivals,
                "in_rate": self.pushed / elapsed,
                "out_rate": self.processed / elapsed,
                "inst_in_rate": self.forecaster.instant_ingress_rate,
                "inst_out_rate": self.forecaster.instant_egress_rate,
                "drop_rate": self.dropped / max(1, self.pushed + self.dropped),
                "avg_lat": avg_lat,
                "p95_lat": p95_lat,
                "cpu_pct": float(sys_m.get("cpu_pct", 0.0)),
                "mem_pct": float(sys_m.get("mem_pct", 0.0)),
                "gpu_util_pct": float(sys_m.get("gpu_util_pct", 0.0)),
                "frame_time_ms": float(sys_m.get("frame_time_ms", 16.67)),
                "cpu_gpu_skew_ms": float(sys_m.get("cpu_gpu_skew_ms", 0.0)),
                "net_rx_kbps": float(sys_m.get("net_rx_kbps", 0.0)),
                "net_tx_kbps": float(sys_m.get("net_tx_kbps", 0.0)),
                "web_rtt_ms": float(sys_m.get("web_rtt_ms", 0.0)),
                "web_reachable": bool(sys_m.get("web_reachable", False)),
                "web_status": str(sys_m.get("web_status", "init")),
                "self_heal_count": self.ai.self_heal_count,
                "active_leases": self.guard.active_names(),
                "pending_proposals": len(self.ai.pending_proposals),
                "web_samples_count": self.sampler_bots.sample_count,
                "anomaly_active": alert_active,
                "anomaly_glyph": alert.glyph if alert_active else "",
                "anomaly_score": alert.score if alert_active else 0.0,
                "anomaly_reason": alert.reason if alert_active else "",
                "anomaly_total": self.anomaly_detector.total_anomalies,
            }


def build_engine(egress_path: str = "testbench_egress.jsonl", runs_jsonl: str = "testbench_runs.jsonl", runs_csv: str = "testbench_runs.csv") -> UnifiedTestBenchEngine:
    ingress = QueueIngress(maxsize=25_000)
    worker = DefaultBackendWorker()
    egress = JsonlEgress(filepath=egress_path)
    run_logger = RunComparisonLogger(jsonl_path=runs_jsonl, csv_path=runs_csv)
    guard = RollbackGuard(check_interval_s=0.4)
    settings_store = PersistentSettingsStore("testbench_settings.json")
    return UnifiedTestBenchEngine(
        ingress=ingress,
        worker=worker,
        egress=egress,
        run_logger=run_logger,
        rollback_guard=guard,
        settings_store=settings_store,
    )


# =====================================================================
# 10. Full-Screen / High-Res Tkinter GUI with Tabs, Collaborators & Swarm
# =====================================================================

class UnifiedTestBenchGUI:
    def __init__(self, root: tk.Tk, engine: UnifiedTestBenchEngine, tick_ms: int = 200):
        self.root = root
        self.engine = engine
        self.tick_ms = tick_ms
        self._closing = False
        self._selected_collab_id: str | None = None

        self.root.title("Unified Test Bench — Predictive AI, CPFR Crystal, Collaborators & Swarm")
        try:
            self.root.state("zoomed")
        except Exception:
            w = self.root.winfo_screenwidth()
            h = self.root.winfo_screenheight()
            self.root.geometry(f"{w}x{h}+0+0")
        self.root.minsize(1100, 680)

        self.status_var = tk.StringVar(value="Starting...")
        self.summary_var = tk.StringVar(value="")
        self.anomaly_glyph_var = tk.StringVar(value="")
        self.anomaly_detail_var = tk.StringVar(value="Stream Normal")
        self.web_latest_var = tk.StringVar(value="v2 Swarm (Harvester / Scout / Chaos / LANMesh): idle")
        self.llm_status_var = tk.StringVar(value="Council + Local LLM (Ollama/LM Studio) ready.")
        self.collab_summary_var = tk.StringVar(value="Collaborators: click 'Scan Machine & Providers' or broadcast.")
        self.swarm_consensus_var = tk.StringVar(value="Consensus: ready.")
        self.proposal_var = tk.StringVar(value="No pending proposals.")
        self.preset_var = tk.StringVar(value="Ollama (Local :11434)")
        self.preset_target_var = tk.StringVar(value="all")
        self.obj_w_var = tk.StringVar(value="L=0.25 T=0.30 R=0.25 Th=0.20")
        self.matrix_var = tk.StringVar(value="Band x Regime Matrix: loading...")

        self._build_top_bar()
        self.notebook = ttk.Notebook(self.root)
        self.notebook.pack(fill=tk.BOTH, expand=True, padx=8, pady=4)

        self.tab_main = ttk.Frame(self.notebook)
        self.tab_collab = ttk.Frame(self.notebook)
        self.tab_ai_deep = ttk.Frame(self.notebook)

        self.notebook.add(self.tab_main, text="Live Telemetry & Control")
        self.notebook.add(self.tab_collab, text="Collaborators & Swarm")
        self.notebook.add(self.tab_ai_deep, text="AI Matrix, Forecaster & CoT")

        self._build_main_tab()
        self._build_collab_tab()
        self._build_ai_deep_tab()

        self.root.protocol("WM_DELETE_WINDOW", self._on_close)

        # Schedule first tick asynchronously so the window draws immediately without blocking __init__
        self.root.after(50, self._tick_wrapper)
        self.root.after(150, self._auto_scan_collaborators_once)

    def _auto_scan_collaborators_once(self) -> None:
        if self._closing:
            return
        self._on_scan_collaborators()

    def _build_top_bar(self) -> None:
        top = ttk.Frame(self.root, padding=(8, 6))
        top.pack(fill=tk.X)

        ttk.Label(top, textvariable=self.status_var, font=("Segoe UI", 10, "bold")).pack(side=tk.LEFT, padx=(0, 10))

        self.anomaly_badge = tk.Label(
            top,
            textvariable=self.anomaly_glyph_var,
            font=("Segoe UI", 13, "bold"),
            fg="#b0bec5",
            bg="#263238",
            padx=8,
            pady=1,
            relief=tk.GROOVE,
            bd=2,
        )
        self.anomaly_badge.pack(side=tk.LEFT, padx=(0, 6))
        ttk.Label(top, textvariable=self.anomaly_detail_var, font=("Segoe UI", 8)).pack(side=tk.LEFT, padx=(0, 12))

        btn_frame = ttk.Frame(top)
        btn_frame.pack(side=tk.RIGHT)

        self.pause_btn = ttk.Button(btn_frame, text="Pause", command=self._toggle_pause)
        self.pause_btn.pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="+100 Burst", command=lambda: self._inject_burst(100)).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="Shock Spike", command=self._on_shock_spike).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="Macro 1x", command=lambda: self._on_run_macro(1)).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="Council Now", command=lambda: self.engine.trigger_council_debate_async("manual_btn")).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="Save & Reset", command=self._on_reset_and_save).pack(side=tk.LEFT, padx=2)

    def _build_main_tab(self) -> None:
        p = self.tab_main
        ttk.Label(p, textvariable=self.summary_var, font=("Consolas", 9), wraplength=1500, justify=tk.LEFT).pack(fill=tk.X, padx=8, pady=(6, 4))

        row1 = ttk.Frame(p, padding=(8, 2))
        row1.pack(fill=tk.X)

        ttk.Label(row1, text="Workload:").pack(side=tk.LEFT)
        self.workload_cb = ttk.Combobox(row1, values=["idle_desktop", "web_browsing", "gaming_cpu_gpu"], width=15, state="readonly")
        self.workload_cb.set(self.engine.workload_profile)
        self.workload_cb.pack(side=tk.LEFT, padx=4)
        self.workload_cb.bind("<<ComboboxSelected>>", lambda _e: self.engine.set_workload(self.workload_cb.get()))

        ttk.Label(row1, text="Scheduler:").pack(side=tk.LEFT, padx=(8, 0))
        self.mode_cb = ttk.Combobox(row1, values=AdaptiveTweakAndHealingController.SCHEDULER_MODES, width=20, state="readonly")
        self.mode_cb.set(self.engine.scheduler_mode)
        self.mode_cb.pack(side=tk.LEFT, padx=4)
        self.mode_cb.bind("<<ComboboxSelected>>", lambda _e: setattr(self.engine, "scheduler_mode", self.mode_cb.get()))

        ttk.Label(row1, text="AI Mode:").pack(side=tk.LEFT, padx=(8, 0))
        self.ai_mode_cb = ttk.Combobox(row1, values=AdaptiveTweakAndHealingController.AI_CONTROL_MODES, width=18, state="readonly")
        self.ai_mode_cb.set(self.engine.ai_control_mode)
        self.ai_mode_cb.pack(side=tk.LEFT, padx=4)
        self.ai_mode_cb.bind("<<ComboboxSelected>>", lambda _e: setattr(self.engine, "ai_control_mode", self.ai_mode_cb.get()))

        ttk.Label(row1, text="Foresight:").pack(side=tk.LEFT, padx=(8, 0))
        self.foresight_cb = ttk.Combobox(row1, values=list(UnifiedTestBenchEngine.FORESIGHT_INJECT_MODES), width=18, state="readonly")
        self.foresight_cb.set(self.engine.foresight_inject_mode)
        self.foresight_cb.pack(side=tk.LEFT, padx=4)
        self.foresight_cb.bind("<<ComboboxSelected>>", lambda _e: setattr(self.engine, "foresight_inject_mode", self.foresight_cb.get()))

        row2 = ttk.Frame(p, padding=(8, 4))
        row2.pack(fill=tk.X)

        ttk.Label(row2, text="AI Mix:").pack(side=tk.LEFT)
        self.mix_scale = ttk.Scale(row2, from_=0.0, to=1.0, length=110, command=self._on_mix_slide)
        self.mix_scale.set(self.engine.freq_bank.ai_mix)
        self.mix_scale.pack(side=tk.LEFT, padx=4)

        ttk.Label(row2, text="Wave:").pack(side=tk.LEFT, padx=(8, 0))
        self.wave_cb = ttk.Combobox(row2, values=["sine_fm", "harmonic_step", "beat_pulse"], width=13, state="readonly")
        self.wave_cb.set(self.engine.freq_bank.ai_waveform)
        self.wave_cb.pack(side=tk.LEFT, padx=4)
        self.wave_cb.bind("<<ComboboxSelected>>", lambda _e: setattr(self.engine.freq_bank, "ai_waveform", self.wave_cb.get()))

        ttk.Button(row2, text="-10Hz", command=lambda: self.engine.freq_bank.nudge_ai_frequencies(-10.0)).pack(side=tk.LEFT, padx=2)
        ttk.Button(row2, text="+10Hz", command=lambda: self.engine.freq_bank.nudge_ai_frequencies(+10.0)).pack(side=tk.LEFT, padx=2)
        ttk.Button(row2, text="OS Lease 15s", command=self._on_apply_os_lease).pack(side=tk.LEFT, padx=(10, 2))
        ttk.Button(row2, text="Rollback Now", command=self._on_rollback_now).pack(side=tk.LEFT, padx=2)
        ttk.Button(row2, text="Log Run CSV", command=lambda: self.engine.log_run_summary()).pack(side=tk.LEFT, padx=2)

        prop_row = ttk.Frame(p, padding=(8, 2))
        prop_row.pack(fill=tk.X)
        ttk.Label(prop_row, textvariable=self.proposal_var, font=("Consolas", 9)).pack(side=tk.LEFT, padx=(0, 8))
        ttk.Button(prop_row, text="Accept #", command=lambda: self._resolve_top_proposal(True)).pack(side=tk.LEFT, padx=2)
        ttk.Button(prop_row, text="Reject #", command=lambda: self._resolve_top_proposal(False)).pack(side=tk.LEFT, padx=2)

        bot_row = ttk.Frame(p, padding=(8, 4))
        bot_row.pack(fill=tk.X)
        self.bots_var = tk.BooleanVar(value=self.engine.sampler_bots.enabled)
        ttk.Checkbutton(bot_row, text="4-Bot Swarm v2", variable=self.bots_var, command=self._toggle_bots).pack(side=tk.LEFT)
        self.bot_query_entry = ttk.Entry(bot_row, width=28)
        self.bot_query_entry.insert(0, self.engine.sampler_bots.custom_query)
        self.bot_query_entry.pack(side=tk.LEFT, padx=4)
        ttk.Button(bot_row, text="Bot Step", command=self._on_bot_sample_once).pack(side=tk.LEFT, padx=2)
        ttk.Button(bot_row, text="Copilot + Watch", command=self._on_open_copilot).pack(side=tk.LEFT, padx=(10, 2))
        ttk.Button(bot_row, text="Open Swarm Tab", command=lambda: self.notebook.select(self.tab_collab)).pack(side=tk.LEFT, padx=2)

        ttk.Label(p, textvariable=self.web_latest_var, font=("Consolas", 8)).pack(fill=tk.X, padx=8)
        ttk.Label(p, textvariable=self.llm_status_var, font=("Consolas", 8)).pack(fill=tk.X, padx=8, pady=(0, 4))

        cols = ttk.Frame(p, padding=(8, 2))
        cols.pack(fill=tk.BOTH, expand=True)

        left_box = ttk.LabelFrame(cols, text="Dual Frequency Streams & Shadow Universes", padding=6)
        left_box.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=(0, 4))
        self.freq_text = tk.Text(left_box, height=18, font=("Consolas", 9), wrap=tk.WORD)
        self.freq_text.pack(fill=tk.BOTH, expand=True)

        right_box = ttk.LabelFrame(cols, text="Live Egress Stream (Recent)", padding=6)
        right_box.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=(4, 0))
        self.egress_text = tk.Text(right_box, height=18, font=("Consolas", 9), wrap=tk.WORD)
        self.egress_text.pack(fill=tk.BOTH, expand=True)

    def _build_collab_tab(self) -> None:
        tab = self.tab_collab

        top_bar = ttk.Frame(tab, padding=(8, 6))
        top_bar.pack(fill=tk.X)
        ttk.Button(top_bar, text="Scan Machine & Providers", command=self._on_scan_collaborators).pack(side=tk.LEFT, padx=(0, 6))
        ttk.Button(top_bar, text="Toggle Selected", command=self._on_toggle_selected_collab).pack(side=tk.LEFT, padx=(0, 6))
        ttk.Button(top_bar, text="Open Selected Web Tabs", command=self._on_open_selected_web_tabs).pack(side=tk.LEFT, padx=(0, 10))
        ttk.Label(top_bar, textvariable=self.collab_summary_var, font=("Consolas", 9)).pack(side=tk.LEFT)

        reg_bar = ttk.Frame(tab, padding=(8, 2))
        reg_bar.pack(fill=tk.X)
        ttk.Label(reg_bar, text="Add Endpoint/Peer:").pack(side=tk.LEFT)
        self.custom_name_entry = ttk.Entry(reg_bar, width=18)
        self.custom_name_entry.insert(0, "Local vLLM")
        self.custom_name_entry.pack(side=tk.LEFT, padx=3)
        self.custom_url_entry = ttk.Entry(reg_bar, width=34)
        self.custom_url_entry.insert(0, "http://127.0.0.1:8000/v1/chat/completions")
        self.custom_url_entry.pack(side=tk.LEFT, padx=3)
        self.custom_model_entry = ttk.Entry(reg_bar, width=16)
        self.custom_model_entry.insert(0, "default")
        self.custom_model_entry.pack(side=tk.LEFT, padx=3)
        ttk.Button(reg_bar, text="Add Collaborator", command=self._on_add_custom_collab).pack(side=tk.LEFT, padx=4)

        mid = ttk.Frame(tab, padding=(8, 4))
        mid.pack(fill=tk.BOTH, expand=True)

        nodes_box = ttk.LabelFrame(mid, text="Detected & Configured Collaborators (#0 = Name/Mark)", padding=6)
        nodes_box.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=(0, 4))

        # show="tree headings" exposes #0 so text=mark + n.name is visible
        self.nodes_tree = ttk.Treeview(nodes_box, columns=("type", "status", "lat"), show="tree headings", height=10)
        self.nodes_tree.heading("#0", text="Collaborator")
        self.nodes_tree.column("#0", width=210, anchor=tk.W)
        self.nodes_tree.heading("type", text="Type")
        self.nodes_tree.column("type", width=110, anchor=tk.W)
        self.nodes_tree.heading("status", text="Status")
        self.nodes_tree.column("status", width=75, anchor=tk.W)
        self.nodes_tree.heading("lat", text="ms")
        self.nodes_tree.column("lat", width=65, anchor=tk.E)
        self.nodes_tree.pack(fill=tk.BOTH, expand=True)
        self.nodes_tree.bind("<<TreeviewSelect>>", self._on_collab_tree_select)

        swarm_box = ttk.LabelFrame(mid, text="Multi-AI Swarm Broadcast & Consensus", padding=6)
        swarm_box.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=(4, 0))

        b_ctrl = ttk.Frame(swarm_box)
        b_ctrl.pack(fill=tk.X, pady=(0, 4))
        ttk.Label(b_ctrl, text="Personas/Node:").pack(side=tk.LEFT)
        self.crowd_spin = ttk.Spinbox(b_ctrl, from_=1, to=6, width=4)
        self.crowd_spin.set("2")
        self.crowd_spin.pack(side=tk.LEFT, padx=4)
        self.include_telem_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(b_ctrl, text="Attach Telemetry", variable=self.include_telem_var).pack(side=tk.LEFT, padx=4)
        ttk.Button(b_ctrl, text="Broadcast Swarm", command=self._on_broadcast_swarm).pack(side=tk.LEFT, padx=4)
        ttk.Button(b_ctrl, text="Apply Consensus Patch", command=self._on_apply_consensus_patch).pack(side=tk.LEFT, padx=2)

        self.swarm_prompt_text = tk.Text(swarm_box, height=3, font=("Consolas", 9), wrap=tk.WORD)
        self.swarm_prompt_text.insert("1.0", "Diagnose current latency, queue fill, and frequency beat; propose tuning improvements.")
        self.swarm_prompt_text.pack(fill=tk.X, pady=(0, 4))

        ttk.Label(swarm_box, textvariable=self.swarm_consensus_var, font=("Consolas", 8), wraplength=680).pack(fill=tk.X, pady=(0, 4))

        self.swarm_feed_text = tk.Text(swarm_box, height=11, font=("Consolas", 9), wrap=tk.WORD)
        self.swarm_feed_text.pack(fill=tk.BOTH, expand=True)

    def _build_ai_deep_tab(self) -> None:
        tab = self.tab_ai_deep

        preset_bar = ttk.Frame(tab, padding=(8, 6))
        preset_bar.pack(fill=tk.X)
        ttk.Label(preset_bar, text="Local LLM Preset:").pack(side=tk.LEFT)
        preset_cb = ttk.Combobox(preset_bar, textvariable=self.preset_var, values=list(LOCAL_LLM_PRESETS.keys()), width=24, state="readonly")
        preset_cb.pack(side=tk.LEFT, padx=4)
        target_cb = ttk.Combobox(preset_bar, textvariable=self.preset_target_var, values=["all", "api", "architect", "overclocker", "arbiter"], width=12, state="readonly")
        target_cb.pack(side=tk.LEFT, padx=4)
        ttk.Button(preset_bar, text="Apply Preset", command=self._on_apply_llm_preset).pack(side=tk.LEFT, padx=4)
        ttk.Button(preset_bar, text="Macro 1x", command=lambda: self._on_run_macro(1)).pack(side=tk.LEFT, padx=(12, 2))
        ttk.Button(preset_bar, text="Macro 2x", command=lambda: self._on_run_macro(2)).pack(side=tk.LEFT, padx=2)

        obj_bar = ttk.Frame(tab, padding=(8, 2))
        obj_bar.pack(fill=tk.X)
        ttk.Label(obj_bar, textvariable=self.obj_w_var, font=("Consolas", 9, "bold")).pack(side=tk.LEFT, padx=(0, 10))
        ttk.Button(obj_bar, text="Balanced", command=lambda: self._set_obj(0.25, 0.30, 0.25, 0.20)).pack(side=tk.LEFT, padx=2)
        ttk.Button(obj_bar, text="Low Latency", command=lambda: self._set_obj(0.55, 0.15, 0.20, 0.10)).pack(side=tk.LEFT, padx=2)
        ttk.Button(obj_bar, text="Max Throughput", command=lambda: self._set_obj(0.15, 0.55, 0.20, 0.10)).pack(side=tk.LEFT, padx=2)
        ttk.Button(obj_bar, text="Cool / Low Power", command=lambda: self._set_obj(0.20, 0.15, 0.20, 0.45)).pack(side=tk.LEFT, padx=2)

        ttk.Label(tab, textvariable=self.matrix_var, font=("Consolas", 8)).pack(fill=tk.X, padx=8, pady=(2, 4))

        body = ttk.Frame(tab, padding=(8, 2))
        body.pack(fill=tk.BOTH, expand=True)

        cot_box = ttk.LabelFrame(body, text="9-Stage Reflective Chain-of-Thought", padding=6)
        cot_box.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=(0, 4))
        self.cot_text = tk.Text(cot_box, height=20, font=("Consolas", 9), wrap=tk.WORD)
        self.cot_text.pack(fill=tk.BOTH, expand=True)

        f_box = ttk.LabelFrame(body, text="Multi-Horizon Forecast (p50 / p90) & CPFR Crystal", padding=6)
        f_box.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=(4, 0))
        self.forecast_text = tk.Text(f_box, height=20, font=("Consolas", 9), wrap=tk.WORD)
        self.forecast_text.pack(fill=tk.BOTH, expand=True)

    def _set_obj(self, l: float, t: float, r: float, th: float) -> None:
        self.engine.set_objective_weights(l, t, r, th)
        self.obj_w_var.set(f"L={l:.2f} T={t:.2f} R={r:.2f} Th={th:.2f}")

    def _on_apply_llm_preset(self) -> None:
        msg = self.engine.llm_bridge.apply_local_preset(self.preset_var.get(), self.preset_target_var.get())
        self.llm_status_var.set(msg)

    def _on_run_macro(self, cycles: int) -> None:
        self.engine.run_workload_macro_sequence_async(
            cycles=cycles,
            on_done=lambda comp: self.root.after(0, lambda: self.llm_status_var.set(comp)),
        )

    def _toggle_pause(self) -> None:
        paused = not self.engine.is_paused()
        self.engine.set_paused(paused)
        self.pause_btn.config(text="Resume" if paused else "Pause")

    def _inject_burst(self, count: int) -> None:
        for i in range(count):
            self.engine.ingress.push_external({"burst": True, "value": 1 + (i % 9)}, priority=6 if i % 5 == 0 else 2)

    def _on_shock_spike(self) -> None:
        self.engine.trigger_shock_spike()

    def _on_reset_and_save(self) -> None:
        self.engine.reset_metrics()
        self.engine.save_persistent_settings()

    def _on_mix_slide(self, val_str: str) -> None:
        try:
            self.engine.freq_bank.ai_mix = max(0.0, min(1.0, float(val_str)))
        except ValueError:
            pass

    def _on_apply_os_lease(self) -> None:
        msg = self.engine.apply_safe_os_lease("above_normal", ttl_s=15.0)
        self.llm_status_var.set(f"OS Lease: {msg}")

    def _on_rollback_now(self) -> None:
        self.engine.guard.rollback_all(reason="manual_button")
        self.llm_status_var.set("All active OS leases rolled back.")

    def _resolve_top_proposal(self, accept: bool) -> None:
        if not self.engine.ai.pending_proposals:
            return
        top_id = self.engine.ai.pending_proposals[0].proposal_id
        msg = self.engine.ai.resolve_proposal(top_id, accept=accept, apply_patch_fn=lambda p: self.engine.apply_patch_dict(p, source="Proposal"))
        self.llm_status_var.set(msg)

    def _toggle_bots(self) -> None:
        self.engine.sampler_bots.enabled = bool(self.bots_var.get())
        self.engine.sampler_bots.set_custom_query(self.bot_query_entry.get())

    def _on_bot_sample_once(self) -> None:
        q = self.bot_query_entry.get().strip() or None

        def _job() -> None:
            line = self.engine.sampler_bots.sample_once(custom_query=q, engine=self.engine)
            self.root.after(0, lambda: self.web_latest_var.set(line))

        threading.Thread(target=_job, daemon=True).start()

    def _on_open_copilot(self) -> None:
        prompt = self.engine.build_copilot_diagnostic_prompt()
        msg = self.engine.copilot_bridge.open_copilot(
            self.root,
            prompt,
        )
        self.engine.copilot_bridge.arm_clipboard_watcher(
            self.root,
            duration_s=60.0,
            on_patch_detected=lambda p, src: self.root.after(0, lambda: self._handle_watcher_patch(p, src)),
            on_text_detected=lambda txt, src: self.root.after(0, lambda: self.llm_status_var.set(f"[{src}] {txt[:120]}")),
        )
        self.llm_status_var.set(msg)

    def _handle_watcher_patch(self, patch: dict[str, Any], src: str) -> None:
        prop = self.engine.ai.queue_external_patch_proposal(patch, source_label=src)
        self.llm_status_var.set(f"Watcher queued Proposal #{prop.proposal_id}: {prop.setting_name}")

    def _on_scan_collaborators(self) -> None:
        self.collab_summary_var.set("Scanning local ports, CLI tools, cloud APIs & mesh...")

        def _job() -> None:
            self.engine.scan_local_collaborators()
            self.root.after(0, self._refresh_collaborators_tree)

        threading.Thread(target=_job, daemon=True).start()

    def _refresh_collaborators_tree(self) -> None:
        nodes = self.engine.scanner.list_nodes()
        self.collab_summary_var.set(self.engine.scanner.last_scan_summary)
        for iid in self.nodes_tree.get_children():
            self.nodes_tree.delete(iid)
        for n in nodes:
            mark = "[x] " if n.selected else "[ ] "
            lat_str = f"{n.latency_ms:.0f}" if n.latency_ms > 0 else "-"
            self.nodes_tree.insert("", tk.END, iid=n.node_id, text=mark + n.name, values=(n.collab_type, n.status, lat_str))

    def _on_collab_tree_select(self, _event: Any) -> None:
        sel = self.nodes_tree.selection()
        if sel:
            self._selected_collab_id = sel[0]

    def _on_toggle_selected_collab(self) -> None:
        if not self._selected_collab_id:
            return
        self.engine.scanner.toggle_selected(self._selected_collab_id)
        self._refresh_collaborators_tree()

    def _on_open_selected_web_tabs(self) -> None:
        prompt = self.swarm_prompt_text.get("1.0", tk.END).strip()
        packet = self.engine.broadcaster.build_web_consensus_packet(prompt, self.summary_var.get())
        self.engine.copilot_bridge.copy_to_clipboard(self.root, packet)
        opened = 0
        for n in self.engine.scanner.list_nodes():
            if n.selected and n.collab_type == "Web Tab" and n.endpoint_or_url.startswith("http"):
                webbrowser.open(n.endpoint_or_url)
                opened += 1
        self.engine.copilot_bridge.arm_clipboard_watcher(
            self.root,
            duration_s=60.0,
            on_patch_detected=lambda p, src: self.root.after(0, lambda: self._handle_watcher_patch(p, src)),
            on_text_detected=lambda txt, src: self.root.after(0, lambda: self.llm_status_var.set(f"[{src}] {txt[:120]}")),
        )
        self.swarm_consensus_var.set(f"Copied consensus packet & opened {opened} web tab(s); watching clipboard 60s.")

    def _on_add_custom_collab(self) -> None:
        self.engine.scanner.add_custom_node(
            name=self.custom_name_entry.get(),
            endpoint_or_url=self.custom_url_entry.get(),
            model=self.custom_model_entry.get(),
        )
        self._refresh_collaborators_tree()

    def _on_broadcast_swarm(self) -> None:
        prompt = self.swarm_prompt_text.get("1.0", tk.END).strip()
        if not prompt:
            return
        try:
            mult = int(self.crowd_spin.get())
        except ValueError:
            mult = 2
        self.swarm_consensus_var.set("Broadcasting across selected collaborators...")

        def _on_rep(rep: SwarmReply) -> None:
            line = f"[{rep.timestamp}] {rep.node_name} ({rep.persona}, {rep.latency_ms:.0f}ms): {rep.content}\n"
            self.root.after(0, lambda l=line: self._append_swarm_feed(l))

        def _on_done(summary: str, _merged: dict[str, Any] | None) -> None:
            self.root.after(0, lambda: self.swarm_consensus_var.set(summary))

        self.engine.broadcast_to_swarm(
            prompt=prompt,
            crowd_multiplier=mult,
            include_telemetry=bool(self.include_telem_var.get()),
            on_reply=_on_rep,
            on_complete=_on_done,
        )

    def _append_swarm_feed(self, line: str) -> None:
        self.swarm_feed_text.insert("1.0", line)

    def _on_apply_consensus_patch(self) -> None:
        patch = self.engine.broadcaster.merged_patch
        if not patch:
            self.swarm_consensus_var.set("No consensus JSON patch available yet.")
            return
        applied = self.engine.apply_patch_dict(patch, source="SwarmConsensus")
        self.swarm_consensus_var.set(f"Applied consensus patch: {applied}")

    def _tick_wrapper(self) -> None:
        if self._closing:
            return
        try:
            self._on_timer_tick()
        except Exception as exc:
            self.status_var.set(f"Tick error: {exc}")
        if not self._closing:
            self.root.after(self.tick_ms, self._tick_wrapper)

    def _on_timer_tick(self) -> None:
        # copilot_bridge belongs to self.engine
        self.engine.copilot_bridge.poll_clipboard_once(self.root)
        snap = self.engine.step()

        cliff_str = f"ETA={snap['cliff_eta']}t" if snap["cliff_eta"] is not None else "safe"
        p90_warn = " [P90_WARN]" if snap["p90_breach_warning"] else ""
        self.status_var.set(
            f"[{snap['workload']}] Regime={snap['regime']}->{snap['next_regime']}({cliff_str}) "
            f"Lock={snap['resonance_lock']:.2f} Shadow={snap['winning_shadow'].upper()}{p90_warn}"
        )

        self.summary_var.set(
            f"Out={snap['out_rate']:.1f}/s (inst={snap['inst_out_rate']:.0f}/s, in_inst={snap['inst_in_rate']:.0f}/s) | "
            f"Pipe={snap['pipe_used']}/{snap['pipe_cap']} | Drop={snap['drop_rate']:.1%} | "
            f"AvgLat={snap['avg_lat']:.1f}ms P95={snap['p95_lat']:.1f}ms | "
            f"Frame={snap['frame_time_ms']:.1f}ms Skew={snap['cpu_gpu_skew_ms']:.2f}ms | "
            f"CPU={snap['cpu_pct']:.0f}% GPU={snap['gpu_util_pct']:.0f}% | "
            f"Net={snap['net_rx_kbps']:.0f}KB/s RTT={snap['web_rtt_ms']:.0f}ms | "
            f"Beat={snap['max_beat_hz']:.1f}Hz Heals={snap['self_heal_count']} Leases={len(snap['active_leases'])}"
        )

        if snap["anomaly_active"]:
            self.anomaly_glyph_var.set(f"{snap['anomaly_glyph']} ALERT")
            self.anomaly_badge.config(fg="#fff59d", bg="#b71c1c")
            self.anomaly_detail_var.set(f"{snap['anomaly_reason']} (#{snap['anomaly_total']})")
        else:
            self.anomaly_glyph_var.set("• OK")
            self.anomaly_badge.config(fg="#a5d6a7", bg="#1b5e20")
            self.anomaly_detail_var.set(f"Normal (#{snap['anomaly_total']})")

        if self.engine.ai.pending_proposals:
            top = self.engine.ai.pending_proposals[0]
            self.proposal_var.set(f"Proposal #{top.proposal_id}: {top.setting_name} -> {top.proposed_value} [{top.verdict}] {top.reason}")
        else:
            self.proposal_var.set("No pending proposals.")

        self.freq_text.delete("1.0", tk.END)
        for name, st in self.engine.freq_bank.streams.items():
            self.freq_text.insert(
                tk.END,
                f"{name:22s} | Sys={st.sys_freq_hz:6.1f}Hz AI={st.ai_freq_hz:6.1f}Hz Blend={st.blended_freq_hz:6.1f}Hz\n",
            )
        self.freq_text.insert(tk.END, "\n--- CHCR Shadow Universes ---\n")
        for sk, sv in self.engine.lookahead.shadow_results.items():
            mark = "★" if sk == self.engine.lookahead.winning_shadow else " "
            self.freq_text.insert(
                tk.END,
                f"{mark} {sv.name:18s} cal_u={sv.calibrated_utility:+.3f} (raw={sv.utility_score:+.3f}, mae={sv.calibration_mae:.2f}) "
                f"ft={sv.projected_frame_ms:.1f}ms fill={sv.projected_fill:.0%}\n",
            )

        self.egress_text.delete("1.0", tk.END)
        for rec in reversed(list(self.engine.egress.recent)[-18:]):
            self.egress_text.insert(tk.END, json.dumps(rec) + "\n")

        self.cot_text.delete("1.0", tk.END)
        for step_obj in self.engine.ai.reasoning_chain:
            self.cot_text.insert(tk.END, f"{step_obj.stage}: {step_obj.detail}\n\n")

        self.forecast_text.delete("1.0", tk.END)
        for fr in self.engine.lookahead.latest_forecasts:
            self.forecast_text.insert(
                tk.END,
                f"+{fr.horizon_step} step | pt={fr.predicted_frame_time_ms:.1f}ms/{fr.predicted_pipe_fill:.0%} | "
                f"p50={fr.ft_p50_ms:.1f}ms/{fr.fill_p50:.0%} | p90={fr.ft_p90_ms:.1f}ms/{fr.fill_p90:.0%} | "
                f"conf={fr.confidence:.0%}\n  {fr.injected_hint}\n",
            )
        self.forecast_text.insert(
            tk.END,
            f"\nCPFR Crystal: beat_max={self.engine.cpfr.max_beat_hz:.1f}Hz "
            f"eta={self.engine.cpfr.collision_in_steps} risk={self.engine.cpfr.collision_risk:.2f} "
            f"lucid_cycles={self.engine.cpfr.lucid_replay_cycles}\n{self.engine.cpfr.last_lucid_note}\n",
        )

        mat_lines = [
            f"B{b}:[" + ",".join(f"{self.engine.ai.band_regime_matrix[b][r]:.2f}" for r in range(len(REGIMES))) + "]"
            for b in range(NUM_BANDS)
        ]
        self.matrix_var.set("Band x Regime Matrix: " + "  ".join(mat_lines))

    def _on_close(self) -> None:
        self._closing = True
        self.engine.stop()
        try:
            self.root.destroy()
        except Exception:
            pass


def main() -> None:
    engine = build_engine()
    root = tk.Tk()
    UnifiedTestBenchGUI(root, engine, tick_ms=200)
    root.mainloop()


if __name__ == "__main__":
    main()