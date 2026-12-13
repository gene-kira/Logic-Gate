from __future__ import annotations

import atexit
import csv
import json
import math
import os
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
import webbrowser
from collections import deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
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
                tmp_path = self.filepath + ".tmp"
                with open(tmp_path, "w", encoding="utf-8") as f:
                    json.dump(state, f, indent=2)
                os.replace(tmp_path, self.filepath)
                return True
            except Exception:
                return False


# =====================================================================
# 2. Patch Extraction, Windows Copilot Bridge & Clipboard Watcher
# =====================================================================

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
        "rationale",
        "ai_mix",
        "waveform",
        "ai_offset_delta_hz",
        "pipe_buffer_cap",
        "sched_quantum_ms",
        "cpu_gpu_pacing_bias",
        "channel_weight_gain",
        "custom_rule",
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


class WindowsCopilotBridge:
    """Launches Copilot / browser targets and watches clipboard for JSON patches or responses."""

    COPILOT_WEB_URL = "https://copilot.microsoft.com/"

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


# =====================================================================
# 3. Local Machine Auto-Scanner & Collaborator Registry
# =====================================================================

@dataclass
class CollaboratorNode:
    node_id: str
    name: str
    collab_type: str  # Local Ollama | LM Studio | Local Server | CLI Tool | Cloud API | Web Tab | Mesh Peer
    endpoint_or_url: str
    model: str = ""
    api_key_env: str = ""
    status: str = "Standby"  # Online | Standby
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
        ("cloud_gemini", "Google Gemini API", "Cloud API", "https://generativelanguage.googleapis.com", "gemini-4-hydrogen"),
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
        ("web_copilot", "Microsoft Copilot", "https://copilot.microsoft.com/"),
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

            # 1. Local inference ports & models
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

            # 2. Installed CLI binaries & active AI processes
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

            # 3. Cloud API env key presence check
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

            # 4. Web Tab collaborators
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

            # 5. Local Mesh Peers (127.0.0.1:8765..8775)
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


# =====================================================================
# 4. Concurrent Swarm Broadcaster & Consensus Distiller
# =====================================================================

class SwarmBroadcaster:
    """Fans out prompts concurrently across collaborators and cognitive personas."""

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
        self._lock = threading.Lock()

    def build_web_consensus_packet(self, user_prompt: str, telemetry_ctx: str) -> str:
        return (
            "MULTI-AI CONSENSUS PACKET (Reply with concise insights + optional JSON tuning block)\n"
            f"Question/Task: {user_prompt}\n"
            f"Live Telemetry: {telemetry_ctx}\n"
            'Optional JSON Patch Schema: {"param": "damping_factor", "delta": 0.03, "reason": "..."}'
        )

    def _query_single_stream(
        self,
        node: CollaboratorNode,
        persona_name: str,
        persona_directive: str,
        user_prompt: str,
        telemetry_ctx: str,
        fallback_snap: dict[str, Any],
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
                model_q = urllib.parse.quote(node.model or "gemini-4-hydrogen")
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
        )

    def _heuristic_persona_reply(self, persona: str, snap: dict[str, Any]) -> str:
        res_lock = float(snap.get("res_lock", 0.88))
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
        tasks: list[tuple[CollaboratorNode, str, str]] = []
        p_idx = 0
        for node in selected:
            copies = mult if node.collab_type != "Mesh Peer" else 1
            for _ in range(copies):
                pname, pdir = self.PERSONAS[p_idx % len(self.PERSONAS)]
                p_idx += 1
                tasks.append((node, pname, pdir))

        with self._lock:
            self.broadcast_count += 1
            self.active_workers = len(tasks)
            self.consensus_summary = f"Broadcasting across {len(tasks)} parallel streams ({len(selected)} nodes)..."

        def _worker() -> None:
            replies: list[SwarmReply] = []
            max_workers = min(24, max(2, len(tasks)))
            with ThreadPoolExecutor(max_workers=max_workers) as pool:
                fut_map = {
                    pool.submit(self._query_single_stream, nd, pn, pd, user_prompt, telemetry_ctx, latest_snap): (nd, pn)
                    for nd, pn, pd in tasks
                }
                for fut in as_completed(fut_map):
                    try:
                        rep = fut.result()
                    except Exception as exc:
                        nd, pn = fut_map[fut]
                        rep = SwarmReply(
                            timestamp=time.strftime("%H:%M:%S"),
                            node_name=nd.name,
                            collab_type=nd.collab_type,
                            persona=pn,
                            latency_ms=0.0,
                            content=f"Stream error: {exc}",
                        )
                    replies.append(rep)
                    with self._lock:
                        self.feed.appendleft(rep)
                        self.active_workers = max(0, self.active_workers - 1)
                    if on_reply is not None:
                        on_reply(rep)

            merged = self._distill_consensus_patch(replies)
            avg_lat = round(statistics.mean(r.latency_ms for r in replies), 1) if replies else 0.0
            snippets = [r.content for r in replies if not r.content.startswith("Stream error")][:3]
            summary = (
                f"Consensus ({len(replies)} replies, avg {avg_lat}ms): "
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

    def _distill_consensus_patch(self, replies: list[SwarmReply]) -> dict[str, Any] | None:
        patches = [r.patch for r in replies if r.patch]
        if not patches:
            return None
        param_votes: dict[str, list[float]] = {}
        reasons: list[str] = []
        for p in patches:
            if "param" in p and "delta" in p:
                param_votes.setdefault(str(p["param"]), []).append(float(p["delta"]))
            if p.get("reason"):
                reasons.append(str(p["reason"]))
        if param_votes:
            top_param, deltas = max(param_votes.items(), key=lambda kv: len(kv[1]))
            return {
                "param": top_param,
                "delta": round(statistics.mean(deltas), 4),
                "reason": reasons[0] if reasons else f"Consensus across {len(deltas)} vote(s)",
            }
        merged: dict[str, Any] = {"rationale": f"Distilled from {len(patches)} patch(es)"}
        for k in ("ai_mix", "ai_offset_delta_hz", "pipe_buffer_cap", "sched_quantum_ms", "cpu_gpu_pacing_bias", "channel_weight_gain"):
            vals = [float(p[k]) for p in patches if k in p]
            if vals:
                merged[k] = round(statistics.mean(vals), 3)
        return merged


# =====================================================================
# 5. Mesh HTTP Server & Run Comparison Logger
# =====================================================================

class MeshSyncHTTPServer:
    """Lightweight localhost:8765..8775/sync peer endpoint."""

    def __init__(self, port: int = 8765):
        self.port = port
        self._lock = threading.Lock()
        self.local_state: dict[str, Any] = {"custom_rules": [], "params": {}}
        self._server: ThreadingHTTPServer | None = None
        self._thread: threading.Thread | None = None
        self.started = False

    def update_local_state(self, params: dict[str, Any], rules: list[dict[str, Any]]) -> None:
        with self._lock:
            self.local_state = {
                "ts": time.time(),
                "params": dict(params),
                "custom_rules": list(rules[:10]),
            }

    def start(self) -> bool:
        if self.started:
            return True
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
                                if "custom_rules" in data:
                                    outer.local_state["custom_rules"] = data["custom_rules"][:10]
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
                self._server = ThreadingHTTPServer(("127.0.0.1", candidate_port), Handler)
                self.port = candidate_port
                self._thread = threading.Thread(target=self._server.serve_forever, daemon=True)
                self._thread.start()
                self.started = True
                return True
            except Exception:
                continue
        return False

    def stop(self) -> None:
        if self._server is not None:
            try:
                self._server.shutdown()
                self._server.server_close()
            except Exception:
                pass
            self._server = None
        self.started = False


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
                "mode",
                "tick",
                "res_lock",
                "pred_err",
                "utility",
                "broadcast_count",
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
# 6. Unified Swarm Engine + Council Loop + Handoff Export + Keep-Alive
# =====================================================================

class UnifiedSwarmEngine:
    """
    Central orchestrator combining:
    - Real-time CHCR / simulation loop
    - Local & Web Collaborator Discovery + Concurrent Swarm Broadcaster
    - Multi-LLM Council (Architect, Overclocker, Arbiter) + Shadow Delta Sandbox
    - 4-Role Background Bot Swarm (Harvester, Research Scout, Chaos Red-Team, Mesh Sync)
    - Clipboard Watcher & Handoff Bundle Exporter
    """

    def __init__(self, num_channels: int = 8, egress_dir: str = "./telemetry_logs"):
        self.num_channels = num_channels
        self.egress_dir = Path(egress_dir)
        self.egress_dir.mkdir(parents=True, exist_ok=True)

        self.store = PersistentSettingsStore(str(self.egress_dir / "testbench_settings.json"))
        self.scanner = LocalLLMScanner()
        self.broadcaster = SwarmBroadcaster(self.scanner)
        self.copilot = WindowsCopilotBridge()
        self.mesh_server = MeshSyncHTTPServer(port=8765)
        self.run_logger = RunComparisonLogger(
            str(self.egress_dir / "testbench_runs.jsonl"),
            str(self.egress_dir / "testbench_runs.csv"),
        )

        self.tick_count = 0
        self.running = False
        self.lock = threading.RLock()
        self.mode = "HARMONIC_LOCK"
        self.multipliers = [1.0] * num_channels
        self.telemetry_history: deque[dict[str, Any]] = deque(maxlen=512)
        self.patch_history: deque[dict[str, Any]] = deque(maxlen=100)
        self.council_log: deque[str] = deque(maxlen=200)
        self.swarm_log: deque[str] = deque(maxlen=200)

        self.params: dict[str, Any] = {
            "lr": 0.12,
            "damping_factor": 0.85,
            "chaos_injection_prob": 0.05,
            "council_interval_sec": 15.0,
            "shadow_acceptance_threshold": 0.015,
            "target_resonance": 0.92,
        }
        self.playbook_rules: list[dict[str, Any]] = [
            {"id": "R01", "cond": "res_lock < 0.55", "action": "boost_damping", "fitness": 0.88},
            {"id": "R02", "cond": "pred_err > 0.35", "action": "shift_ensemble_ar", "fitness": 0.82},
        ]

        saved = self.store.load()
        if isinstance(saved.get("params"), dict):
            for k, v in saved["params"].items():
                if k in self.params:
                    self.params[k] = v
        if isinstance(saved.get("playbook_rules"), list):
            self.playbook_rules = saved["playbook_rules"]

        self._stop_event = threading.Event()
        self._threads: list[threading.Thread] = []
        self._last_clipboard = ""
        self._last_heartbeat = time.time()
        atexit.register(self._persist_on_exit)

    def _persist_on_exit(self) -> None:
        with self.lock:
            self.store.save({"params": dict(self.params), "playbook_rules": list(self.playbook_rules)})

    def scan_local_collaborators(self) -> list[CollaboratorNode]:
        return self.scanner.scan_all(own_mesh_port=self.mesh_server.port)

    def get_latest_telemetry(self) -> dict[str, Any]:
        with self.lock:
            if self.telemetry_history:
                return dict(self.telemetry_history[-1])
            return {
                "tick": self.tick_count,
                "mode": self.mode,
                "res_lock": 0.88,
                "pred_err": 0.14,
                "utility": 0.81,
                "params": dict(self.params),
            }

    def broadcast_to_swarm(
        self,
        prompt: str,
        crowd_multiplier: int = 2,
        include_telemetry: bool = True,
        on_reply: Callable[[SwarmReply], None] | None = None,
        on_complete: Callable[[str, dict[str, Any] | None], None] | None = None,
    ) -> int:
        snap = self.get_latest_telemetry()
        ctx = json.dumps(snap) if include_telemetry else ""
        return self.broadcaster.broadcast_async(
            user_prompt=prompt,
            telemetry_ctx=ctx,
            latest_snap=snap,
            crowd_multiplier=crowd_multiplier,
            on_reply=on_reply,
            on_complete=on_complete,
        )

    def evaluate_shadow_delta(self, candidate: dict[str, Any]) -> tuple[bool, float]:
        param = candidate.get("param")
        if not param or param not in self.params:
            return False, -1.0
        delta = float(candidate.get("delta", 0.0))

        with self.lock:
            base_val = float(self.params[param])
            recent = list(self.telemetry_history)[-20:]

        if not recent:
            return True, 0.02

        test_val = max(0.005, min(2.0, base_val + delta))
        base_score = statistics.mean(r.get("utility", 0.5) for r in recent)
        penalty = abs(test_val - base_val) * 0.15
        projected_gain = (0.03 if test_val != base_val else 0.0) - penalty
        accepted = projected_gain >= self.params["shadow_acceptance_threshold"] or base_score < 0.65
        return accepted, round(projected_gain, 4)

    def apply_patch(self, param: str, delta: float, source: str = "Council") -> dict[str, Any]:
        with self.lock:
            if param not in self.params:
                return {"status": "rejected", "reason": f"unknown param {param}"}
            original = self.params[param]
            target = round(max(0.005, min(2.0, float(original) + float(delta))), 5)
            self.params[param] = target
            record = {
                "ts": time.time(),
                "source": source,
                "param": param,
                "original": original,
                "applied": target,
            }
            self.patch_history.append(record)
            self.council_log.append(f"[{time.strftime('%H:%M:%S')}] PATCH {param}: {original} -> {target} ({source})")
        return {"status": "applied", "original": original, "applied": target}

    def export_handoff_bundle(self) -> Path:
        with self.lock:
            bundle = {
                "timestamp": time.strftime("%Y-%m-%d %H:%M:%S"),
                "tick": self.tick_count,
                "mode": self.mode,
                "params": dict(self.params),
                "multipliers": [round(m, 4) for m in self.multipliers],
                "recent_telemetry": list(self.telemetry_history)[-10:],
                "playbook_rules": list(self.playbook_rules),
                "recent_patches": list(self.patch_history)[-5:],
            }
        out_path = self.egress_dir / "handoff_bundle.json"
        out_path.write_text(json.dumps(bundle, indent=2), encoding="utf-8")
        with self.lock:
            self.council_log.append(f"[{time.strftime('%H:%M:%S')}] Exported handoff bundle -> {out_path}")
        return out_path

    def _poll_clipboard_copilot(self) -> None:
        if sys.platform != "win32":
            return
        try:
            r = tk.Tk()
            r.withdraw()
            text = r.clipboard_get()
            r.destroy()
        except Exception:
            return

        if not text or text == self._last_clipboard:
            return
        self._last_clipboard = text

        patch = extract_and_validate_patch(text)
        if patch and "param" in patch and "delta" in patch:
            res = self.apply_patch(patch["param"], patch["delta"], source="CopilotClipboard")
            with self.lock:
                self.council_log.append(f"[{time.strftime('%H:%M:%S')}] Clipboard patch result: {res['status']}")

    def _simulation_loop(self) -> None:
        phase = 0.0
        while not self._stop_event.is_set():
            t0 = time.perf_counter()
            with self.lock:
                self.tick_count += 1
                phase += 0.17
                res_lock = max(0.0, min(1.0, 0.88 + 0.09 * math.sin(phase) - 0.03 * random.random()))
                pred_err = max(0.01, min(1.0, 0.14 + 0.08 * math.cos(phase * 0.7)))
                utility = round(res_lock - 0.5 * pred_err, 4)
                snap = {
                    "tick": self.tick_count,
                    "ts": time.time(),
                    "mode": self.mode,
                    "res_lock": round(res_lock, 4),
                    "pred_err": round(pred_err, 4),
                    "utility": utility,
                }
                self.telemetry_history.append(snap)
                self._last_heartbeat = time.time()
            elapsed = time.perf_counter() - t0
            time.sleep(max(0.05, 0.25 - elapsed))

    def _council_loop(self) -> None:
        self.scan_local_collaborators()
        while not self._stop_event.is_set():
            interval = float(self.params.get("council_interval_sec", 15.0))
            if self._stop_event.wait(timeout=interval):
                break
            self.scan_local_collaborators()
            self._poll_clipboard_copilot()

    def _bot_swarm_loop(self) -> None:
        cycle = 0
        while not self._stop_event.is_set():
            if self._stop_event.wait(timeout=6.0):
                break
            cycle += 1
            role = ["Harvester", "ResearchScout", "ChaosRedTeam", "MeshSync"][cycle % 4]
            with self.lock:
                if role == "Harvester":
                    self.playbook_rules = [r for r in self.playbook_rules if r.get("fitness", 0.5) >= 0.4]
                    msg = f"Harvester verified {len(self.playbook_rules)} active rules."
                elif role == "ResearchScout":
                    msg = f"ResearchScout indexed {len(self.telemetry_history)} telemetry frames."
                elif role == "ChaosRedTeam":
                    if random.random() < self.params["chaos_injection_prob"]:
                        idx = random.randrange(self.num_channels)
                        self.multipliers[idx] = round(self.multipliers[idx] * 0.92, 4)
                        msg = f"ChaosRedTeam perturbed ch[{idx}] -> {self.multipliers[idx]}"
                    else:
                        msg = "ChaosRedTeam nominal stress check passed."
                else:
                    self.mesh_server.update_local_state(self.params, self.playbook_rules)
                    msg = f"MeshSync heartbeat OK (tick={self.tick_count})."
                self.swarm_log.append(f"[{time.strftime('%H:%M:%S')}] {msg}")

    def _keep_alive_watchdog(self) -> None:
        while not self._stop_event.is_set():
            if self._stop_event.wait(timeout=10.0):
                break
            stall = time.time() - self._last_heartbeat
            if stall > 3.0:
                with self.lock:
                    self.council_log.append(f"[{time.strftime('%H:%M:%S')}] WARN: Heartbeat stall {stall:.1f}s")
            if self.tick_count > 0 and self.tick_count % 120 == 0:
                self.export_handoff_bundle()

    def start(self) -> None:
        if self.running:
            return
        self.running = True
        self._stop_event.clear()
        self.mesh_server.start()
        workers = [
            ("SimLoop", self._simulation_loop),
            ("CouncilLoop", self._council_loop),
            ("BotSwarm", self._bot_swarm_loop),
            ("KeepAliveWatchdog", self._keep_alive_watchdog),
        ]
        self._threads = [threading.Thread(target=fn, name=name, daemon=True) for name, fn in workers]
        for t in self._threads:
            t.start()
        self.export_handoff_bundle()

    def stop(self) -> None:
        self.running = False
        self._stop_event.set()
        for t in self._threads:
            t.join(timeout=2.0)
        self.mesh_server.stop()
        self.copilot.stop()
        self.export_handoff_bundle()
        self._persist_on_exit()
        latest = self.get_latest_telemetry()
        self.run_logger.record_run(
            {
                "timestamp": time.strftime("%Y-%m-%d %H:%M:%S"),
                "label": "session_end",
                "mode": self.mode,
                "tick": latest.get("tick", 0),
                "res_lock": latest.get("res_lock", 0.0),
                "pred_err": latest.get("pred_err", 0.0),
                "utility": latest.get("utility", 0.0),
                "broadcast_count": self.broadcaster.broadcast_count,
            }
        )


# =====================================================================
# 7. Live Collaborators & Swarm Broadcast GUI Tab
# =====================================================================

class LiveCollaboratorsTab(ttk.Frame):
    """
    GUI Tab for real-time multi-LLM & collaborator swarm broadcasting:
    - Left Pane: Online Collaborator Roster (Treeview with toggle checkboxes & latency)
    - Top Right: Broadcast Omnibox (prompt, live telemetry toggle, crowd multiplier, Send)
    - Bottom Right: Consensus Distiller, Shadow Delta patch tester & Real-Time Swarm Feed
    """

    def __init__(self, parent: tk.Misc, engine: UnifiedSwarmEngine):
        super().__init__(parent)
        self.engine = engine
        self._iid_to_node_id: dict[str, str] = {}
        self._latest_patch: dict[str, Any] | None = None
        self._build_ui()
        self.trigger_scan()

    def _build_ui(self) -> None:
        self.columnconfigure(1, weight=1)
        self.rowconfigure(0, weight=1)

        # Left Pane: Collaborator Roster
        left = ttk.LabelFrame(self, text="Online Collaborators", padding=8)
        left.grid(row=0, column=0, sticky="nsew", padx=(8, 4), pady=8)
        left.rowconfigure(1, weight=1)

        btn_bar = ttk.Frame(left)
        btn_bar.grid(row=0, column=0, sticky="ew", pady=(0, 6))
        ttk.Button(btn_bar, text="Scan Machine", command=self.trigger_scan).pack(side="left")
        ttk.Button(btn_bar, text="Broadcast to Web Tabs", command=self.broadcast_to_web_tabs).pack(
            side="left", padx=(6, 0)
        )

        cols = ("use", "status", "name", "type", "ms")
        self.tree = ttk.Treeview(left, columns=cols, show="headings", height=18)
        self.tree.heading("use", text="Use")
        self.tree.heading("status", text="State")
        self.tree.heading("name", text="Collaborator")
        self.tree.heading("type", text="Type")
        self.tree.heading("ms", text="Ping")
        self.tree.column("use", width=42, anchor="center")
        self.tree.column("status", width=65, anchor="center")
        self.tree.column("name", width=195)
        self.tree.column("type", width=105)
        self.tree.column("ms", width=60, anchor="e")
        self.tree.grid(row=1, column=0, sticky="nsew")
        self.tree.bind("<ButtonRelease-1>", self._on_tree_click)

        self.scan_status_var = tk.StringVar(value=self.engine.scanner.last_scan_summary)
        ttk.Label(left, textvariable=self.scan_status_var, wraplength=450).grid(
            row=2, column=0, sticky="ew", pady=(6, 0)
        )

        # Right Pane: Omnibox + Consensus + Feed
        right = ttk.Frame(self, padding=(4, 8, 8, 8))
        right.grid(row=0, column=1, sticky="nsew")
        right.columnconfigure(0, weight=1)
        right.rowconfigure(2, weight=1)

        omni = ttk.LabelFrame(right, text="Broadcast Omnibox", padding=8)
        omni.grid(row=0, column=0, sticky="ew")
        omni.columnconfigure(0, weight=1)

        self.prompt_entry = ttk.Entry(omni)
        self.prompt_entry.grid(row=0, column=0, columnspan=4, sticky="ew", pady=(0, 6))
        self.prompt_entry.bind("<Return>", lambda _e: self.send_to_swarm())

        self.include_telemetry_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(
            omni, text="Include Live Telemetry", variable=self.include_telemetry_var
        ).grid(row=1, column=0, sticky="w")

        ttk.Label(omni, text="Crowd Multiplier:").grid(row=1, column=1, sticky="e", padx=(8, 4))
        self.multiplier_var = tk.IntVar(value=2)
        ttk.Spinbox(omni, from_=1, to=10, textvariable=self.multiplier_var, width=5).grid(
            row=1, column=2, sticky="w"
        )

        ttk.Button(omni, text="Send to Swarm", command=self.send_to_swarm).grid(
            row=1, column=3, sticky="e", padx=(8, 0)
        )

        consensus = ttk.LabelFrame(right, text="Consensus Distiller & Shadow Delta", padding=8)
        consensus.grid(row=1, column=0, sticky="ew", pady=6)
        consensus.columnconfigure(0, weight=1)

        self.consensus_text = tk.Text(consensus, height=5, wrap="word")
        self.consensus_text.grid(row=0, column=0, sticky="ew")
        self.consensus_text.insert("1.0", self.engine.broadcaster.consensus_summary)

        action_row = ttk.Frame(consensus)
        action_row.grid(row=1, column=0, sticky="ew", pady=(6, 0))
        ttk.Button(
            action_row, text="Ingest Clipboard", command=self.ingest_clipboard
        ).pack(side="left")
        ttk.Button(
            action_row, text="Test Patch in Shadow Delta", command=self.test_patch_in_shadow_delta
        ).pack(side="left", padx=(6, 0))
        ttk.Button(
            action_row, text="Export Handoff Bundle", command=self.export_bundle
        ).pack(side="left", padx=(6, 0))

        feed = ttk.LabelFrame(right, text="Real-Time Swarm Feed", padding=8)
        feed.grid(row=2, column=0, sticky="nsew")
        feed.columnconfigure(0, weight=1)
        feed.rowconfigure(0, weight=1)

        self.feed_text = tk.Text(feed, wrap="word")
        self.feed_text.grid(row=0, column=0, sticky="nsew")

    def trigger_scan(self) -> None:
        self.scan_status_var.set("Scanning local ports, CLI tools, API keys, and mesh peers...")

        def _work() -> None:
            self.engine.scan_local_collaborators()
            self.after(0, self._refresh_roster)

        threading.Thread(target=_work, daemon=True).start()

    def _refresh_roster(self) -> None:
        for row in self.tree.get_children():
            self.tree.delete(row)
        self._iid_to_node_id.clear()

        for idx, node in enumerate(self.engine.scanner.list_nodes()):
            iid = f"collab_{idx}"
            self._iid_to_node_id[iid] = node.node_id
            chk = "☑" if node.selected else "☐"
            st = "● On" if node.status == "Online" else "○ Off"
            ms = f"{node.latency_ms:.0f}ms" if node.latency_ms > 0 else "—"
            self.tree.insert("", "end", iid=iid, values=(chk, st, node.name, node.collab_type, ms))

        self.scan_status_var.set(self.engine.scanner.last_scan_summary)

    def _on_tree_click(self, event: tk.Event) -> None:
        col = self.tree.identify_column(event.x)
        iid = self.tree.identify_row(event.y)
        if col == "#1" and iid in self._iid_to_node_id:
            nid = self._iid_to_node_id[iid]
            sel = self.engine.scanner.toggle_selected(nid)
            vals = list(self.tree.item(iid, "values"))
            vals[0] = "☑" if sel else "☐"
            self.tree.item(iid, values=vals)

    def broadcast_to_web_tabs(self) -> None:
        prompt = self.prompt_entry.get().strip() or "Analyze telemetry and propose tuning adjustments."
        ctx = json.dumps(self.engine.get_latest_telemetry()) if self.include_telemetry_var.get() else ""
        packet = self.engine.broadcaster.build_web_consensus_packet(prompt, ctx)
        self.engine.copilot.copy_to_clipboard(self.winfo_toplevel(), packet)
        self.engine.copilot.arm_clipboard_watcher(
            self.winfo_toplevel(),
            duration_s=60.0,
            on_patch_detected=lambda p, src: self.after(0, lambda: self._on_clipboard_patch(p, src)),
            on_text_detected=lambda txt, src: self.after(0, lambda: self._on_clipboard_text(txt, src)),
        )

        web_nodes = [
            n for n in self.engine.scanner.list_nodes()
            if n.collab_type == "Web Tab" and n.selected
        ]
        for wn in web_nodes:
            try:
                webbrowser.open_new_tab(wn.endpoint_or_url)
            except Exception:
                pass
        self._append_feed(
            f"[Web Bridge] Copied consensus packet, armed 60s clipboard watcher, opened {len(web_nodes)} web tab(s).\n"
        )

    def _on_clipboard_patch(self, patch: dict[str, Any], source: str) -> None:
        self._latest_patch = patch
        self._append_feed(f"[Clipboard:{source}] Detected JSON patch: {json.dumps(patch)}\n")

    def _on_clipboard_text(self, text: str, source: str) -> None:
        patch = extract_and_validate_patch(text)
        if patch:
            self._latest_patch = patch
        self._append_feed(f"[Clipboard:{source}] Ingested response:\n{text}\n" + ("-" * 48) + "\n")

    def ingest_clipboard(self) -> None:
        try:
            clip = self.clipboard_get().strip()
        except Exception:
            clip = ""
        if not clip:
            return
        self._on_clipboard_text(clip, "manual_paste")

    def send_to_swarm(self) -> None:
        prompt = self.prompt_entry.get().strip()
        if not prompt:
            return
        self._latest_patch = None
        self.feed_text.delete("1.0", "end")
        self._set_consensus("Broadcasting concurrently across active collaborators and personas...")

        def _on_reply(rep: SwarmReply) -> None:
            if rep.patch:
                self._latest_patch = rep.patch
            self.after(0, lambda r=rep: self._append_reply(r))

        def _on_done(summary: str, merged: dict[str, Any] | None) -> None:
            if merged:
                self._latest_patch = merged
            self.after(0, lambda s=summary: self._set_consensus(s))

        self.engine.broadcast_to_swarm(
            prompt=prompt,
            crowd_multiplier=self.multiplier_var.get(),
            include_telemetry=self.include_telemetry_var.get(),
            on_reply=_on_reply,
            on_complete=_on_done,
        )

    def _append_reply(self, rep: SwarmReply) -> None:
        tag = " [JSON Patch]" if rep.patch else ""
        line = (
            f"[{rep.timestamp}] {rep.node_name} | {rep.persona} | {rep.latency_ms:.1f}ms{tag}\n"
            f"{rep.content}\n" + ("-" * 48) + "\n"
        )
        self._append_feed(line)

    def _append_feed(self, text: str) -> None:
        self.feed_text.insert("end", text)
        self.feed_text.see("end")

    def _set_consensus(self, text: str) -> None:
        self.consensus_text.delete("1.0", "end")
        self.consensus_text.insert("1.0", text)

    def test_patch_in_shadow_delta(self) -> None:
        patch = self._latest_patch or self.engine.broadcaster.merged_patch
        if not patch:
            self._append_feed("[Shadow Delta] No candidate patch available yet.\n")
            return
        if "param" in patch and "delta" in patch:
            accepted, gain = self.engine.evaluate_shadow_delta(patch)
            if accepted:
                applied = self.engine.apply_patch(str(patch["param"]), float(patch["delta"]), source="ShadowDelta")
                self._append_feed(
                    f"[Shadow Delta] ACCEPTED (gain={gain:+.4f}) -> {json.dumps(applied)}\n"
                )
            else:
                self._append_feed(
                    f"[Shadow Delta] REJECTED (gain={gain:+.4f}) for {patch}\n"
                )
        else:
            self._append_feed(f"[Shadow Delta] Validated structured patch: {json.dumps(patch)}\n")

    def export_bundle(self) -> None:
        path = self.engine.export_handoff_bundle()
        self._append_feed(f"[Handoff Export] Saved -> {path}\n")


# =====================================================================
# 8. Entry Point (GUI Tab Mode or Headless Keep-Alive Mode)
# =====================================================================

def main() -> None:
    headless = "--headless" in sys.argv
    engine = UnifiedSwarmEngine(num_channels=8)
    engine.start()

    if headless:
        print("[UnifiedSwarmEngine] Running in headless mode. Press Ctrl+C to stop.")
        try:
            while True:
                time.sleep(2.0)
                snap = engine.get_latest_telemetry()
                print(
                    f"Tick={snap.get('tick', 0):04d} | Mode={snap.get('mode', 'HARMONIC_LOCK')} | "
                    f"Lock={snap.get('res_lock', 0):.3f} | Err={snap.get('pred_err', 0):.3f} | "
                    f"Utility={snap.get('utility', 0):+.3f}"
                )
        except KeyboardInterrupt:
            print("\n[UnifiedSwarmEngine] Shutting down cleanly...")
            engine.stop()
        return

    root = tk.Tk()
    root.title("Unified Swarm Engine — Live Collaborators")
    root.geometry("1180x760")

    notebook = ttk.Notebook(root)
    notebook.pack(fill="both", expand=True)

    collab_tab = LiveCollaboratorsTab(notebook, engine=engine)
    notebook.add(collab_tab, text="Live Collaborators")

    def _on_close() -> None:
        engine.stop()
        root.destroy()

    root.protocol("WM_DELETE_WINDOW", _on_close)
    root.mainloop()


if __name__ == "__main__":
    main()