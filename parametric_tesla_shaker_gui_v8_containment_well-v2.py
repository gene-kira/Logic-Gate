"""
Dynamic N-Ring Offset AC/DC Capacitive Parametric Shaker & Gravitational Telemetry Test Bench (v7)
Upgrades:
  - 2-Column / 2-Row Left Control Panel Layout: Reorganized the left-side controls into a compact
    two-column split so all ring/cap managers, per-ring AC/DC power sliders, AC eddy-current
    containment well controls, presets, global drive/gravity sliders, and telemetry fit cleanly
    without clipping on standard displays.
  - Per-Ring AC & DC Power Controls: Every ring tracks its own ac_power_w[i] and dc_power_w[i]
    power budgets (Watts), preserved when adding/removing rings or toggling AC/DC mode.
  - Interactive Per-Ring Power Inspector in GUI: Select any ring in the telemetry table to adjust
    its AC Power (W) and DC Power (W) with sliders, toggle its mode between AC and DC, or broadcast
    the selected ring's power to all AC/DC rings.
  - AC Eddy-Current Containment Well: Lumped-parameter centering stiffness and damping model
    with EDDY_AL, FE_DC, and NEUTRAL modes, wall-hit tracking, and live pebble force/position overlay.
  - Power-Coupled Electromechanical & Thermal Solver: Effective AC/DC drive amplitudes scale with
    per-ring power budgets, feeding back into mutual inductance currents, capacitor charging,
    eddy braking, Joule heating, and GR stress-energy gravitational telemetry.
  - Dynamic Ring Manager (1-40 rings), Dynamic Capacitor Bank Manager, Live 2D Gravitational
    Pull Vector Field, Multi-Channel Oscilloscope, and CSV/JSON export.

Dependencies: Python 3.9+ (standard library tkinter, math, json, csv;
optional numpy for accelerated matrix math with automatic pure-Python fallback).
"""

import csv
import json
import math
import tkinter as tk
from tkinter import filedialog, messagebox, ttk

try:
    import numpy as np
    HAS_NUMPY = True
except ImportError:
    HAS_NUMPY = False


G_NEWTON = 6.67430e-11       # m^3 / (kg * s^2)
G_EARTH = 9.80665            # Standard Earth surface gravity (m/s^2, downward +Y in canvas)
C_LIGHT = 299792458.0        # m/s
BASE_AC_POWER_W = 120.0      # Reference AC power for 1.0x voltage scaling
BASE_DC_POWER_W = 48.0       # Reference DC power for 1.0x voltage scaling


class DynamicRingPhysicsEngine:
    """Coupled N-ring electromechanical, parametric RLC & gravitational telemetry solver."""

    def __init__(self, num_ac=7, num_dc=3, default_caps=1):
        self.default_caps = default_caps
        self.reset_parameters()
        self._init_rings(num_ac, num_dc, default_caps)
        self.reset_state()

    def reset_parameters(self):
        # Global drive & geometry parameters
        self.ac_voltage = 120.0        # V peak baseline on AC rings
        self.ac_freq_hz = 60.0         # Hz drive frequency
        self.dc_voltage = 48.0         # V DC baseline on DC rings
        self.base_rpm = 180.0          # Base mechanical spin speed (RPM)
        self.eccentricity = 0.035      # Radial offset in meters (0.0 to 0.14 m)
        self.capacitance_uf = 25.0     # Capacitance per single capacitor unit (uF)
        self.eddy_damping = 0.08       # Lenz's law eddy-current drag coefficient
        self.coupling_gain = 0.65      # Base magnetic coupling scale (0.0 to 1.0)
        self.ambient_temp = 25.0       # Celsius
        self.cooling_coeff = 1.8       # W/K convective cooling per ring

        # Gravitational telemetry parameters
        self.probe_offset_x = 0.05     # Test mass probe X position relative to center (m)
        self.probe_offset_y = 0.00     # Test mass probe Y position relative to center (m)
        self.gravity_scale_exp = 0.0   # Log10 multiplier: 0.0 = 1x (Real), up to 14.0 (Sci-Fi)
        self.earth_gravity_enabled = True  # Include real Earth surface gravity (9.80665 m/s^2 downward)

        # AC eddy-current containment well (illustrative lumped-parameter model)
        self.well_enabled = True
        self.well_centering_stiffness = 18.0   # N/m, nominal at reference drive
        self.well_eddy_damping = 1.6           # N*s/m, nominal at reference drive
        self.pebble_mass_kg = 0.025            # kg
        self.pebble_mode = "EDDY_AL"           # EDDY_AL, FE_DC, NEUTRAL
        self.well_radius_m = 0.24
        self.pebble_x = 0.035
        self.pebble_y = -0.025
        self.pebble_vx = 0.0
        self.pebble_vy = 0.0
        self.pebble_status = "CONTAINED"
        self.well_force_x = 0.0
        self.well_force_y = 0.0
        self.well_force_N = 0.0
        self.well_potential_J = 0.0
        self.well_k_eff = 0.0
        self.well_c_eff = 0.0
        self.well_wall_hits = 0
        self._well_oscillation_timer = 0.0

    def _init_rings(self, num_ac, num_dc, default_caps=1):
        self.modes = ["AC"] * max(0, num_ac) + ["DC"] * max(0, num_dc)
        if not self.modes:
            self.modes = ["AC"]
        n = len(self.modes)
        self.cap_counts = [max(0, int(default_caps)) for _ in range(n)]
        self.ac_power_w = [BASE_AC_POWER_W if m == "AC" else 0.0 for m in self.modes]
        self.dc_power_w = [BASE_DC_POWER_W if m == "DC" else 0.0 for m in self.modes]
        self._rebuild_ring_geometry()

    def _rebuild_ring_geometry(self):
        """Recompute physical ring properties based on current ring count."""
        n = len(self.modes)
        self.num_rings = n
        self.radii = [0.12 + 0.04 * i for i in range(n)]
        if n > 10:
            step = 0.36 / max(1, n - 1)
            self.radii = [0.12 + step * i for i in range(n)]
        self.masses = [0.45 + 0.18 * i for i in range(n)]
        self.resistances = [0.35 + 0.05 * i for i in range(n)]
        self.self_inductances = [0.004 + 0.0012 * i for i in range(n)]
        self.thermal_caps = [350.0 + 90.0 * i for i in range(n)]
        self.axis_tilts = [i * (math.pi / max(1, n)) for i in range(n)]
        self.speed_ratios = [1.0 + 0.12 * ((i % 4) - 1.5) for i in range(n)]

    @property
    def num_ac_rings(self):
        return sum(1 for m in self.modes if m == "AC")

    @property
    def num_dc_rings(self):
        return sum(1 for m in self.modes if m == "DC")

    @property
    def total_caps(self):
        return sum(self.cap_counts)

    @property
    def total_ac_power_w(self):
        return sum(self.ac_power_w)

    @property
    def total_dc_power_w(self):
        return sum(self.dc_power_w)

    def set_ring_mode(self, idx, mode):
        if 0 <= idx < self.num_rings and mode in ("AC", "DC"):
            self.modes[idx] = mode
            if mode == "AC" and self.ac_power_w[idx] <= 0.0:
                self.ac_power_w[idx] = BASE_AC_POWER_W
            if mode == "DC" and self.dc_power_w[idx] <= 0.0:
                self.dc_power_w[idx] = BASE_DC_POWER_W

    def set_ring_power(self, idx, ac_w=None, dc_w=None):
        if 0 <= idx < self.num_rings:
            if ac_w is not None:
                self.ac_power_w[idx] = max(0.0, min(2500.0, float(ac_w)))
            if dc_w is not None:
                self.dc_power_w[idx] = max(0.0, min(2500.0, float(dc_w)))

    def apply_power_to_mode(self, mode, power_w):
        power_w = max(0.0, min(2500.0, float(power_w)))
        for i, m in enumerate(self.modes):
            if m == mode:
                if mode == "AC":
                    self.ac_power_w[i] = power_w
                else:
                    self.dc_power_w[i] = power_w

    def add_ring(self, mode="AC"):
        """Dynamically add an AC or DC ring and preserve existing ring states."""
        if self.num_rings >= 40:
            return False
        mode = "AC" if mode == "AC" else "DC"
        idx = self.num_ac_rings if mode == "AC" else self.num_rings

        self.modes.insert(idx, mode)
        self.cap_counts.insert(idx, max(0, int(self.default_caps)))
        self.ac_power_w.insert(idx, BASE_AC_POWER_W if mode == "AC" else 0.0)
        self.dc_power_w.insert(idx, BASE_DC_POWER_W if mode == "DC" else 0.0)
        self._rebuild_ring_geometry()

        n = self.num_rings
        base_omega = self.base_rpm * 2.0 * math.pi / 60.0
        self.theta.insert(idx, (idx * 2.0 * math.pi / n) % (2.0 * math.pi))
        self.omega.insert(idx, base_omega * self.speed_ratios[idx])
        self.current.insert(idx, 0.0)
        self.cap_charge.insert(idx, 0.0)
        self.cap_voltage.insert(idx, 0.0)
        self.temp.insert(idx, self.ambient_temp)
        self.torque_mag.insert(idx, 0.0)
        self.induced_emf.insert(idx, 0.0)
        self.ring_grav_pull.insert(idx, 0.0)

        self.prev_M = self._compute_mutual_inductance_matrix()
        self._compute_gravitational_field()
        return True

    def remove_ring(self, mode="AC"):
        """Dynamically remove the last ring of the given mode (minimum 1 ring total)."""
        if self.num_rings <= 1:
            return False
        candidates = [i for i, m in enumerate(self.modes) if m == mode]
        if not candidates:
            return False
        idx = candidates[-1]

        self.modes.pop(idx)
        self.cap_counts.pop(idx)
        self.ac_power_w.pop(idx)
        self.dc_power_w.pop(idx)
        self._rebuild_ring_geometry()

        self.theta.pop(idx)
        self.omega.pop(idx)
        self.current.pop(idx)
        self.cap_charge.pop(idx)
        self.cap_voltage.pop(idx)
        self.temp.pop(idx)
        self.torque_mag.pop(idx)
        self.induced_emf.pop(idx)
        self.ring_grav_pull.pop(idx)

        self.prev_M = self._compute_mutual_inductance_matrix()
        self._compute_gravitational_field()
        return True

    def adjust_all_caps(self, delta):
        """Add or subtract capacitors across every ring (min 0, max 20 per ring)."""
        for i in range(self.num_rings):
            self.adjust_ring_cap(i, delta)

    def adjust_ring_cap(self, idx, delta):
        """Add or subtract parallel capacitors on a single ring."""
        if 0 <= idx < self.num_rings:
            old_c = self.cap_counts[idx]
            new_c = max(0, min(20, old_c + int(delta)))
            self.cap_counts[idx] = new_c
            if new_c == 0:
                self.cap_charge[idx] = 0.0
                self.cap_voltage[idx] = 0.0
            elif old_c > 0 and new_c != old_c:
                self.cap_charge[idx] *= (new_c / old_c)
            self._compute_gravitational_field()

    def effective_cap_farads(self, i):
        """Effective capacitance C_i in Farads (0.0 if no capacitors attached)."""
        return max(0.0, self.cap_counts[i] * self.capacitance_uf * 1e-6)

    def reset_state(self):
        n = self.num_rings
        self.t = 0.0
        self.theta = [i * (2.0 * math.pi / n) for i in range(n)]
        self.omega = [
            (self.base_rpm * 2.0 * math.pi / 60.0) * self.speed_ratios[i]
            for i in range(n)
        ]
        self.current = [0.0] * n
        self.cap_charge = [0.0] * n
        self.cap_voltage = [0.0] * n
        self.temp = [self.ambient_temp] * n
        self.torque_mag = [0.0] * n
        self.induced_emf = [0.0] * n
        self.ring_grav_pull = [0.0] * n

        self.shaker_force_n = 0.0
        self.arc_events = 0
        self.peak_cap_v = 0.0

        self.grav_newton_x = 0.0
        self.grav_newton_y = 0.0
        self.grav_newton_mag = 0.0
        self.grav_gr_em_mag = 0.0
        self.grav_total_real = 0.0
        self.grav_displayed = 0.0
        self.grav_vec_x = 0.0
        self.grav_vec_y = 0.0
        self.em_stored_energy_j = 0.0
        self.em_to_grav_ratio = 0.0
        self.earth_grav_y = G_EARTH if self.earth_gravity_enabled else 0.0
        self.grav_net_with_earth = self.earth_grav_y

        self.pebble_x = 0.035
        self.pebble_y = -0.025
        self.pebble_vx = self.pebble_vy = 0.0
        self.pebble_status = "CONTAINED"
        self.well_force_x = self.well_force_y = self.well_force_N = 0.0
        self.well_potential_J = 0.0
        self.well_k_eff = self.well_c_eff = 0.0
        self.well_wall_hits = 0
        self._well_oscillation_timer = 0.0

        self.prev_M = self._compute_mutual_inductance_matrix()
        self._compute_gravitational_field()

    def set_target_rpm(self, rpm):
        self.base_rpm = rpm
        target_base = rpm * 2.0 * math.pi / 60.0
        for i in range(self.num_rings):
            cmd = target_base * self.speed_ratios[i]
            self.omega[i] = 0.85 * self.omega[i] + 0.15 * cmd

    def _ring_center_xy(self, i):
        """Instantaneous 2D projected center of eccentric ring i."""
        r_off = self.eccentricity * (0.4 + 0.6 * (i / max(1, self.num_rings - 1)))
        phase = self.theta[i] + self.axis_tilts[i]
        return r_off * math.cos(phase), r_off * math.sin(phase)

    def _compute_mutual_inductance_matrix(self):
        n = self.num_rings
        M = [[0.0] * n for _ in range(n)]
        centers = [self._ring_center_xy(i) for i in range(n)]
        for i in range(n):
            M[i][i] = self.self_inductances[i]
            xi, yi = centers[i]
            for j in range(i + 1, n):
                xj, yj = centers[j]
                dist = math.hypot(xi - xj, yi - yj)
                radial_gap = abs(self.radii[i] - self.radii[j])
                proximity = 1.0 / (1.0 + 18.0 * (dist + 0.35 * radial_gap))
                orient = math.cos(self.theta[i] - self.theta[j]) * math.cos(
                    self.axis_tilts[i] - self.axis_tilts[j]
                )
                k_ij = max(-0.92, min(0.92, self.coupling_gain * 3.2 * proximity * orient))
                m_val = k_ij * math.sqrt(self.self_inductances[i] * self.self_inductances[j])
                M[i][j] = m_val
                M[j][i] = m_val
        return M

    def compute_gravity_at(self, px, py):
        """Return (gx_real, gy_real, gx_energy, gy_energy) at an arbitrary (px, py)."""
        n = self.num_rings
        segments = 16
        softening_sq = 0.015 ** 2
        gx_mass = 0.0
        gy_mass = 0.0
        gx_energy = 0.0
        gy_energy = 0.0

        for i in range(n):
            cx_i, cy_i = self._ring_center_xy(i)
            r_i = self.radii[i]
            tilt_cos = max(0.35, abs(math.cos(self.axis_tilts[i] + 0.35 * math.sin(self.theta[i]))))

            C_i = self.effective_cap_farads(i)
            e_mag = 0.5 * self.self_inductances[i] * (self.current[i] ** 2)
            e_cap = 0.5 * C_i * (self.cap_voltage[i] ** 2)
            inertia = 0.5 * self.masses[i] * (r_i ** 2)
            e_rot = 0.5 * inertia * (self.omega[i] ** 2)
            m_eq_energy = (e_mag + e_cap + e_rot) / (C_LIGHT ** 2)

            dm_rest = self.masses[i] / segments
            dm_rel = m_eq_energy / segments

            for s in range(segments):
                ang = self.theta[i] + (2.0 * math.pi * s / segments)
                sx = cx_i + r_i * math.cos(ang)
                sy = cy_i + r_i * tilt_cos * math.sin(ang)
                dx = sx - px
                dy = sy - py
                r_sq = dx * dx + dy * dy + softening_sq
                inv_r3 = 1.0 / (r_sq * math.sqrt(r_sq))
                ax_unit = G_NEWTON * dx * inv_r3
                ay_unit = G_NEWTON * dy * inv_r3
                gx_mass += dm_rest * ax_unit
                gy_mass += dm_rest * ay_unit
                gx_energy += dm_rel * ax_unit
                gy_energy += dm_rel * ay_unit

        return gx_mass, gy_mass, gx_energy, gy_energy

    def _compute_gravitational_field(self):
        """
        Compute gravitational acceleration vector at (probe_offset_x, probe_offset_y)
        and store per-ring pull magnitudes.
        """
        n = self.num_rings
        px, py = self.probe_offset_x, self.probe_offset_y
        segments = 24
        softening_sq = 0.015 ** 2

        gx_mass = 0.0
        gy_mass = 0.0
        gx_energy = 0.0
        gy_energy = 0.0
        total_em_j = 0.0

        for i in range(n):
            cx_i, cy_i = self._ring_center_xy(i)
            r_i = self.radii[i]
            tilt_cos = max(0.35, abs(math.cos(self.axis_tilts[i] + 0.35 * math.sin(self.theta[i]))))

            C_i = self.effective_cap_farads(i)
            e_mag = 0.5 * self.self_inductances[i] * (self.current[i] ** 2)
            e_cap = 0.5 * C_i * (self.cap_voltage[i] ** 2)
            inertia = 0.5 * self.masses[i] * (r_i ** 2)
            e_rot = 0.5 * inertia * (self.omega[i] ** 2)
            e_ring_total = e_mag + e_cap + e_rot
            total_em_j += (e_mag + e_cap)

            m_eq_energy = e_ring_total / (C_LIGHT ** 2)
            dm_rest = self.masses[i] / segments
            dm_rel = m_eq_energy / segments

            ring_gx = 0.0
            ring_gy = 0.0

            for s in range(segments):
                ang = self.theta[i] + (2.0 * math.pi * s / segments)
                sx = cx_i + r_i * math.cos(ang)
                sy = cy_i + r_i * tilt_cos * math.sin(ang)

                dx = sx - px
                dy = sy - py
                r_sq = dx * dx + dy * dy + softening_sq
                inv_r3 = 1.0 / (r_sq * math.sqrt(r_sq))

                ax_unit = G_NEWTON * dx * inv_r3
                ay_unit = G_NEWTON * dy * inv_r3

                gx_mass += dm_rest * ax_unit
                gy_mass += dm_rest * ay_unit
                gx_energy += dm_rel * ax_unit
                gy_energy += dm_rel * ay_unit
                ring_gx += (dm_rest + dm_rel) * ax_unit
                ring_gy += (dm_rest + dm_rel) * ay_unit

            self.ring_grav_pull[i] = math.hypot(ring_gx, ring_gy)

        self.em_stored_energy_j = total_em_j
        self.grav_newton_x = gx_mass
        self.grav_newton_y = gy_mass
        self.grav_newton_mag = math.hypot(gx_mass, gy_mass)
        self.grav_gr_em_mag = math.hypot(gx_energy, gy_energy)

        tot_x = gx_mass + gx_energy
        tot_y = gy_mass + gy_energy
        self.grav_total_real = math.hypot(tot_x, tot_y)

        scale_mult = 10.0 ** self.gravity_scale_exp
        self.grav_vec_x = tot_x * scale_mult
        self.grav_vec_y = tot_y * scale_mult
        self.grav_displayed = self.grav_total_real * scale_mult

        # Earth's gravity (real 9.80665 m/s^2 acting downward: +Y in canvas screen space)
        self.earth_grav_y = G_EARTH if self.earth_gravity_enabled else 0.0
        net_x = tot_x
        net_y = tot_y + self.earth_grav_y
        self.grav_net_with_earth = math.hypot(net_x, net_y)

        if self.grav_total_real > 1e-30:
            self.em_to_grav_ratio = self.shaker_force_n / (1.0 * self.grav_total_real)
        else:
            self.em_to_grav_ratio = 0.0

    @staticmethod
    def _solve_linear_system(A, b):
        """Solve A * x = b using NumPy if available, else Gaussian elimination."""
        if HAS_NUMPY:
            try:
                return np.linalg.solve(np.array(A, dtype=float), np.array(b, dtype=float)).tolist()
            except Exception:
                pass
        n = len(b)
        aug = [row[:] + [b[idx]] for idx, row in enumerate(A)]
        for col in range(n):
            piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
            aug[col], aug[piv] = aug[piv], aug[col]
            div = aug[col][col] if abs(aug[col][col]) > 1e-12 else 1e-12
            for k in range(col, n + 1):
                aug[col][k] /= div
            for r in range(n):
                if r != col and aug[r][col] != 0.0:
                    factor = aug[r][col]
                    for k in range(col, n + 1):
                        aug[r][k] -= factor * aug[col][k]
        return [aug[i][n] for i in range(n)]

    def _step_containment_well(self, dt):
        """Integrate a damped pebble in a drive-scaled AC/DC containment-well model.

        EDDY_AL: AC-powered restoring centering well.
        FE_DC: destabilizing DC pull / radial bias; centering is not guaranteed.
        NEUTRAL: no electromagnetic well force.
        Earth gravity and the eccentric shaker ripple are external disturbances.
        """
        if dt <= 0.0:
            return

        x, y = self.pebble_x, self.pebble_y
        vx, vy = self.pebble_vx, self.pebble_vy
        mode = self.pebble_mode

        ac_power = sum(self.ac_power_w[i] for i, m in enumerate(self.modes) if m == "AC")
        dc_power = sum(self.dc_power_w[i] for i, m in enumerate(self.modes) if m == "DC")
        voltage_gain = min(3.0, max(0.0, abs(self.ac_voltage) / 120.0))
        power_gain = min(3.0, math.sqrt(max(0.0, ac_power) / max(1.0, BASE_AC_POWER_W * 7.0)))
        freq = max(1.0, self.ac_freq_hz)
        # Skin-depth-like frequency roll-off, normalized to unity at 60 Hz.
        skin_factor = math.sqrt(freq / 60.0) * math.sqrt(1.0 + 60.0 / 400.0) / math.sqrt(1.0 + freq / 400.0)
        drive_gain = voltage_gain * power_gain * skin_factor if self.well_enabled else 0.0

        self.well_k_eff = self.well_centering_stiffness * drive_gain if mode == "EDDY_AL" else 0.0
        self.well_c_eff = self.well_eddy_damping * drive_gain if mode == "EDDY_AL" else 0.0

        fx_well = -self.well_k_eff * x - self.well_c_eff * vx
        fy_well = -self.well_k_eff * y - self.well_c_eff * vy
        fx_dc = fy_dc = 0.0
        if self.well_enabled and mode == "FE_DC":
            dc_gain = min(4.0, math.sqrt(max(0.0, dc_power) / max(1.0, BASE_DC_POWER_W * 3.0)))
            destabilizing = 0.35 * self.well_centering_stiffness * dc_gain
            fx_dc = destabilizing * x + 0.08 * destabilizing
            fy_dc = destabilizing * y
        elif mode == "NEUTRAL":
            fx_well = fy_well = 0.0

        # Eccentric shaker micro-ripple: small, phase-coherent disturbance.
        ripple_amp = min(2.0, self.shaker_force_n * 0.0025)
        ripple_phase = 2.0 * math.pi * self.ac_freq_hz * self.t
        fx_ripple = ripple_amp * math.cos(ripple_phase + 0.35)
        fy_ripple = ripple_amp * math.sin(ripple_phase) * (0.5 + self.eccentricity / 0.14)

        fx = fx_well + fx_dc + fx_ripple
        fy = fy_well + fy_dc + fy_ripple
        if self.earth_gravity_enabled:
            fy += self.pebble_mass_kg * G_EARTH

        mass = max(1e-5, self.pebble_mass_kg)
        ax = max(-500.0, min(500.0, fx / mass))
        ay = max(-500.0, min(500.0, fy / mass))
        vx = max(-20.0, min(20.0, vx + ax * dt))
        vy = max(-20.0, min(20.0, vy + ay * dt))
        x += vx * dt
        y += vy * dt

        # Circular chamber wall with damped, slightly inelastic reflection.
        r_new = math.hypot(x, y)
        wall_hit = r_new >= self.well_radius_m
        if wall_hit:
            nx, ny = x / max(1e-12, r_new), y / max(1e-12, r_new)
            x, y = nx * self.well_radius_m, ny * self.well_radius_m
            vn = vx * nx + vy * ny
            if vn > 0.0:
                vx -= 1.55 * vn * nx
                vy -= 1.55 * vn * ny
            self.well_wall_hits += 1

        self.pebble_x, self.pebble_y = x, y
        self.pebble_vx, self.pebble_vy = vx, vy
        self.well_force_x = fx_well + fx_dc
        self.well_force_y = fy_well + fy_dc
        self.well_force_N = math.hypot(self.well_force_x, self.well_force_y)
        self.well_potential_J = 0.5 * self.well_k_eff * (x * x + y * y)
        speed = math.hypot(vx, vy)

        if wall_hit:
            self.pebble_status = "WALL HIT"
        elif mode == "NEUTRAL" or not self.well_enabled:
            self.pebble_status = "OSCILLATING" if speed > 0.015 else "CONTAINED"
        elif mode == "FE_DC":
            self.pebble_status = "OSCILLATING" if r_new < 0.75 * self.well_radius_m else "WALL HIT"
        elif r_new < 0.70 * self.well_radius_m and speed < 0.35:
            self.pebble_status = "CONTAINED"
        else:
            self.pebble_status = "OSCILLATING"

    def step(self, dt):
        """Advance coupled electrical, magnetic, mechanical, thermal & gravity states by dt."""
        n = self.num_rings
        n_ac = max(1, self.num_ac_rings)

        # 1. Advance mechanical angles and compute new mutual inductance matrix M(t+dt)
        for i in range(n):
            self.theta[i] = (self.theta[i] + self.omega[i] * dt) % (2.0 * math.pi)

        M_new = self._compute_mutual_inductance_matrix()
        dM_dt = [
            [(M_new[i][j] - self.prev_M[i][j]) / dt for j in range(n)]
            for i in range(n)
        ]

        # 2. Build RHS of coupled circuit equation using per-ring AC/DC power budgets
        rhs = [0.0] * n
        ac_idx = 0
        for i in range(n):
            ac_scale = math.sqrt(max(0.0, self.ac_power_w[i]) / BASE_AC_POWER_W)
            dc_scale = math.sqrt(max(0.0, self.dc_power_w[i]) / BASE_DC_POWER_W)

            if self.modes[i] == "AC":
                phase_shift = ac_idx * (2.0 * math.pi / n_ac)
                v_ac = (self.ac_voltage * ac_scale) * math.sin(
                    2.0 * math.pi * self.ac_freq_hz * self.t + phase_shift
                )
                v_dc_aux = 0.15 * (self.dc_voltage * dc_scale)
                v_src = v_ac + v_dc_aux
                ac_idx += 1
            else:
                v_dc = self.dc_voltage * dc_scale
                v_ac_aux = 0.15 * (self.ac_voltage * ac_scale) * math.sin(
                    2.0 * math.pi * self.ac_freq_hz * self.t + i
                )
                v_src = v_dc + v_ac_aux

            motional_emf = sum(dM_dt[i][j] * self.current[j] for j in range(n))
            self.induced_emf[i] = -motional_emf
            C_i = self.effective_cap_farads(i)
            v_cap = (self.cap_charge[i] / C_i) if C_i > 0.0 else 0.0
            rhs[i] = v_src - self.resistances[i] * self.current[i] - v_cap - motional_emf

        A = [row[:] for row in M_new]
        for i in range(n):
            A[i][i] += 1e-5

        dI_dt = self._solve_linear_system(A, rhs)

        # 3. Integrate current, capacitor charge, and simulate dielectric arc breakdown
        for i in range(n):
            self.current[i] += dI_dt[i] * dt
            self.current[i] = max(-250.0, min(250.0, self.current[i]))

            C_i = self.effective_cap_farads(i)
            if C_i <= 0.0:
                self.cap_charge[i] = 0.0
                self.cap_voltage[i] = 0.0
            else:
                if self.modes[i] == "AC":
                    self.cap_charge[i] += self.current[i] * dt
                else:
                    dc_scale = math.sqrt(max(0.0, self.dc_power_w[i]) / BASE_DC_POWER_W)
                    ripple = self.current[i] - ((self.dc_voltage * dc_scale) / self.resistances[i])
                    self.cap_charge[i] += 0.25 * ripple * dt

                v_c = self.cap_charge[i] / C_i
                arc_limit = max(650.0, 2800.0 * (1.0 - 3.5 * self.eccentricity))
                if abs(v_c) > arc_limit:
                    self.arc_events += 1
                    self.cap_charge[i] *= 0.28
                    v_c = self.cap_charge[i] / C_i

                self.cap_voltage[i] = v_c
                if abs(v_c) > self.peak_cap_v:
                    self.peak_cap_v = abs(v_c)

        # 4. Mechanical torque & centrifugal shaker force
        dc_indices = [j for j in range(n) if self.modes[j] == "DC"]
        dc_field_strength = (
            sum(abs(self.current[j]) * (self.dc_power_w[j] / BASE_DC_POWER_W) for j in dc_indices) / len(dc_indices)
            if dc_indices else 0.0
        )
        target_base_omega = self.base_rpm * 2.0 * math.pi / 60.0
        fx_total = 0.0
        fy_total = 0.0

        for i in range(n):
            cog_torque = 0.0
            for j in range(n):
                if i != j:
                    dM_dtheta = -M_new[i][j] * math.tan(self.theta[i] - self.theta[j] + 1e-4)
                    dM_dtheta = max(-0.08, min(0.08, dM_dtheta))
                    cog_torque += 0.5 * self.current[i] * self.current[j] * dM_dtheta

            eddy_brake = self.eddy_damping * (1.0 + 0.04 * dc_field_strength) * self.omega[i]
            if self.modes[i] == "DC":
                eddy_brake *= 0.35

            self.torque_mag[i] = cog_torque - eddy_brake

            inertia = 0.5 * self.masses[i] * (self.radii[i] ** 2)
            cmd_omega = target_base_omega * self.speed_ratios[i]
            motor_drive_torque = 2.4 * (cmd_omega - self.omega[i])
            alpha = (motor_drive_torque + self.torque_mag[i]) / max(0.01, inertia)
            self.omega[i] = max(-120.0, min(120.0, self.omega[i] + alpha * dt))

            r_off = self.eccentricity * (0.4 + 0.6 * (i / max(1, n - 1)))
            f_cent = self.masses[i] * (self.omega[i] ** 2) * r_off
            fx_total += f_cent * math.cos(self.theta[i])
            fy_total += f_cent * math.sin(self.theta[i])

            # 5. Thermal balance: Joule I^2*R + Eddy braking + modest power-injection loss - cooling
            p_joule = (self.current[i] ** 2) * self.resistances[i]
            p_eddy = abs(eddy_brake * self.omega[i])
            p_aux = 0.04 * (self.ac_power_w[i] + self.dc_power_w[i])
            p_cool = self.cooling_coeff * (self.temp[i] - self.ambient_temp)
            dT_dt = (p_joule + p_eddy + p_aux - p_cool) / self.thermal_caps[i]
            self.temp[i] = max(self.ambient_temp, min(1200.0, self.temp[i] + dT_dt * dt))

        self.shaker_force_n = math.hypot(fx_total, fy_total)
        self._step_containment_well(dt)
        self._compute_gravitational_field()

        self.prev_M = M_new
        self.t += dt


class ParametricTeslaShakerApp:
    """Interactive Tkinter GUI for the Dynamic N-Ring Parametric Shaker & Gravity Simulator."""

    def __init__(self, root):
        self.root = root
        self.root.title("Dynamic N-Ring AC/DC Shaker + Eddy-Current Containment Well (v7)")
        self.root.geometry("1640x920")
        self.root.configure(bg="#10141d")

        self.engine = DynamicRingPhysicsEngine(num_ac=7, num_dc=3, default_caps=1)
        self.running = False
        self.history_len = 240
        self.hist_t = []
        self.hist_vc_ring0 = []
        self.hist_vc_ring_mid = []
        self.hist_grav_pull = []
        self.hist_grav_gr_em = []
        self.hist_shaker_force = []
        self.hist_max_temp = []
        self.log_rows = []
        self.selected_ring_idx = 0
        self.sim_speed = 1.0          # Time multiplier (0.05x slow-mo up to 3.0x fast)
        self.frame_delay_ms = 25      # GUI refresh interval (ms)
        self.base_substeps = 16       # Substeps per frame at 1.0x speed
        self.base_dt = 0.0005         # Fixed physics dt per substep (s)

        self._setup_styles()
        self._build_layout()
        self._apply_preset("Balanced Baseline")
        self._refresh_visuals()

    def _setup_styles(self):
        style = ttk.Style()
        try:
            style.theme_use("clam")
        except Exception:
            pass
        style.configure("TFrame", background="#10141d")
        style.configure("Card.TFrame", background="#181f2c", relief="flat")
        style.configure("TLabel", background="#181f2c", foreground="#e2e8f0", font=("Segoe UI", 8))
        style.configure("Header.TLabel", background="#10141d", foreground="#38bdf8", font=("Segoe UI", 12, "bold"))
        style.configure("SubHeader.TLabel", background="#181f2c", foreground="#94a3b8", font=("Segoe UI", 8, "bold"))
        style.configure("Metric.TLabel", background="#181f2c", foreground="#f8fafc", font=("Consolas", 8, "bold"))
        style.configure("GravMetric.TLabel", background="#181f2c", foreground="#34d399", font=("Consolas", 8, "bold"))
        style.configure("Treeview", background="#141a24", foreground="#e2e8f0", fieldbackground="#141a24", rowheight=20, font=("Consolas", 8))
        style.configure("Treeview.Heading", background="#1e293b", foreground="#38bdf8", font=("Segoe UI", 8, "bold"))

    def _build_layout(self):
        top_bar = ttk.Frame(self.root, style="TFrame")
        top_bar.pack(fill="x", padx=12, pady=(8, 4))

        ttk.Label(
            top_bar,
            text="DYNAMIC N-RING AC/DC SHAKER + EDDY-CURRENT CONTAINMENT WELL (v7)",
            style="Header.TLabel",
        ).pack(side="left")

        btn_frame = ttk.Frame(top_bar, style="TFrame")
        btn_frame.pack(side="right")

        self.btn_start = tk.Button(
            btn_frame, text="▶ START SIM", bg="#10b981", fg="#06281e",
            font=("Segoe UI", 9, "bold"), relief="flat", padx=12, pady=4,
            command=self.toggle_run
        )
        self.btn_start.pack(side="left", padx=4)

        tk.Button(
            btn_frame, text="STEP +10ms", bg="#3b82f6", fg="#ffffff",
            font=("Segoe UI", 9, "bold"), relief="flat", padx=10, pady=4,
            command=self.single_step
        ).pack(side="left", padx=4)

        tk.Button(
            btn_frame, text="↺ RESET", bg="#475569", fg="#ffffff",
            font=("Segoe UI", 9, "bold"), relief="flat", padx=10, pady=4,
            command=self.reset_sim
        ).pack(side="left", padx=4)

        tk.Button(
            btn_frame, text="💾 EXPORT CSV/JSON", bg="#8b5cf6", fg="#ffffff",
            font=("Segoe UI", 9, "bold"), relief="flat", padx=10, pady=4,
            command=self.export_data
        ).pack(side="left", padx=4)

        # Simulation Speed Control Strip
        speed_bar = tk.Frame(self.root, bg="#181f2c", highlightthickness=1, highlightbackground="#334155")
        speed_bar.pack(fill="x", padx=12, pady=(0, 4))

        tk.Label(
            speed_bar, text="SIM SPEED / TIME SCALE:", bg="#181f2c", fg="#94a3b8",
            font=("Segoe UI", 8, "bold")
        ).pack(side="left", padx=(10, 6), pady=4)

        self.speed_var = tk.DoubleVar(value=self.sim_speed)
        self.lbl_speed = tk.Label(
            speed_bar, text="1.00x (Normal)", bg="#181f2c", fg="#38bdf8",
            font=("Consolas", 9, "bold"), width=18, anchor="w"
        )
        self.lbl_speed.pack(side="left", padx=(0, 6))

        tk.Scale(
            speed_bar, from_=0.05, to=3.0, resolution=0.05, orient="horizontal",
            variable=self.speed_var, showvalue=False, bg="#181f2c", fg="#e2e8f0",
            troughcolor="#0f172a", activebackground="#38bdf8", highlightthickness=0,
            length=220, command=self._on_speed_change
        ).pack(side="left", padx=4)

        for label, val in [("0.05x", 0.05), ("0.1x", 0.1), ("0.25x", 0.25), ("0.5x", 0.5), ("1.0x", 1.0), ("2.0x", 2.0)]:
            tk.Button(
                speed_bar, text=label, bg="#334155", fg="#e2e8f0",
                font=("Segoe UI", 8, "bold"), relief="flat", padx=7, pady=2,
                command=lambda v=val: self._set_sim_speed(v)
            ).pack(side="left", padx=2, pady=3)

        tk.Label(
            speed_bar, text="Step:", bg="#181f2c", fg="#94a3b8",
            font=("Segoe UI", 8, "bold")
        ).pack(side="right", padx=(6, 4))

        tk.Button(
            speed_bar, text="STEP +1ms", bg="#0284c7", fg="#ffffff",
            font=("Segoe UI", 8, "bold"), relief="flat", padx=8, pady=2,
            command=lambda: self.single_step(2)
        ).pack(side="right", padx=2, pady=3)

        self.earth_g_var = tk.BooleanVar(value=self.engine.earth_gravity_enabled)
        self.chk_earth_g = tk.Checkbutton(
            speed_bar, text="🌍 Earth Gravity (9.81 m/s²)", variable=self.earth_g_var,
            bg="#181f2c", fg="#fb923c", selectcolor="#0f172a",
            activebackground="#181f2c", activeforeground="#fb923c",
            font=("Segoe UI", 8, "bold"), command=self._toggle_earth_gravity
        )
        self.chk_earth_g.pack(side="right", padx=(8, 8))

        main_pane = ttk.Frame(self.root, style="TFrame")
        main_pane.pack(fill="both", expand=True, padx=12, pady=4)

        # LEFT CONTROL DECK: 2 side-by-side rows/columns so every control fits comfortably
        left_deck = ttk.Frame(main_pane, style="TFrame")
        left_deck.pack(side="left", fill="y", padx=(0, 8))

        left_col_1 = ttk.Frame(left_deck, style="Card.TFrame", width=310)
        left_col_1.pack(side="left", fill="y", padx=(0, 6))
        left_col_1.pack_propagate(False)

        left_col_2 = ttk.Frame(left_deck, style="Card.TFrame", width=290)
        left_col_2.pack(side="left", fill="y")
        left_col_2.pack_propagate(False)

        # --- LEFT COLUMN 1: Ring/Cap Manager, Power Inspector & Containment Well ---
        ttk.Label(left_col_1, text="RING & CAPACITOR BANK MANAGER", style="SubHeader.TLabel").pack(anchor="w", padx=10, pady=(8, 2))
        self.lbl_config_summary = ttk.Label(
            left_col_1, text="Rings: 10 (7 AC / 3 DC) | Caps: 10 | P: 840/144 W",
            style="Metric.TLabel", foreground="#38bdf8"
        )
        self.lbl_config_summary.pack(anchor="w", padx=10, pady=(0, 3))

        rc_row1 = ttk.Frame(left_col_1, style="Card.TFrame")
        rc_row1.pack(fill="x", padx=10, pady=2)
        tk.Button(rc_row1, text="+ AC", bg="#0284c7", fg="#ffffff", font=("Segoe UI", 8, "bold"), relief="flat", command=lambda: self._add_ring("AC")).pack(side="left", padx=1, expand=True, fill="x")
        tk.Button(rc_row1, text="- AC", bg="#334155", fg="#e2e8f0", font=("Segoe UI", 8, "bold"), relief="flat", command=lambda: self._remove_ring("AC")).pack(side="left", padx=1, expand=True, fill="x")
        tk.Button(rc_row1, text="+ DC", bg="#7e22ce", fg="#ffffff", font=("Segoe UI", 8, "bold"), relief="flat", command=lambda: self._add_ring("DC")).pack(side="left", padx=1, expand=True, fill="x")
        tk.Button(rc_row1, text="- DC", bg="#334155", fg="#e2e8f0", font=("Segoe UI", 8, "bold"), relief="flat", command=lambda: self._remove_ring("DC")).pack(side="left", padx=1, expand=True, fill="x")

        rc_row2 = ttk.Frame(left_col_1, style="Card.TFrame")
        rc_row2.pack(fill="x", padx=10, pady=(2, 4))
        tk.Button(rc_row2, text="+Cap All", bg="#059669", fg="#ffffff", font=("Segoe UI", 8, "bold"), relief="flat", command=lambda: self._adjust_all_caps(1)).pack(side="left", padx=1, expand=True, fill="x")
        tk.Button(rc_row2, text="-Cap All", bg="#334155", fg="#e2e8f0", font=("Segoe UI", 8, "bold"), relief="flat", command=lambda: self._adjust_all_caps(-1)).pack(side="left", padx=1, expand=True, fill="x")
        tk.Button(rc_row2, text="+Cap Sel", bg="#d97706", fg="#ffffff", font=("Segoe UI", 8, "bold"), relief="flat", command=lambda: self._adjust_selected_cap(1)).pack(side="left", padx=1, expand=True, fill="x")
        tk.Button(rc_row2, text="-Cap Sel", bg="#334155", fg="#e2e8f0", font=("Segoe UI", 8, "bold"), relief="flat", command=lambda: self._adjust_selected_cap(-1)).pack(side="left", padx=1, expand=True, fill="x")

        # Per-Ring AC & DC Power Inspector
        pwr_box = tk.Frame(left_col_1, bg="#1e293b", highlightthickness=1, highlightbackground="#334155")
        pwr_box.pack(fill="x", padx=10, pady=(4, 5))

        pwr_hdr = tk.Frame(pwr_box, bg="#1e293b")
        pwr_hdr.pack(fill="x", padx=8, pady=(4, 2))
        self.lbl_sel_ring = tk.Label(
            pwr_hdr, text="SELECTED RING: R1 (AC)", bg="#1e293b", fg="#fef08a", font=("Segoe UI", 8, "bold")
        )
        self.lbl_sel_ring.pack(side="left")
        tk.Button(
            pwr_hdr, text="Toggle AC/DC", bg="#475569", fg="#ffffff",
            font=("Segoe UI", 7, "bold"), relief="flat", padx=6, pady=1,
            command=self._toggle_selected_mode
        ).pack(side="right")

        ac_row = tk.Frame(pwr_box, bg="#1e293b")
        ac_row.pack(fill="x", padx=8, pady=1)
        tk.Label(ac_row, text="Ring AC Power [W]", bg="#1e293b", fg="#7dd3fc", font=("Segoe UI", 8)).pack(side="left")
        self.lbl_ring_ac_w = tk.Label(ac_row, text="120 W", bg="#1e293b", fg="#38bdf8", font=("Consolas", 8, "bold"))
        self.lbl_ring_ac_w.pack(side="right")
        self.ring_ac_var = tk.DoubleVar(value=120.0)
        tk.Scale(
            pwr_box, from_=0.0, to=2500.0, resolution=10.0, orient="horizontal",
            variable=self.ring_ac_var, showvalue=False, bg="#1e293b", fg="#e2e8f0",
            troughcolor="#0f172a", activebackground="#38bdf8", highlightthickness=0,
            command=self._on_ring_ac_change
        ).pack(fill="x", padx=8)

        dc_row = tk.Frame(pwr_box, bg="#1e293b")
        dc_row.pack(fill="x", padx=8, pady=(2, 0))
        tk.Label(dc_row, text="Ring DC Power [W]", bg="#1e293b", fg="#d8b4fe", font=("Segoe UI", 8)).pack(side="left")
        self.lbl_ring_dc_w = tk.Label(dc_row, text="0 W", bg="#1e293b", fg="#c084fc", font=("Consolas", 8, "bold"))
        self.lbl_ring_dc_w.pack(side="right")
        self.ring_dc_var = tk.DoubleVar(value=0.0)
        tk.Scale(
            pwr_box, from_=0.0, to=2500.0, resolution=10.0, orient="horizontal",
            variable=self.ring_dc_var, showvalue=False, bg="#1e293b", fg="#e2e8f0",
            troughcolor="#0f172a", activebackground="#c084fc", highlightthickness=0,
            command=self._on_ring_dc_change
        ).pack(fill="x", padx=8)

        pwr_btns = tk.Frame(pwr_box, bg="#1e293b")
        pwr_btns.pack(fill="x", padx=8, pady=(3, 6))
        tk.Button(
            pwr_btns, text="Apply AC → All AC", bg="#0369a1", fg="#ffffff",
            font=("Segoe UI", 7, "bold"), relief="flat", command=self._apply_ac_to_all_ac
        ).pack(side="left", padx=(0, 3), expand=True, fill="x")
        tk.Button(
            pwr_btns, text="Apply DC → All DC", bg="#6b21a8", fg="#ffffff",
            font=("Segoe UI", 7, "bold"), relief="flat", command=self._apply_dc_to_all_dc
        ).pack(side="left", padx=(3, 0), expand=True, fill="x")

        # AC Eddy-Current Containment Well
        well_box = tk.Frame(left_col_1, bg="#102633", highlightthickness=1, highlightbackground="#0891b2")
        well_box.pack(fill="x", padx=10, pady=(4, 6))
        tk.Label(well_box, text="AC EDDY-CURRENT CONTAINMENT WELL", bg="#102633",
                 fg="#67e8f9", font=("Segoe UI", 8, "bold")).pack(anchor="w", padx=8, pady=(5, 2))
        self.well_on_var = tk.BooleanVar(value=self.engine.well_enabled)
        tk.Checkbutton(well_box, text="Well ON", variable=self.well_on_var, command=self._on_well_toggle,
                       bg="#102633", fg="#e2e8f0", selectcolor="#0f172a",
                       activebackground="#102633", font=("Segoe UI", 8, "bold")).pack(anchor="w", padx=7)
        mode_row = tk.Frame(well_box, bg="#102633")
        mode_row.pack(fill="x", padx=8, pady=2)
        tk.Label(mode_row, text="Material mode", bg="#102633", fg="#cbd5e1",
                 font=("Segoe UI", 8)).pack(side="left")
        self.pebble_mode_var = tk.StringVar(value=self.engine.pebble_mode)
        self.pebble_mode_menu = ttk.Combobox(mode_row, textvariable=self.pebble_mode_var,
                                             values=("EDDY_AL", "FE_DC", "NEUTRAL"),
                                             state="readonly", width=11)
        self.pebble_mode_menu.pack(side="right")
        self.pebble_mode_menu.bind("<<ComboboxSelected>>", self._on_pebble_mode_change)
        self.well_sliders = {}
        for key, label, lo, hi, res in (
            ("well_centering_stiffness", "Well Centering Stiffness [N/m]", 0.0, 120.0, 1.0),
            ("well_eddy_damping", "Well Eddy Damping [N·s/m]", 0.0, 12.0, 0.1),
            ("pebble_mass_kg", "Pebble Mass [kg]", 0.001, 0.250, 0.001),
        ):
            row = tk.Frame(well_box, bg="#102633")
            row.pack(fill="x", padx=8, pady=0)
            value_label = tk.Label(row, text=f"{getattr(self.engine, key):.3g}", bg="#102633",
                                   fg="#67e8f9", font=("Consolas", 8, "bold"))
            tk.Label(row, text=label, bg="#102633", fg="#cbd5e1",
                     font=("Segoe UI", 7)).pack(side="left")
            value_label.pack(side="right")
            var = tk.DoubleVar(value=getattr(self.engine, key))

            def on_well_value(v, attr=key, out=value_label):
                val = float(v)
                setattr(self.engine, attr, val)
                out.config(text=f"{val:.3g}")
                if not self.running:
                    self._refresh_visuals()

            tk.Scale(well_box, from_=lo, to=hi, resolution=res, orient="horizontal",
                     variable=var, showvalue=False, bg="#102633", fg="#e2e8f0",
                     troughcolor="#0f172a", activebackground="#22d3ee",
                     highlightthickness=0, command=on_well_value).pack(fill="x", padx=6)
            self.well_sliders[key] = (var, value_label)
        tk.Button(well_box, text="CENTER PEBBLE", bg="#0e7490", fg="#ffffff",
                  font=("Segoe UI", 8, "bold"), relief="flat",
                  command=self._center_pebble).pack(fill="x", padx=8, pady=(3, 5))
        self.lbl_well_force = tk.Label(well_box, text="Well Force: 0.000 N",
                                       bg="#102633", fg="#67e8f9",
                                       font=("Consolas", 8, "bold"))
        self.lbl_well_force.pack(anchor="w", padx=8)
        self.lbl_well_status = tk.Label(well_box, text="Pebble: CONTAINED | U: 0.0000 J",
                                        bg="#102633", fg="#e2e8f0",
                                        font=("Consolas", 8, "bold"))
        self.lbl_well_status.pack(anchor="w", padx=8, pady=(0, 5))

        # Test Scenario Presets (at bottom of column 1)
        ttk.Label(left_col_1, text="TEST SCENARIO PRESETS", style="SubHeader.TLabel").pack(anchor="w", padx=10, pady=(4, 2))
        self.preset_var = tk.StringVar(value="Balanced Baseline")
        presets = [
            "Balanced Baseline",
            "Parametric Resonance Spike",
            "High-Offset Shaker Stress",
            "Heavy DC Eddy Braking",
            "Event Horizon Overdrive (10^11x Sci-Fi Gravity)",
        ]
        preset_menu = ttk.Combobox(left_col_1, textvariable=self.preset_var, values=presets, state="readonly")
        preset_menu.pack(fill="x", padx=10, pady=(0, 8))
        preset_menu.bind("<<ComboboxSelected>>", lambda e: self._apply_preset(self.preset_var.get()))

        # --- LEFT COLUMN 2: Global Drive Sliders & Telemetry Readouts ---
        ttk.Label(left_col_2, text="GLOBAL DRIVE & GRAVITY PROBE CONTROLS", style="SubHeader.TLabel").pack(anchor="w", padx=10, pady=(8, 4))

        self.sliders = {}
        slider_specs = [
            ("ac_voltage", "AC Baseline Voltage [V]", 0.0, 480.0, 5.0),
            ("ac_freq_hz", "AC Drive Frequency [Hz]", 5.0, 400.0, 1.0),
            ("dc_voltage", "DC Baseline Voltage [V]", 0.0, 240.0, 2.0),
            ("base_rpm", "Base Gimbal Spin Speed [RPM]", 0.0, 1200.0, 10.0),
            ("eccentricity", "Radial Center Offset [m]", 0.0, 0.14, 0.005),
            ("capacitance_uf", "Unit Capacitance per Cap [µF]", 1.0, 200.0, 1.0),
            ("eddy_damping", "DC Eddy-Current Braking Gain", 0.0, 0.50, 0.01),
            ("coupling_gain", "Magnetic Coupling Factor (k)", 0.0, 1.0, 0.02),
            ("probe_offset_x", "Gravity Probe X Offset [m]", -0.35, 0.35, 0.01),
            ("probe_offset_y", "Gravity Probe Y Offset [m]", -0.35, 0.35, 0.01),
            ("gravity_scale_exp", "Gravity Display Scale (10^X)", 0.0, 14.0, 0.5),
        ]

        for key, label, lo, hi, res in slider_specs:
            self._add_slider(left_col_2, key, label, lo, hi, res)

        kpi_box = tk.Frame(left_col_2, bg="#1e293b", highlightthickness=1, highlightbackground="#334155")
        kpi_box.pack(fill="x", padx=10, pady=(10, 8))
        tk.Label(
            kpi_box, text="GRAVITATIONAL & ELECTROMECHANICAL TELEMETRY",
            bg="#1e293b", fg="#94a3b8", font=("Segoe UI", 7, "bold")
        ).pack(anchor="w", padx=8, pady=(5, 2))

        self.lbl_time = tk.Label(kpi_box, text="Sim Time:       0.000 s", bg="#1e293b", fg="#f8fafc", font=("Consolas", 8, "bold"))
        self.lbl_time.pack(anchor="w", padx=8)
        self.lbl_grav_real = tk.Label(kpi_box, text="Real Gravity:   0.00e+00 m/s²", bg="#1e293b", fg="#34d399", font=("Consolas", 8, "bold"))
        self.lbl_grav_real.pack(anchor="w", padx=8)
        self.lbl_grav_gr = tk.Label(kpi_box, text="GR EM Term:     0.00e+00 m/s²", bg="#1e293b", fg="#34d399", font=("Consolas", 8, "bold"))
        self.lbl_grav_gr.pack(anchor="w", padx=8)
        self.lbl_grav_disp = tk.Label(kpi_box, text="Scaled Pull:    0.00e+00 m/s²", bg="#1e293b", fg="#34d399", font=("Consolas", 8, "bold"))
        self.lbl_grav_disp.pack(anchor="w", padx=8)
        self.lbl_earth_g = tk.Label(kpi_box, text="Earth Gravity:  9.81 m/s² (↓)", bg="#1e293b", fg="#fb923c", font=("Consolas", 8, "bold"))
        self.lbl_earth_g.pack(anchor="w", padx=8)
        self.lbl_ratio = tk.Label(kpi_box, text="EM/Grav Ratio:  0.00e+00 x", bg="#1e293b", fg="#f8fafc", font=("Consolas", 8, "bold"))
        self.lbl_ratio.pack(anchor="w", padx=8)
        self.lbl_shaker = tk.Label(kpi_box, text="Shaker:   0.0 N | Peak V: 0 V", bg="#1e293b", fg="#f8fafc", font=("Consolas", 8, "bold"))
        self.lbl_shaker.pack(anchor="w", padx=8)
        self.lbl_temp = tk.Label(kpi_box, text="Max Temp: 25.0 °C | Arcs: 0", bg="#1e293b", fg="#f8fafc", font=("Consolas", 8, "bold"))
        self.lbl_temp.pack(anchor="w", padx=8, pady=(0, 6))

        # CENTER COLUMN: 2D Ring Geometry, Gravity Vector Field & Telemetry Table
        center_col = ttk.Frame(main_pane, style="Card.TFrame", width=500)
        center_col.pack(side="left", fill="both", expand=True, padx=(0, 8))

        ttk.Label(
            center_col,
            text="2D ECCENTRIC N-RING GEOMETRY, GRAVITATIONAL VECTOR FIELD & TEST PROBE",
            style="SubHeader.TLabel",
        ).pack(anchor="w", padx=12, pady=(8, 4))

        self.geo_canvas = tk.Canvas(center_col, bg="#0b0f17", highlightthickness=1, highlightbackground="#1e293b")
        self.geo_canvas.pack(fill="both", expand=True, padx=12, pady=(0, 6))
        self.geo_canvas.bind("<Button-1>", self._on_canvas_click_probe)

        ttk.Label(center_col, text="PER-RING STATE MATRIX (Click a row to edit AC/DC Power & Caps)", style="SubHeader.TLabel").pack(anchor="w", padx=12, pady=(2, 2))
        cols = ("ring", "mode", "pac", "pdc", "caps", "rpm", "curr", "vcap", "grav", "temp")
        self.tree = ttk.Treeview(center_col, columns=cols, show="headings", height=10)
        headings = {
            "ring": "Ring",
            "mode": "Mode",
            "pac": "P_AC(W)",
            "pdc": "P_DC(W)",
            "caps": "Caps",
            "rpm": "RPM",
            "curr": "I(A)",
            "vcap": "V_cap",
            "grav": "g_i (m/s²)",
            "temp": "°C",
        }
        widths = {"ring": 38, "mode": 40, "pac": 52, "pdc": 52, "caps": 38, "rpm": 48, "curr": 48, "vcap": 52, "grav": 76, "temp": 42}
        for c in cols:
            self.tree.heading(c, text=headings[c])
            self.tree.column(c, width=widths[c], anchor="center")
        self.tree.bind("<<TreeviewSelect>>", self._on_tree_select)

        tree_scroll = ttk.Scrollbar(center_col, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=tree_scroll.set)
        tree_frame = ttk.Frame(center_col, style="Card.TFrame")
        tree_frame.pack(fill="x", padx=12, pady=(0, 8))
        self.tree.pack(in_=tree_frame, side="left", fill="x", expand=True)
        tree_scroll.pack(in_=tree_frame, side="right", fill="y")

        # RIGHT COLUMN: Multi-Channel Oscilloscope Waveforms
        right_col = ttk.Frame(main_pane, style="Card.TFrame", width=480)
        right_col.pack(side="left", fill="both", expand=True)

        ttk.Label(
            right_col,
            text="LIVE OSCILLOSCOPE: GRAVITATIONAL PULL, CAPACITOR RESONANCE & SHAKER FORCE",
            style="SubHeader.TLabel",
        ).pack(anchor="w", padx=12, pady=(8, 4))

        self.scope_canvas = tk.Canvas(right_col, bg="#0b0f17", highlightthickness=1, highlightbackground="#1e293b")
        self.scope_canvas.pack(fill="both", expand=True, padx=12, pady=(0, 8))

    def _on_well_toggle(self):
        self.engine.well_enabled = bool(self.well_on_var.get())
        if not self.running:
            self._refresh_visuals()

    def _on_pebble_mode_change(self, event=None):
        mode = self.pebble_mode_var.get()
        if mode in ("EDDY_AL", "FE_DC", "NEUTRAL"):
            self.engine.pebble_mode = mode
            if not self.running:
                self._refresh_visuals()

    def _center_pebble(self):
        e = self.engine
        e.pebble_x = e.pebble_y = 0.0
        e.pebble_vx = e.pebble_vy = 0.0
        e.pebble_status = "CONTAINED"
        e.well_force_x = e.well_force_y = e.well_force_N = 0.0
        e.well_potential_J = 0.0
        self._refresh_visuals()

    def _sync_ring_power_controls(self):
        idx = max(0, min(self.engine.num_rings - 1, self.selected_ring_idx))
        self.selected_ring_idx = idx
        mode = self.engine.modes[idx]
        ac_w = self.engine.ac_power_w[idx]
        dc_w = self.engine.dc_power_w[idx]
        self.lbl_sel_ring.config(text=f"SELECTED RING: R{idx + 1} ({mode})")
        self.ring_ac_var.set(ac_w)
        self.ring_dc_var.set(dc_w)
        self.lbl_ring_ac_w.config(text=f"{ac_w:.0f} W")
        self.lbl_ring_dc_w.config(text=f"{dc_w:.0f} W")

    def _on_ring_ac_change(self, v):
        val = float(v)
        self.engine.set_ring_power(self.selected_ring_idx, ac_w=val)
        self.lbl_ring_ac_w.config(text=f"{val:.0f} W")
        if not self.running:
            self._refresh_visuals()

    def _on_ring_dc_change(self, v):
        val = float(v)
        self.engine.set_ring_power(self.selected_ring_idx, dc_w=val)
        self.lbl_ring_dc_w.config(text=f"{val:.0f} W")
        if not self.running:
            self._refresh_visuals()

    def _toggle_selected_mode(self):
        idx = self.selected_ring_idx
        new_mode = "DC" if self.engine.modes[idx] == "AC" else "AC"
        self.engine.set_ring_mode(idx, new_mode)
        self._sync_ring_power_controls()
        self._refresh_visuals()

    def _apply_ac_to_all_ac(self):
        self.engine.apply_power_to_mode("AC", self.ring_ac_var.get())
        self._refresh_visuals()

    def _apply_dc_to_all_dc(self):
        self.engine.apply_power_to_mode("DC", self.ring_dc_var.get())
        self._refresh_visuals()

    def _on_tree_select(self, event):
        sel = self.tree.selection()
        if sel:
            idx = self.tree.index(sel[0])
            self.selected_ring_idx = max(0, min(self.engine.num_rings - 1, idx))
            self._sync_ring_power_controls()
            self._draw_rings_and_gravity()

    def _add_ring(self, mode):
        if self.engine.add_ring(mode):
            self._sync_ring_power_controls()
            self._refresh_visuals()

    def _remove_ring(self, mode):
        if self.engine.remove_ring(mode):
            if self.selected_ring_idx >= self.engine.num_rings:
                self.selected_ring_idx = self.engine.num_rings - 1
            self._sync_ring_power_controls()
            self._refresh_visuals()

    def _adjust_all_caps(self, delta):
        self.engine.adjust_all_caps(delta)
        self._refresh_visuals()

    def _adjust_selected_cap(self, delta):
        self.engine.adjust_ring_cap(self.selected_ring_idx, delta)
        self._refresh_visuals()

    def _on_canvas_click_probe(self, event):
        w = self.geo_canvas.winfo_width() or 420
        h = self.geo_canvas.winfo_height() or 400
        cx, cy = w / 2.0, h / 2.0
        scale = min(w, h) * 0.78
        px = max(-0.35, min(0.35, (event.x - cx) / scale))
        py = max(-0.35, min(0.35, (event.y - cy) / scale))
        self._set_slider_value("probe_offset_x", round(px, 3))
        self._set_slider_value("probe_offset_y", round(py, 3))
        self.engine._compute_gravitational_field()
        self._refresh_visuals()

    def _add_slider(self, parent, key, label, lo, hi, res):
        frame = ttk.Frame(parent, style="Card.TFrame")
        frame.pack(fill="x", padx=10, pady=1)
        top = ttk.Frame(frame, style="Card.TFrame")
        top.pack(fill="x")
        ttk.Label(top, text=label).pack(side="left")
        val_lbl = ttk.Label(top, text=f"{getattr(self.engine, key):.3g}", foreground="#38bdf8")
        val_lbl.pack(side="right")

        var = tk.DoubleVar(value=getattr(self.engine, key))

        def on_change(v):
            fval = float(v)
            val_lbl.config(text=f"{fval:.3g}")
            if key == "base_rpm":
                self.engine.set_target_rpm(fval)
            else:
                setattr(self.engine, key, fval)
            if key in ("probe_offset_x", "probe_offset_y", "gravity_scale_exp", "eccentricity"):
                self.engine._compute_gravitational_field()
                if not self.running:
                    self._refresh_visuals()

        scale = tk.Scale(
            frame, from_=lo, to=hi, resolution=res, orient="horizontal",
            variable=var, showvalue=False, bg="#181f2c", fg="#e2e8f0",
            troughcolor="#0f172a", activebackground="#38bdf8", highlightthickness=0,
            sliderlength=14, width=12, command=on_change
        )
        scale.pack(fill="x")
        self.sliders[key] = (var, val_lbl)

    def _set_slider_value(self, key, val):
        var, lbl = self.sliders[key]
        var.set(val)
        lbl.config(text=f"{val:.3g}")
        if key == "base_rpm":
            self.engine.set_target_rpm(val)
        else:
            setattr(self.engine, key, val)

    def _apply_preset(self, name):
        presets = {
            "Balanced Baseline": dict(
                ac_voltage=120.0, ac_freq_hz=60.0, dc_voltage=48.0, base_rpm=180.0,
                eccentricity=0.030, capacitance_uf=25.0, eddy_damping=0.08, coupling_gain=0.60,
                probe_offset_x=0.05, probe_offset_y=0.00, gravity_scale_exp=0.0
            ),
            "Parametric Resonance Spike": dict(
                ac_voltage=220.0, ac_freq_hz=145.0, dc_voltage=60.0, base_rpm=420.0,
                eccentricity=0.055, capacitance_uf=12.0, eddy_damping=0.05, coupling_gain=0.88,
                probe_offset_x=0.06, probe_offset_y=0.02, gravity_scale_exp=0.0
            ),
            "High-Offset Shaker Stress": dict(
                ac_voltage=160.0, ac_freq_hz=85.0, dc_voltage=90.0, base_rpm=680.0,
                eccentricity=0.115, capacitance_uf=40.0, eddy_damping=0.14, coupling_gain=0.75,
                probe_offset_x=0.08, probe_offset_y=0.00, gravity_scale_exp=0.0
            ),
            "Heavy DC Eddy Braking": dict(
                ac_voltage=90.0, ac_freq_hz=50.0, dc_voltage=210.0, base_rpm=500.0,
                eccentricity=0.040, capacitance_uf=50.0, eddy_damping=0.38, coupling_gain=0.70,
                probe_offset_x=0.04, probe_offset_y=-0.03, gravity_scale_exp=0.0
            ),
            "Event Horizon Overdrive (10^11x Sci-Fi Gravity)": dict(
                ac_voltage=420.0, ac_freq_hz=240.0, dc_voltage=180.0, base_rpm=950.0,
                eccentricity=0.125, capacitance_uf=8.0, eddy_damping=0.18, coupling_gain=0.96,
                probe_offset_x=0.05, probe_offset_y=0.00, gravity_scale_exp=11.0
            ),
        }
        cfg = presets.get(name)
        if cfg:
            for k, v in cfg.items():
                self._set_slider_value(k, v)
            self.reset_sim()

    def toggle_run(self):
        self.running = not self.running
        if self.running:
            self.btn_start.config(text="⏸ PAUSE SIM", bg="#f59e0b", fg="#1e1b08")
            self._loop()
        else:
            self.btn_start.config(text="▶ START SIM", bg="#10b981", fg="#06281e")

    def reset_sim(self):
        self.engine.reset_state()
        self.hist_t.clear()
        self.hist_vc_ring0.clear()
        self.hist_vc_ring_mid.clear()
        self.hist_grav_pull.clear()
        self.hist_grav_gr_em.clear()
        self.hist_shaker_force.clear()
        self.hist_max_temp.clear()
        self.log_rows.clear()
        self._sync_ring_power_controls()
        self._record_sample()
        self._refresh_visuals()

    def _toggle_earth_gravity(self):
        self.engine.earth_gravity_enabled = bool(self.earth_g_var.get())
        self.engine._compute_gravitational_field()
        self._refresh_visuals()

    def _on_speed_change(self, v):
        self.sim_speed = max(0.05, min(3.0, float(v)))
        if self.sim_speed < 0.25:
            tag = "Ultra Slow"
        elif self.sim_speed < 0.9:
            tag = "Slow-Mo"
        elif self.sim_speed <= 1.1:
            tag = "Normal"
        else:
            tag = "Fast"
        self.lbl_speed.config(text=f"{self.sim_speed:.2f}x ({tag})")

    def _set_sim_speed(self, val):
        self.speed_var.set(val)
        self._on_speed_change(val)

    def single_step(self, substeps=20):
        for _ in range(substeps):
            self.engine.step(self.base_dt)
        self._record_sample()
        self._refresh_visuals()

    def _loop(self):
        if not self.running:
            return
        scaled_substeps = max(1, int(round(self.base_substeps * self.sim_speed)))
        dt = self.base_dt
        if self.sim_speed < (1.0 / self.base_substeps):
            dt = self.base_dt * (self.sim_speed * self.base_substeps)
        for _ in range(scaled_substeps):
            self.engine.step(dt)
        self._record_sample()
        self._refresh_visuals()
        self.root.after(self.frame_delay_ms, self._loop)

    def _record_sample(self):
        e = self.engine
        mid_idx = min(3, e.num_rings - 1)
        self.hist_t.append(e.t)
        self.hist_vc_ring0.append(e.cap_voltage[0])
        self.hist_vc_ring_mid.append(e.cap_voltage[mid_idx])
        self.hist_grav_pull.append(e.grav_displayed)
        self.hist_grav_gr_em.append(e.grav_gr_em_mag * (10.0 ** e.gravity_scale_exp))
        self.hist_shaker_force.append(e.shaker_force_n)
        max_t = max(e.temp)
        self.hist_max_temp.append(max_t)

        if len(self.hist_t) > self.history_len:
            self.hist_t.pop(0)
            self.hist_vc_ring0.pop(0)
            self.hist_vc_ring_mid.pop(0)
            self.hist_grav_pull.pop(0)
            self.hist_grav_gr_em.pop(0)
            self.hist_shaker_force.pop(0)
            self.hist_max_temp.pop(0)

        self.log_rows.append({
            "time_s": round(e.t, 5),
            "num_rings": e.num_rings,
            "num_ac": e.num_ac_rings,
            "num_dc": e.num_dc_rings,
            "total_caps": e.total_caps,
            "total_ac_power_W": round(e.total_ac_power_w, 1),
            "total_dc_power_W": round(e.total_dc_power_w, 1),
            "real_gravity_m_s2": f"{e.grav_total_real:.6e}",
            "earth_gravity_m_s2": f"{e.earth_grav_y:.5f}",
            "net_gravity_with_earth_m_s2": f"{e.grav_net_with_earth:.6e}",
            "gr_em_gravity_m_s2": f"{e.grav_gr_em_mag:.6e}",
            "scaled_gravity_m_s2": f"{e.grav_displayed:.6e}",
            "gravity_scale_exp": e.gravity_scale_exp,
            "em_to_grav_ratio": f"{e.em_to_grav_ratio:.4e}",
            "ring1_vc_V": round(e.cap_voltage[0], 2),
            "ring_mid_vc_V": round(e.cap_voltage[mid_idx], 2),
            "shaker_force_N": round(e.shaker_force_n, 2),
            "max_temp_C": round(max_t, 2),
            "arc_events": e.arc_events,
            "pebble_mode": e.pebble_mode,
            "pebble_status": e.pebble_status,
            "well_force_N": round(e.well_force_N, 6),
            "well_potential_J": round(e.well_potential_J, 8),
            "pebble_x_m": round(e.pebble_x, 6),
            "pebble_y_m": round(e.pebble_y, 6),
            "pebble_vx_m_s": round(e.pebble_vx, 6),
            "pebble_vy_m_s": round(e.pebble_vy, 6),
            "well_k_eff_N_m": round(e.well_k_eff, 6),
            "well_c_eff_N_s_m": round(e.well_c_eff, 6),
            "well_wall_hits": e.well_wall_hits,
        })

    def _refresh_visuals(self):
        e = self.engine
        max_t = max(e.temp)
        scale_tag = "1x REAL" if e.gravity_scale_exp == 0 else f"10^{e.gravity_scale_exp:.1f}x"
        self.lbl_config_summary.config(
            text=f"Rings: {e.num_rings} ({e.num_ac_rings} AC/{e.num_dc_rings} DC) | Caps: {e.total_caps} | P: {e.total_ac_power_w:.0f}/{e.total_dc_power_w:.0f}W"
        )
        self.lbl_time.config(text=f"Sim Time:       {e.t:7.3f} s")
        self.lbl_grav_real.config(text=f"Real Gravity:   {e.grav_total_real:.3e} m/s²")
        self.lbl_grav_gr.config(text=f"GR EM Term:     {e.grav_gr_em_mag:.3e} m/s²")
        self.lbl_grav_disp.config(text=f"Display ({scale_tag}): {e.grav_displayed:.3e} m/s²")
        if e.earth_gravity_enabled:
            self.lbl_earth_g.config(text=f"Earth Gravity:  {e.earth_grav_y:.2f} m/s² (↓)")
        else:
            self.lbl_earth_g.config(text="Earth Gravity:  OFF")
        self.lbl_ratio.config(text=f"EM/Grav Ratio:  {e.em_to_grav_ratio:.2e} x")
        self.lbl_shaker.config(text=f"Shaker: {e.shaker_force_n:6.1f} N | Peak V: {e.peak_cap_v:5.0f} V")
        self.lbl_temp.config(text=f"Max Temp: {max_t:5.1f} °C | Arcs: {e.arc_events}")
        if hasattr(self, "lbl_well_force"):
            self.lbl_well_force.config(text=f"Well Force: {e.well_force_N:.4f} N | k_eff: {e.well_k_eff:.2f} N/m")
            self.lbl_well_status.config(
                text=f"{e.pebble_mode}: {e.pebble_status} | U: {e.well_potential_J:.5f} J | Hits: {e.well_wall_hits}"
            )

        self._draw_rings_and_gravity()
        self._draw_scopes()
        self._update_table()

    def _draw_rings_and_gravity(self):
        c = self.geo_canvas
        c.delete("all")
        w = c.winfo_width() or 420
        h = c.winfo_height() or 400
        cx, cy = w / 2.0, h / 2.0
        scale = min(w, h) * 0.78

        c.create_line(15, cy, w - 15, cy, fill="#1e293b", dash=(3, 3))
        c.create_line(cx, 15, cx, h - 15, fill="#1e293b", dash=(3, 3))

        e = self.engine

        grid_steps = [-0.24, -0.16, -0.08, 0.0, 0.08, 0.16, 0.24]
        field_vectors = []
        max_f = 1e-30
        for gx_pos in grid_steps:
            for gy_pos in grid_steps:
                if abs(gx_pos) < 1e-4 and abs(gy_pos) < 1e-4:
                    continue
                gx_m, gy_m, gx_e, gy_e = e.compute_gravity_at(gx_pos, gy_pos)
                tx = gx_m + gx_e
                ty = gy_m + gy_e
                mag = math.hypot(tx, ty)
                if mag > max_f:
                    max_f = mag
                field_vectors.append((gx_pos, gy_pos, tx, ty, mag))

        for gx_pos, gy_pos, tx, ty, mag in field_vectors:
            if mag < 1e-30:
                continue
            sx = cx + gx_pos * scale
            sy = cy + gy_pos * scale
            norm = min(1.0, mag / max_f)
            arrow_len = 5.0 + 13.0 * norm
            ux = tx / mag
            uy = ty / mag
            col = "#34d399" if norm > 0.75 else ("#10b981" if norm > 0.45 else "#14532d")
            c.create_line(
                sx, sy, sx + ux * arrow_len, sy + uy * arrow_len,
                fill=col, width=1.2, arrow=tk.LAST, arrowshape=(4, 5, 2)
            )

        # Cyan dashed chamber / containment-well boundary, centered at the origin.
        well_px = e.well_radius_m * scale
        c.create_oval(cx - well_px, cy - well_px, cx + well_px, cy + well_px,
                      outline="#22d3ee", width=2, dash=(7, 4))
        c.create_text(cx + well_px + 5, cy - well_px, anchor="nw",
                      text="EDDY WELL", fill="#67e8f9", font=("Consolas", 8, "bold"))
        pebble_px = cx + e.pebble_x * scale
        pebble_py = cy + e.pebble_y * scale
        c.create_oval(pebble_px - 6, pebble_py - 6, pebble_px + 6, pebble_py + 6,
                      fill="#f8fafc", outline="#22d3ee", width=2)
        c.create_text(pebble_px + 9, pebble_py - 11, anchor="nw",
                      text="PEBBLE", fill="#e2e8f0", font=("Consolas", 7, "bold"))
        if e.well_force_N > 1e-12:
            fscale = min(75.0, 12.0 + 12.0 * math.log10(1.0 + e.well_force_N))
            fn = math.hypot(e.well_force_x, e.well_force_y)
            c.create_line(pebble_px, pebble_py,
                          pebble_px + e.well_force_x / fn * fscale,
                          pebble_py + e.well_force_y / fn * fscale,
                          fill="#22d3ee", width=3, arrow=tk.LAST, arrowshape=(9, 11, 4))
        ring_pts = []
        for i in range(e.num_rings):
            ox, oy = e._ring_center_xy(i)
            rx = cx + ox * scale
            ry = cy + oy * scale
            r_px = e.radii[i] * scale * 0.82
            tilt_aspect = max(0.35, abs(math.cos(e.axis_tilts[i] + 0.35 * math.sin(e.theta[i]))))

            if e.modes[i] == "AC":
                heat_ratio = min(1.0, max(0.0, (e.temp[i] - 25.0) / 180.0))
                if heat_ratio > 0.65:
                    color = "#ef4444"
                elif abs(e.cap_voltage[i]) > 600.0:
                    color = "#f59e0b"
                else:
                    color = "#38bdf8"
            else:
                color = "#c084fc"

            width_px = 2 + min(3, int(abs(e.current[i]) / 25.0))
            if i == self.selected_ring_idx:
                c.create_oval(
                    rx - r_px - 3, ry - r_px * tilt_aspect - 3,
                    rx + r_px + 3, ry + r_px * tilt_aspect + 3,
                    outline="#fef08a", width=1.5, dash=(3, 2)
                )
            c.create_oval(
                rx - r_px, ry - r_px * tilt_aspect,
                rx + r_px, ry + r_px * tilt_aspect,
                outline=color, width=width_px
            )

            mx = rx + r_px * math.cos(e.theta[i])
            my = ry + r_px * tilt_aspect * math.sin(e.theta[i])
            c.create_oval(mx - 3.5, my - 3.5, mx + 3.5, my + 3.5, fill=color, outline="")
            ring_pts.append((mx, my, abs(e.cap_voltage[i])))

        for i in range(e.num_rings - 1):
            mx1, my1, v1 = ring_pts[i]
            mx2, my2, v2 = ring_pts[i + 1]
            if max(v1, v2) > 550.0 and math.hypot(mx1 - mx2, my1 - my2) < 65.0:
                midx = 0.5 * (mx1 + mx2) + (8.0 * math.sin(e.t * 900.0 + i))
                midy = 0.5 * (my1 + my2) + (8.0 * math.cos(e.t * 900.0 - i))
                c.create_line(mx1, my1, midx, midy, mx2, my2, fill="#fef08a", width=2)

        prx = cx + e.probe_offset_x * scale
        pry = cy + e.probe_offset_y * scale
        c.create_oval(prx - 6, pry - 6, prx + 6, pry + 6, fill="#10b981", outline="#ecfdf5", width=1.5)
        c.create_text(prx + 10, pry - 10, anchor="nw", text="PROBE", fill="#34d399", font=("Consolas", 8, "bold"))

        # Draw real Earth gravity vector in bright orange pointing straight down (+Y)
        if e.earth_gravity_enabled:
            earth_len = 72.0
            c.create_line(
                prx, pry, prx, pry + earth_len,
                fill="#fb923c", width=3.5, arrow=tk.LAST, arrowshape=(11, 13, 4)
            )
            c.create_text(
                prx + 8, pry + earth_len - 10, anchor="nw",
                text=f"Earth gravity ({G_EARTH:.2f} m/s²)",
                fill="#fb923c", font=("Consolas", 8, "bold")
            )

        if e.grav_total_real > 1e-30:
            ux = e.grav_vec_x / e.grav_displayed
            uy = e.grav_vec_y / e.grav_displayed
            log_mag = math.log10(max(1e-15, e.grav_displayed))
            vec_len = max(18.0, min(95.0, 55.0 + 5.0 * (log_mag + 10.0)))
            c.create_line(
                prx, pry, prx + ux * vec_len, pry + uy * vec_len,
                fill="#34d399", width=3, arrow=tk.LAST, arrowshape=(10, 12, 4)
            )
            c.create_text(
                prx + ux * vec_len + 6, pry + uy * vec_len + 4, anchor="nw",
                text=f"g = {e.grav_displayed:.2e} m/s²",
                fill="#34d399", font=("Consolas", 8, "bold")
            )

        c.create_text(
            12, 10, anchor="nw", fill="#94a3b8", font=("Segoe UI", 8),
            text="Yellow: Selected | Green: Ring Gravity | Orange: Earth gravity (9.81 m/s² ↓)"
        )

    def _draw_scopes(self):
        c = self.scope_canvas
        c.delete("all")
        w = c.winfo_width() or 500
        h = c.winfo_height() or 720
        pad_x = 58
        panel_h = (h - 36) / 3.0

        mid_num = min(4, self.engine.num_rings)
        scale_label = "Real 1x" if self.engine.gravity_scale_exp == 0 else f"10^{self.engine.gravity_scale_exp:.1f}x"
        panels = [
            (f"CH1: Gravitational Pull at Probe [m/s²] ({scale_label} Emerald) vs GR EM Term (Teal)",
             [(self.hist_grav_pull, "#34d399"), (self.hist_grav_gr_em, "#2dd4bf")], False, True),
            (f"CH2/CH3: Tank Capacitor Voltage [V] (R1 Cyan, R{mid_num} Amber)",
             [(self.hist_vc_ring0, "#38bdf8"), (self.hist_vc_ring_mid, "#f59e0b")], True, False),
            ("CH4/CH5: Centrifugal Shaker Force [N] (Blue) & Peak Ring Temp [°C] (Red)",
             [(self.hist_shaker_force, "#60a5fa"), (self.hist_max_temp, "#ef4444")], False, False),
        ]

        for idx, (title, series_list, bipolar, sci_fmt) in enumerate(panels):
            y0 = 10 + idx * (panel_h + 8)
            y1 = y0 + panel_h
            c.create_rectangle(pad_x, y0 + 18, w - 12, y1 - 6, outline="#1e293b", fill="#0f1520")
            c.create_text(pad_x, y0 + 3, anchor="nw", text=title, fill="#cbd5e1", font=("Segoe UI", 8, "bold"))

            plot_top = y0 + 22
            plot_bot = y1 - 10
            plot_h = max(10.0, plot_bot - plot_top)
            plot_w = max(10.0, (w - 14) - (pad_x + 2))

            all_vals = [v for seq, _ in series_list for v in seq]
            if not all_vals:
                continue

            if bipolar:
                max_abs = max(10.0, max(abs(v) for v in all_vals) * 1.15)
                mid_y = 0.5 * (plot_top + plot_bot)
                c.create_line(pad_x, mid_y, w - 12, mid_y, fill="#1e293b", dash=(2, 2))
                c.create_text(pad_x - 4, plot_top, anchor="ne", text=f"+{max_abs:.0f}", fill="#64748b", font=("Consolas", 8))
                c.create_text(pad_x - 4, plot_bot, anchor="se", text=f"-{max_abs:.0f}", fill="#64748b", font=("Consolas", 8))
                for seq, color in series_list:
                    if len(seq) < 2:
                        continue
                    pts = []
                    for k, val in enumerate(seq):
                        px = pad_x + 2 + (k / max(1, self.history_len - 1)) * plot_w
                        py = mid_y - (val / max_abs) * (0.48 * plot_h)
                        pts.extend([px, py])
                    c.create_line(*pts, fill=color, width=1.8)
            else:
                if sci_fmt:
                    max_val = max(1e-25, max(all_vals) * 1.15)
                    min_val = min(all_vals) * 0.85
                    if max_val - min_val < 1e-30:
                        min_val = 0.0
                    top_txt = f"{max_val:.1e}"
                    bot_txt = f"{min_val:.1e}"
                else:
                    max_val = max(30.0, max(all_vals) * 1.15)
                    min_val = 0.0
                    top_txt = f"{max_val:.0f}"
                    bot_txt = "0"

                c.create_text(pad_x - 4, plot_top, anchor="ne", text=top_txt, fill="#64748b", font=("Consolas", 8))
                c.create_text(pad_x - 4, plot_bot, anchor="se", text=bot_txt, fill="#64748b", font=("Consolas", 8))
                span = max(1e-30, max_val - min_val)
                for seq, color in series_list:
                    if len(seq) < 2:
                        continue
                    pts = []
                    for k, val in enumerate(seq):
                        px = pad_x + 2 + (k / max(1, self.history_len - 1)) * plot_w
                        norm_y = max(0.0, min(1.0, (val - min_val) / span))
                        py = plot_bot - norm_y * (0.92 * plot_h)
                        pts.extend([px, py])
                    c.create_line(*pts, fill=color, width=1.8)

    def _update_table(self):
        e = self.engine
        existing = self.tree.get_children()
        scale_mult = 10.0 ** e.gravity_scale_exp

        if len(existing) > e.num_rings:
            for item in existing[e.num_rings:]:
                self.tree.delete(item)
            existing = self.tree.get_children()

        for i in range(e.num_rings):
            rpm_i = e.omega[i] * 60.0 / (2.0 * math.pi)
            g_ring_disp = e.ring_grav_pull[i] * scale_mult
            vals = (
                f"R{i + 1}",
                e.modes[i],
                f"{e.ac_power_w[i]:.0f}",
                f"{e.dc_power_w[i]:.0f}",
                f"{e.cap_counts[i]}",
                f"{rpm_i:5.1f}",
                f"{e.current[i]:5.1f}",
                f"{e.cap_voltage[i]:6.1f}",
                f"{g_ring_disp:.2e}",
                f"{e.temp[i]:4.0f}",
            )
            if i < len(existing):
                self.tree.item(existing[i], values=vals)
            else:
                self.tree.insert("", "end", values=vals)

    def export_data(self):
        if not self.log_rows:
            messagebox.showinfo("Export", "No simulation samples recorded yet.")
            return
        path = filedialog.asksaveasfilename(
            defaultextension=".csv",
            filetypes=[("CSV Telemetry", "*.csv"), ("JSON Telemetry", "*.json")],
            initialfile="parametric_shaker_gravity_v7_run.csv",
            title="Save Simulation Telemetry",
        )
        if not path:
            return
        try:
            if path.lower().endswith(".json"):
                payload = {
                    "samples": self.log_rows,
                    "containment_well_config": {
                        "well_enabled": self.engine.well_enabled,
                        "pebble_mode": self.engine.pebble_mode,
                        "well_centering_stiffness_N_m": self.engine.well_centering_stiffness,
                        "well_eddy_damping_N_s_m": self.engine.well_eddy_damping,
                        "pebble_mass_kg": self.engine.pebble_mass_kg,
                        "well_radius_m": self.engine.well_radius_m,
                        "wall_hits": self.engine.well_wall_hits,
                    },
                    "per_ring_config": [
                        {
                            "ring": i + 1,
                            "mode": self.engine.modes[i],
                            "ac_power_w": self.engine.ac_power_w[i],
                            "dc_power_w": self.engine.dc_power_w[i],
                            "cap_count": self.engine.cap_counts[i],
                        }
                        for i in range(self.engine.num_rings)
                    ],
                }
                with open(path, "w", encoding="utf-8") as f:
                    json.dump(payload, f, indent=2)
            else:
                with open(path, "w", newline="", encoding="utf-8") as f:
                    writer = csv.DictWriter(f, fieldnames=list(self.log_rows[0].keys()))
                    writer.writeheader()
                    writer.writerows(self.log_rows)
            messagebox.showinfo("Export Complete", f"Saved {len(self.log_rows)} samples to:\n{path}")
        except Exception as exc:
            messagebox.showerror("Export Error", str(exc))


def main():
    root = tk.Tk()
    app = ParametricTeslaShakerApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()
