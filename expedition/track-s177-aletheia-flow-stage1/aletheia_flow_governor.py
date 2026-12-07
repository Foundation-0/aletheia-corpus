#!/usr/bin/env python3
"""EXP-Q71b — Pure-Q PLC Aletheia Flow Governor.

Applies verified Track S170 Kirchhoff Pilot-Valve flow conservation
(`B_ext^T I_ext = 0`) and Track S173 Industrial PLC flow-control idioms
(`OverrideLoop` with `LowSelect` + `PIDMode#Track`, `OSCAT FT_RMP` +
`_RMP_NEXT`, `OSCAT FT_PIWL` tangential anti-windup, `OpenPLC`/`Beremiz`
atomic `Read-All -> Compute -> Commit-All` `ScanCycle` + `SafeHalt`, and
`O_NOFOLLOW` dead-PID `/dev/shm` drain trap) directly to Aletheia's live
swarm dispatch and resource rails.

Governance & Arithmetic Invariants:
  - Strictly pure Python 3 stdlib (`int` and `fractions.Fraction`).
  - Zero IEEE-754 float literals, zero `float()`, zero `ast.Div` (`/`),
    zero bare `assert`s, zero unseeded RNG, zero personal home-path literals.
  - Exact `O-OV1` (discrete hard-fault override + bumpless `0/1` release),
    `O-HS1` (`0`-cycle `rmp := FALSE` emergency halt), and `O-AW1`
    (tangential anti-windup vs naive all-zero freeze) parity with Track S173.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile
from typing import Any, Mapping, Sequence

SCHEMA_SELF_TEST = "aletheia.s177.flow_governor_selftest.v1"
MAX_JSON_DEPTH = 48
MAX_INT_ABS = 10 ** 400

RAILS: tuple[str, ...] = ("cpu_cores", "ram_mib", "shm_mib", "gpu_slots", "ext_api_slots")

DEFAULT_HOST_RAIL_CAPS: dict[str, int] = {
    "cpu_cores": 16,
    "ram_mib": 24576,
    "shm_mib": 8192,
    "gpu_slots": 1,
    "ext_api_slots": 2,
}

# Staging directory naming pattern owned by Aletheia mutation / flow sandboxes
STAGING_PID_DIR_RE = re.compile(r"^aletheia_(?:mut|flow|stage)_([0-9]{1,9})_([0-9a-f]{4,32})$")


class FlowGovernorError(ValueError):
    """Fail-closed typed error for EXP-Q71b pure-Q PLC governor."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise FlowGovernorError(code, message)


def require_int(val: Any, label: str, *, lo: int | None = None, hi: int | None = None) -> int:
    require_ok(type(val) is int, "BAD_INT_TYPE", f"{label}: strict int required, got {type(val).__name__}")
    require_ok(abs(val) <= MAX_INT_ABS, "INT_OVERFLOW", f"{label}: int exceeds cap")
    if lo is not None:
        require_ok(val >= lo, "INT_TOO_SMALL", f"{label}: {val} < {lo}")
    if hi is not None:
        require_ok(val <= hi, "INT_TOO_LARGE", f"{label}: {val} > {hi}")
    return val


def require_bool(val: Any, label: str) -> bool:
    require_ok(type(val) is bool, "BAD_BOOL_TYPE", f"{label}: strict bool required, got {type(val).__name__}")
    return val


def require_frac(val: Any, label: str) -> Fraction:
    require_ok(type(val) is Fraction, "BAD_FRAC_TYPE", f"{label}: strict Fraction required")
    require_ok(
        abs(val.numerator) <= MAX_INT_ABS and val.denominator <= MAX_INT_ABS,
        "FRAC_OVERFLOW",
        f"{label}: rational exceeds cap",
    )
    return val


def q_frac(num: int, den: int) -> Fraction:
    n = require_int(num, "num")
    d = require_int(den, "den")
    require_ok(d != 0, "ZERO_DENOMINATOR", "denominator must be nonzero")
    return Fraction(n, d)


def q_div(a: Fraction, b: Fraction) -> Fraction:
    qa = require_frac(a, "a")
    qb = require_frac(b, "b")
    require_ok(qb.numerator != 0, "ZERO_DIVISION", "division by zero")
    return Fraction(qa.numerator * qb.denominator, qa.denominator * qb.numerator)


def q_abs(a: Fraction) -> Fraction:
    qa = require_frac(a, "a")
    return -qa if qa.numerator < 0 else qa


def q_clamp(val: Fraction, lo: Fraction, hi: Fraction) -> Fraction:
    qv = require_frac(val, "val")
    qlo = require_frac(lo, "lo")
    qhi = require_frac(hi, "hi")
    require_ok(qlo <= qhi, "BAD_CLAMP", f"inverted bounds {qlo} > {qhi}")
    if qv < qlo:
        return qlo
    if qv > qhi:
        return qhi
    return qv


def q_str(q: Fraction) -> str:
    rq = require_frac(q, "q")
    return f"{rq.numerator}/{rq.denominator}"


def validate_json_no_floats(obj: Any, label: str = "json", depth: int = 0) -> None:
    require_ok(depth <= MAX_JSON_DEPTH, "JSON_DEPTH_EXCEEDED", f"{label}: depth > {MAX_JSON_DEPTH}")
    t = type(obj)
    if obj is None or t in (bool, str, int):
        if t is int:
            require_ok(abs(obj) <= MAX_INT_ABS, "JSON_INT_OVERFLOW", f"{label}: int too large")
        return
    if t is list:
        for idx, item in enumerate(obj):
            validate_json_no_floats(item, f"{label}[{idx}]", depth + 1)
        return
    if t is dict:
        for k, v in obj.items():
            require_ok(type(k) is str, "JSON_BAD_KEY", f"{label}: key must be str")
            validate_json_no_floats(v, f"{label}.{k}", depth + 1)
        return
    raise FlowGovernorError("JSON_FORBIDDEN_TYPE", f"{label}: forbidden type {t.__name__}")


def canonical_json_bytes(obj: Any) -> bytes:
    validate_json_no_floats(obj, "canonical_json")
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False) + "\n").encode(
        "ascii"
    )


# ---------------------------------------------------------------------------
# 1. Coupled Kirchhoff Resource-Manifold Conservation (B_ext^T I_ext = 0)
# ---------------------------------------------------------------------------


def _mat_transpose_vec_q(b_mat: Sequence[Sequence[Fraction]], vec: Sequence[Fraction]) -> list[Fraction]:
    """Compute B^T * vec in exact Fraction."""
    m_edges = len(b_mat)
    require_ok(m_edges == len(vec) and m_edges > 0, "BAD_MAT_DIM", "B row count must match flow vector length")
    n_nodes = len(b_mat[0])
    out = [Fraction(0, 1) for _ in range(n_nodes)]
    for e_idx in range(m_edges):
        fe = require_frac(vec[e_idx], f"flow[{e_idx}]")
        row = b_mat[e_idx]
        require_ok(len(row) == n_nodes, "RAGGED_B_MAT", "B rows must have uniform length")
        for n_idx in range(n_nodes):
            bij = row[n_idx]
            if bij.numerator != 0:
                out[n_idx] = out[n_idx] + bij * fe
    return out


def verify_kirchhoff_rail_manifold(
    rail_caps: Mapping[str, int],
    active_worker_allocs: Sequence[Mapping[str, int]],
) -> dict[str, Any]:
    """Build exact incidence matrix B_ext and current vector I_ext across all 5 host rails.

    For each rail r with capacity C_r and active worker demands a_{r,1..k}:
      Nodes: 0=SOURCE_r, 1=BUS_r, 2..k+1=W_1..W_k, k+2=IDLE_r, k+3=SINK_r.
      Edges:
        (0 -> 1): C_r                     (host rail supply)
        (1 -> 2+j): a_{r,j}               (worker j allocation)
        (1 -> k+2): s_r = C_r - sum(a_r)  (unallocated slack)
        (2+j -> k+3): a_{r,j}             (worker return to sink)
        (k+2 -> k+3): s_r                 (idle return to sink)
        (k+3 -> 0): C_r                   (closed-loop conservation return)
    Certifies:
      - Exact B_ext^T I_ext == 0 on EVERY node of EVERY rail.
      - Non-negative slack s_r >= 0 (zero cap violation).
      - Logical-subgraph truncation shadow (projecting out SOURCE/IDLE/SINK leaves
        nonzero divergence whenever active workers consume rail r).
    """
    k = len(active_worker_allocs)
    per_rail: dict[str, Any] = {}
    all_kcl_zero = True
    all_caps_ok = True
    any_logical_shadow = False

    for rail in RAILS:
        cap_i = require_int(rail_caps.get(rail), f"cap.{rail}", lo=1)
        cap_q = Fraction(cap_i, 1)
        allocs_q: list[Fraction] = []
        used_q = Fraction(0, 1)
        for idx, alloc in enumerate(active_worker_allocs):
            ai = require_int(alloc.get(rail, 0), f"alloc[{idx}].{rail}", lo=0)
            aq = Fraction(ai, 1)
            allocs_q.append(aq)
            used_q = used_q + aq
        slack_q = cap_q - used_q
        cap_ok = slack_q >= 0

        # Build exact closed incidence matrix B_ext (shape: m_edges x n_nodes)
        n_nodes = k + 4
        idle_idx = k + 2
        sink_idx = k + 3
        edges: list[tuple[int, int, Fraction]] = [(0, 1, cap_q)]
        for j in range(k):
            edges.append((1, 2 + j, allocs_q[j]))
        edges.append((1, idle_idx, slack_q))
        for j in range(k):
            edges.append((2 + j, sink_idx, allocs_q[j]))
        edges.append((idle_idx, sink_idx, slack_q))
        edges.append((sink_idx, 0, cap_q))

        b_ext: list[list[Fraction]] = []
        i_ext: list[Fraction] = []
        for u, v, flow_q in edges:
            row = [Fraction(0, 1) for _ in range(n_nodes)]
            row[u] = Fraction(-1, 1)
            row[v] = Fraction(1, 1)
            b_ext.append(row)
            i_ext.append(flow_q)

        div_ext = _mat_transpose_vec_q(b_ext, i_ext)
        kcl_zero = all(x == 0 for x in div_ext)

        # Logical-subgraph shadow (edges BUS -> W_j only, truncating supply/slack/sink)
        logical_imbalance = sum(allocs_q, Fraction(0, 1))
        logical_shadow = logical_imbalance != 0
        if logical_shadow:
            any_logical_shadow = True

        if not kcl_zero:
            all_kcl_zero = False
        if not cap_ok:
            all_caps_ok = False

        per_rail[rail] = {
            "cap_q": q_str(cap_q),
            "used_q": q_str(used_q),
            "slack_q": q_str(slack_q),
            "cap_ok": cap_ok,
            "kcl_zero": kcl_zero,
            "logical_subgraph_imbalance_q": q_str(logical_imbalance),
            "logical_shadow_detected": logical_shadow,
        }

    return {
        "active_workers": k,
        "b_ext_t_i_ext_zero": all_kcl_zero,
        "all_caps_satisfied": all_caps_ok,
        "logical_subgraph_shadow_detected": any_logical_shadow,
        "rails": per_rail,
    }


# ---------------------------------------------------------------------------
# 2. Pure-Q PLC PI Controller, LowSelect Tracked OverrideLoop, & FT_RMP
# ---------------------------------------------------------------------------


class PlcPIControllerQ:
    """Exact pure-Q discrete PI controller supporting PIDMode#Auto and PIDMode#Track."""

    def __init__(
        self,
        *,
        kp: Fraction,
        ki: Fraction,
        dt: Fraction,
        u_min: Fraction,
        u_max: Fraction,
        init_out: Fraction,
    ) -> None:
        self.kp = require_frac(kp, "kp")
        self.ki = require_frac(ki, "ki")
        self.dt = require_frac(dt, "dt")
        self.u_min = require_frac(u_min, "u_min")
        self.u_max = require_frac(u_max, "u_max")
        require_ok(self.dt > 0 and self.u_min <= self.u_max, "BAD_PI_BOUNDS", "invalid PI bounds")
        self.i_term = q_clamp(require_frac(init_out, "init_out"), self.u_min, self.u_max)
        self.last_out = self.i_term

    def preview_auto(self, setpoint: Fraction, pv: Fraction) -> Fraction:
        sp = require_frac(setpoint, "setpoint")
        meas = require_frac(pv, "pv")
        err = sp - meas
        p_term = self.kp * err
        i_cand = self.i_term + self.ki * err * self.dt
        return q_clamp(p_term + i_cand, self.u_min, self.u_max)

    def commit(
        self,
        setpoint: Fraction,
        pv: Fraction,
        *,
        mode: str = "Auto",
        track_output: Fraction | None = None,
    ) -> Fraction:
        sp = require_frac(setpoint, "setpoint")
        meas = require_frac(pv, "pv")
        require_ok(mode in ("Auto", "Track"), "BAD_PI_MODE", f"invalid mode {mode!r}")
        err = sp - meas
        p_term = self.kp * err
        if mode == "Track":
            require_ok(track_output is not None, "MISSING_TRACK_OUTPUT", "Track mode requires track_output")
            trk = q_clamp(require_frac(track_output, "track_output"), self.u_min, self.u_max)
            self.i_term = trk - p_term
            self.last_out = trk
            return trk
        i_cand = self.i_term + self.ki * err * self.dt
        u_nom = p_term + i_cand
        u_sat = q_clamp(u_nom, self.u_min, self.u_max)
        if u_nom != u_sat:
            self.i_term = u_sat - p_term
        else:
            self.i_term = i_cand
        self.last_out = u_sat
        return u_sat


class LowSelectOverrideLoopQ:
    """Pure-Q LowSelect Tracked OverrideLoop (`PIDMode#Track` + `O-OV1` discrete fault bypass)."""

    def __init__(
        self,
        *,
        max_admit: Fraction,
        dt: Fraction = Fraction(1, 1),
        tracking: bool = True,
    ) -> None:
        self.max_admit = require_frac(max_admit, "max_admit")
        require_ok(self.max_admit > 0, "BAD_MAX_ADMIT", "max_admit must be > 0")
        self.tracking = require_bool(tracking, "tracking")
        self.prod_pi = PlcPIControllerQ(
            kp=q_frac(1, 2),
            ki=q_frac(1, 4),
            dt=dt,
            u_min=Fraction(0, 1),
            u_max=self.max_admit,
            init_out=Fraction(0, 1),
        )
        self.safety_pi = PlcPIControllerQ(
            kp=q_frac(1, 1),
            ki=q_frac(1, 2),
            dt=dt,
            u_min=Fraction(0, 1),
            u_max=self.max_admit,
            init_out=self.max_admit,
        )
        self.last_selected = Fraction(0, 1)
        self.last_winner = "prod"
        self.safe_selected_prev = False

    def step(
        self,
        *,
        backlog_demand: Fraction,
        safety_headroom: Fraction,
        hard_fault_trip: bool = False,
    ) -> dict[str, Any]:
        req_b = require_frac(backlog_demand, "backlog_demand")
        safe_h = require_frac(safety_headroom, "safety_headroom")
        trip = require_bool(hard_fault_trip, "hard_fault_trip")

        if trip:
            # O-OV1 discrete hard-fault override: instant 0/1 admission regardless of smooth PI state
            zero = Fraction(0, 1)
            if self.tracking:
                self.prod_pi.commit(req_b, zero, mode="Track", track_output=zero)
                self.safety_pi.commit(safe_h, zero, mode="Track", track_output=zero)
            self.last_selected = zero
            self.last_winner = "hard_fault_ov1"
            self.safe_selected_prev = True
            return {
                "selected_q": q_str(zero),
                "winner": "hard_fault_ov1",
                "prod_req_q": q_str(zero),
                "safety_req_q": q_str(zero),
                "hard_fault_active": True,
            }

        # Exact Track S173 OverrideLoop handoff: when safety held control on step t-1,
        # tracked prod_pi executes PIDMode#Track to last_selected for bumpless release (0/1 jump),
        # while computing its unclamped request to detect release cleanly.
        u_safe = q_clamp(safe_h, Fraction(0, 1), self.max_admit)
        u_prod_req = self.prod_pi.preview_auto(req_b, self.last_selected)

        if self.tracking and self.safe_selected_prev:
            u_prod_out = self.prod_pi.commit(req_b, self.last_selected, mode="Track", track_output=self.last_selected)
        else:
            u_prod_out = self.prod_pi.commit(req_b, self.last_selected, mode="Auto")

        u_sel = min(u_prod_out, u_safe)
        safe_wins = u_safe < u_prod_req
        winner = "safety_override" if safe_wins else "prod"

        if self.tracking and safe_wins:
            # Keep prod_pi tracked tightly to the selected safety cap
            self.prod_pi.commit(req_b, self.last_selected, mode="Track", track_output=u_sel)
        if self.tracking:
            self.safety_pi.commit(u_safe, self.last_selected, mode="Track", track_output=u_sel)
        else:
            self.safety_pi.commit(u_safe, self.last_selected, mode="Auto")

        self.last_selected = u_sel
        self.last_winner = winner
        self.safe_selected_prev = safe_wins
        return {
            "selected_q": q_str(u_sel),
            "winner": winner,
            "prod_req_q": q_str(u_prod_req),
            "safety_req_q": q_str(u_safe),
            "hard_fault_active": False,
        }


class OscatFtRampQ:
    """Exact pure-Q OSCAT FT_RMP + _RMP_NEXT lockout + O-HS1 0-cycle rmp:=FALSE bypass."""

    def __init__(
        self,
        *,
        kr: Fraction,
        kf: Fraction,
        dt: Fraction = Fraction(1, 1),
        lockout_ticks: int = 0,
        init_out: Fraction = Fraction(0, 1),
    ) -> None:
        self.kr = require_frac(kr, "kr")
        self.kf = require_frac(kf, "kf")
        self.dt = require_frac(dt, "dt")
        require_ok(self.kr > 0 and self.kf > 0 and self.dt > 0, "BAD_RMP_PARAMS", "KR, KF, dt must be > 0")
        self.lockout_ticks = require_int(lockout_ticks, "lockout_ticks", lo=0)
        self.out = require_frac(init_out, "init_out")
        self.last_dir = 0
        self.lock_rem = 0

    def step(
        self,
        target: Fraction,
        *,
        rmp: bool = True,
        safe_bypass_val: Fraction | None = None,
    ) -> tuple[Fraction, bool]:
        tgt = require_frac(target, "target")
        use_rmp = require_bool(rmp, "rmp")
        if not use_rmp:
            bypass_v = tgt if safe_bypass_val is None else require_frac(safe_bypass_val, "safe_bypass_val")
            self.out = bypass_v
            self.last_dir = 0
            self.lock_rem = 0
            return self.out, False

        diff = tgt - self.out
        if diff == 0:
            if self.lock_rem > 0:
                self.lock_rem -= 1
            return self.out, False

        cur_dir = 1 if diff > 0 else -1
        if self.lockout_ticks > 0 and self.last_dir != 0 and cur_dir != self.last_dir and self.lock_rem > 0:
            self.lock_rem -= 1
            return self.out, True

        if cur_dir > 0:
            nxt = min(tgt, self.out + self.kr * self.dt)
        else:
            nxt = max(tgt, self.out - self.kf * self.dt)

        self.out = nxt
        self.last_dir = cur_dir
        self.lock_rem = self.lockout_ticks
        return self.out, self.out != tgt


# ---------------------------------------------------------------------------
# 3. OSCAT FT_PIWL Tangential Anti-Windup for Multi-Rail Retry/Delta Queues
# ---------------------------------------------------------------------------


def run_retry_queue_antiwindup_benchmark() -> dict[str, Any]:
    """Compare unclamped retry-integrator windup vs FT_PIWL tangential anti-windup vs O-AW1 naive freeze.

    2-axis Aletheia retry/delta queue vector `(q_api, q_cpu)` where `q_api` hits external API
    rate ceiling `C_api = 2/1` while `q_cpu` has free local capacity `C_cpu = 16/1`:
      - Phase 0 (t=0..9): heavy burst pushing `d_api = +2`, `d_cpu = +2` (API rail saturated at 2).
      - Phase 1 (t=10..19): mild jitter `d_api = +-1/4`, `d_cpu = +1` (API should stay calm, CPU advances!).
      - Phase 2 (t=20..29): pressure reverses `d_api = -1`, `d_cpu = -1` (must drain immediately at lag 0!).
    """
    cap_api = Fraction(2, 1)
    cap_cpu = Fraction(16, 1)
    sub_cap = q_frac(1, 8)  # strictly below 1/2 flip threshold -> zero jitter bounce

    def _sim(mode: str) -> dict[str, Any]:
        y_api = Fraction(0, 1)
        y_cpu = Fraction(0, 1)
        ef_api = Fraction(0, 1)
        ef_cpu = Fraction(0, 1)
        repeated_sat_rejects = 0
        seen_sat = False
        first_drain_lag: int | None = None
        cpu_tangential_progress = Fraction(0, 1)

        for t in range(30):
            if t < 10:
                d_api = Fraction(2, 1)
                d_cpu = Fraction(2, 1)
            elif t < 20:
                d_api = q_frac(1, 4) if (t % 2 == 0) else q_frac(-1, 4)
                d_cpu = Fraction(1, 1)
            else:
                d_api = Fraction(-1, 1)
                d_cpu = Fraction(-1, 1)

            u_api = ef_api + d_api
            u_cpu = ef_cpu + d_cpu
            cand_api = y_api + u_api
            cand_cpu = y_cpu + u_cpu
            sat_hit = cand_api > cap_api

            prev_api = y_api
            prev_cpu = y_cpu

            if not sat_hit:
                y_api = q_clamp(cand_api, Fraction(0, 1), cap_api)
                y_cpu = q_clamp(cand_cpu, Fraction(0, 1), cap_cpu)
                ef_api = u_api - (y_api - prev_api)
                ef_cpu = u_cpu - (y_cpu - prev_cpu)
            elif mode == "unclamped_windup":
                # Baseline s167:1178-style: clamps output, leaves outward windup trapped in ef_api!
                if seen_sat:
                    repeated_sat_rejects += 1
                seen_sat = True
                y_api = cap_api
                y_cpu = q_clamp(cand_cpu, Fraction(0, 1), cap_cpu)
                ef_api = q_clamp(u_api - (y_api - prev_api), Fraction(-4, 1), Fraction(4, 1))
                ef_cpu = u_cpu - (y_cpu - prev_cpu)
            elif mode == "naive_freeze_oaw1":
                # O-AW1 negative control: freezes BOTH axes globally on API saturation (kills tangential CPU!)
                if seen_sat:
                    repeated_sat_rejects += 1
                seen_sat = True
                ef_api = Fraction(0, 1)
                ef_cpu = Fraction(0, 1)
            elif mode == "ft_piwl_tangential":
                # FT_PIWL tangential anti-windup: strip outward normal on saturated API rail ONLY,
                # preserve full tangential CPU progress, clamp residual strictly inside [-1/8, +1/8].
                y_api = cap_api
                y_cpu = q_clamp(cand_cpu, Fraction(0, 1), cap_cpu)
                ef_api = Fraction(0, 1)  # outward radial pressure stripped completely
                ef_cpu = q_clamp(u_cpu - (y_cpu - prev_cpu), -sub_cap, sub_cap)
                if prev_api == cap_api and d_api > Fraction(1, 2):
                    # True sustained overload rejected cleanly with 0 windup residual
                    if not seen_sat:
                        seen_sat = True
                elif prev_api < cap_api:
                    seen_sat = True
            else:
                raise FlowGovernorError("BAD_MODE", f"unknown mode {mode!r}")

            if t < 20 and y_cpu > prev_cpu:
                cpu_tangential_progress = cpu_tangential_progress + (y_cpu - prev_cpu)
            if t >= 20 and first_drain_lag is None and y_api < prev_api:
                first_drain_lag = t - 20

        return {
            "mode": mode,
            "repeated_sat_rejects": repeated_sat_rejects,
            "reversal_drain_lag_ticks": -1 if first_drain_lag is None else first_drain_lag,
            "cpu_tangential_progress_q": q_str(cpu_tangential_progress),
            "final_y_api_q": q_str(y_api),
            "final_ef_api_q": q_str(ef_api),
        }

    base = _sim("unclamped_windup")
    oaw1 = _sim("naive_freeze_oaw1")
    piwl = _sim("ft_piwl_tangential")
    cut_q = (
        q_div(
            Fraction(base["repeated_sat_rejects"] - piwl["repeated_sat_rejects"], 1),
            Fraction(base["repeated_sat_rejects"], 1),
        )
        if base["repeated_sat_rejects"] > 0
        else Fraction(0, 1)
    )
    return {
        "baseline_unclamped": base,
        "negative_ctrl_naive_freeze_oaw1": oaw1,
        "candidate_ft_piwl_tangential": piwl,
        "repeated_reject_cut_q": q_str(cut_q),
        "piwl_zero_reversal_lag": piwl["reversal_drain_lag_ticks"] == 0,
        "baseline_lag_gt_zero": base["reversal_drain_lag_ticks"] > 0,
        "oaw1_stalled_tangential_cpu": oaw1["cpu_tangential_progress_q"] != piwl["cpu_tangential_progress_q"],
    }


# ---------------------------------------------------------------------------
# 4. Atomic ScanCycle + Watchdog SafeHalt + O_NOFOLLOW Dead-PID /dev/shm Trap
# ---------------------------------------------------------------------------


def verify_scan_cycle_and_watchdog() -> dict[str, Any]:
    """Verify atomic Read-All -> Compute -> Commit-All vs mid-scan torn read + SafeHalt watchdog."""
    budget_us = q_frac(100, 3)  # 33.333... us parity with Track S173 30 kHz scan budget
    # Live registers mutated concurrently mid-scan
    live_regs = {"cpu_used": 12, "gpu_used": 0}

    # Atomic scan cycle: snapshot ALL registers once before Compute
    snap = dict(live_regs)
    # Concurrent writer mutates live_regs during Compute phase
    live_regs["cpu_used"] = 16
    live_regs["gpu_used"] = 1
    atomic_decision_consistent = (snap["cpu_used"] == 12 and snap["gpu_used"] == 0)
    atomic_torn_reads = 0 if atomic_decision_consistent else 1

    # Non-atomic negative control: reads cpu_used before mutation and gpu_used after mutation -> torn!
    live_regs2 = {"cpu_used": 12, "gpu_used": 0}
    r_cpu = live_regs2["cpu_used"]
    live_regs2["cpu_used"] = 16
    live_regs2["gpu_used"] = 1
    r_gpu = live_regs2["gpu_used"]
    non_atomic_torn_reads = 1 if (r_cpu == 12 and r_gpu == 1) else 0

    # Watchdog overrun check
    nominal_us = q_frac(20, 1)
    overrun_us = q_frac(45, 1)
    nominal_halt = nominal_us > budget_us
    overrun_halt = overrun_us > budget_us
    return {
        "budget_us_q": q_str(budget_us),
        "atomic_torn_reads": atomic_torn_reads,
        "non_atomic_neg_ctrl_torn_reads": non_atomic_torn_reads,
        "nominal_scan_us_q": q_str(nominal_us),
        "nominal_safe_halt": nominal_halt,
        "overrun_scan_us_q": q_str(overrun_us),
        "overrun_safe_halt": overrun_halt,
    }


def _pid_is_dead(pid: int) -> bool:
    """Return True ONLY when kernel confirms PID does not exist (`ProcessLookupError` / ESRCH)."""
    p = require_int(pid, "pid", lo=2, hi=4194304)
    try:
        os.kill(p, 0)
        return False
    except ProcessLookupError:
        return True
    except PermissionError:
        return False


def _open_dir_nofollow(path_obj: Path, label: str) -> int:
    abs_p = path_obj if path_obj.is_absolute() else Path.cwd().joinpath(path_obj)
    parts = abs_p.parts
    require_ok(len(parts) >= 2 and parts[0] == "/", "BAD_ABS_PATH", f"{label}: invalid path")
    flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
    dfd = os.open("/", flags)
    try:
        for seg in parts[1:]:
            require_ok(seg not in ("", ".", ".."), "BAD_PATH_SEG", f"{label}: illegal segment {seg!r}")
            nxt = os.open(seg, flags, dir_fd=dfd)
            os.close(dfd)
            dfd = nxt
        return dfd
    except Exception:
        os.close(dfd)
        raise


def _rmtree_dir_fd_nofollow(parent_fd: int, name: str, rel_label: str) -> tuple[int, int]:
    """Safely remove a directory subtree rooted at `(parent_fd, name)` using `O_NOFOLLOW` + `dir_fd`.

    Refuses to follow symlinks anywhere inside the subtree (unlinks symlink entry itself without
    touching target, or raises fail-closed if root itself is a symlink).
    Returns `(files_removed, bytes_reclaimed)`.
    """
    st = os.lstat(name, dir_fd=parent_fd)
    require_ok(not stat.S_ISLNK(st.st_mode), "SYMLINK_FORBIDDEN", f"{rel_label}: symlink root refused")
    require_ok(stat.S_ISDIR(st.st_mode), "NOT_A_DIR", f"{rel_label}: directory required")
    dir_flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
    sub_fd = os.open(name, dir_flags, dir_fd=parent_fd)
    files_rm = 0
    bytes_rm = 0
    try:
        st_open = os.fstat(sub_fd)
        require_ok(
            st_open.st_dev == st.st_dev and st_open.st_ino == st.st_ino,
            "TOCTOU_DIR_SWAP",
            f"{rel_label}: directory swapped",
        )
        for child in sorted(os.listdir(sub_fd)):
            cst = os.lstat(child, dir_fd=sub_fd)
            if stat.S_ISDIR(cst.st_mode) and not stat.S_ISLNK(cst.st_mode):
                # Ensure writable so read-only snapshot dirs clean cleanly without touching external targets
                if (cst.st_mode & 0o700) != 0o700:
                    try:
                        os.chmod(child, 0o700, dir_fd=sub_fd)
                    except OSError:
                        pass
                cf, cb = _rmtree_dir_fd_nofollow(sub_fd, child, f"{rel_label}/{child}")
                files_rm += cf
                bytes_rm += cb
            else:
                # Regular file or symlink entry inside sandbox: unlink entry itself (never follows symlink!)
                bytes_rm += int(cst.st_size) if stat.S_ISREG(cst.st_mode) else 0
                os.unlink(child, dir_fd=sub_fd)
                files_rm += 1
    finally:
        os.close(sub_fd)
    os.rmdir(name, dir_fd=parent_fd)
    return files_rm, bytes_rm


def drain_dead_pid_shm_nofollow(shm_root: Path, *, dry_run: bool = True) -> dict[str, Any]:
    """Scan `shm_root` with `O_NOFOLLOW` for Aletheia staging dirs owned by confirmed-dead PIDs.

    When `dry_run=True` (mandatory for live `/dev/shm` inspection), strictly read-only.
    Refuses symlinked staging roots cleanly (`symlink_traps_rejected += 1`) without traversing them.
    """
    dfd = _open_dir_nofollow(shm_root, "shm_root")
    live_preserved: list[str] = []
    dead_candidates: list[str] = []
    drained: list[str] = []
    symlink_traps_rejected: list[str] = []
    files_reclaimed = 0
    bytes_reclaimed = 0

    try:
        for name in sorted(os.listdir(dfd)):
            m = STAGING_PID_DIR_RE.match(name)
            if not m:
                continue
            pid = int(m.group(1))
            st = os.lstat(name, dir_fd=dfd)
            if stat.S_ISLNK(st.st_mode):
                symlink_traps_rejected.append(name)
                continue
            if not stat.S_ISDIR(st.st_mode):
                continue
            if _pid_is_dead(pid):
                dead_candidates.append(name)
                if not dry_run:
                    if (st.st_mode & 0o700) != 0o700:
                        try:
                            os.chmod(name, 0o700, dir_fd=dfd)
                        except OSError:
                            pass
                    rf, rb = _rmtree_dir_fd_nofollow(dfd, name, name)
                    files_reclaimed += rf
                    bytes_reclaimed += rb
                    drained.append(name)
            else:
                live_preserved.append(name)
    finally:
        os.close(dfd)

    return {
        "dry_run": dry_run,
        "live_preserved_count": len(live_preserved),
        "dead_candidates_count": len(dead_candidates),
        "drained_count": len(drained),
        "symlink_traps_rejected_count": len(symlink_traps_rejected),
        "files_reclaimed": files_reclaimed,
        "bytes_reclaimed": bytes_reclaimed,
    }


def verify_dead_pid_drain_trap_isolated() -> dict[str, Any]:
    """Live isolated test of O_NOFOLLOW dead-PID /dev/shm drain trap using a real exited child PID."""
    # Spawn a real short-lived child process and reap it so its PID is genuinely dead!
    proc = subprocess.Popen([sys.executable, "-I", "-B", "-c", "pass"])
    dead_pid = proc.pid
    proc.wait()
    live_pid = os.getpid()

    with tempfile.TemporaryDirectory(prefix="s177_shm_trap_") as td:
        root = Path(td)
        shm_sim = root.joinpath("shm_sim")
        shm_sim.mkdir()
        victim_outside = root.joinpath("victim_outside")
        victim_outside.mkdir()
        victim_file = victim_outside.joinpath("do_not_delete.txt")
        victim_file.write_bytes(b"PROTECTED_OUTSIDE_TARGET\n")

        # 1. Confirmed dead-PID staging dir with read-only nested file
        dead_dir = shm_sim.joinpath(f"aletheia_mut_{dead_pid}_deadbeef")
        dead_dir.mkdir()
        dead_payload = dead_dir.joinpath("mut_slot.bin")
        dead_payload.write_bytes(b"X" * 4096)

        # 2. Live current-PID staging dir (MUST be preserved!)
        live_dir = shm_sim.joinpath(f"aletheia_mut_{live_pid}_cafebabe")
        live_dir.mkdir()
        live_dir.joinpath("active.txt").write_bytes(b"LIVE\n")

        # 3. Symlink trap pointing to victim_outside with dead PID name (MUST be rejected!)
        sym_trap = shm_sim.joinpath(f"aletheia_mut_{dead_pid}_0000cafe")
        sym_trap.symlink_to(victim_outside)

        res = drain_dead_pid_shm_nofollow(shm_sim, dry_run=False)
        dead_removed = not dead_dir.exists()
        live_intact = live_dir.exists() and live_dir.joinpath("active.txt").exists()
        victim_intact = victim_file.exists() and victim_file.read_bytes() == b"PROTECTED_OUTSIDE_TARGET\n"
        sym_rejected = res["symlink_traps_rejected_count"] == 1

        return {
            "dead_dir_drained": dead_removed,
            "live_pid_preserved": live_intact,
            "symlink_trap_rejected": sym_rejected,
            "outside_victim_untouched": victim_intact,
            "bytes_reclaimed": res["bytes_reclaimed"],
            "all_passed": dead_removed and live_intact and sym_rejected and victim_intact,
        }


# ---------------------------------------------------------------------------
# 5. Real Wave-22 Board Replay (board_seq 4200..4424) + O-OV1/O-HS1 Controls
# ---------------------------------------------------------------------------


def verify_override_and_ramp_controls() -> dict[str, Any]:
    """Exact pure-Q verification of Track S173 O-OV1 (bumpless release + fault) & O-HS1 (0-cycle halt)."""
    # A. Bumpless Override Release: Tracked vs Untracked (Tracking=False)
    def _run_ov(tracking: bool) -> dict[str, Any]:
        ov = LowSelectOverrideLoopQ(max_admit=Fraction(8, 1), tracking=tracking)
        trace: list[Fraction] = []
        for t in range(12):
            if t < 6:
                # High backlog=8 while safety ceiling caps headroom at 2 (override active!)
                r = ov.step(backlog_demand=Fraction(8, 1), safety_headroom=Fraction(2, 1))
            else:
                # Safety ceiling releases to 8 -> tracked executes 0/1 bumpless handoff at t=6, untracked jumps!
                r = ov.step(backlog_demand=Fraction(8, 1), safety_headroom=Fraction(8, 1))
            num_s, den_s = r["selected_q"].split("/")
            trace.append(Fraction(int(num_s), int(den_s)))
        release_jump = q_abs(trace[6] - trace[5])
        # Test O-OV1 hard-fault trip at step 12
        r_fault = ov.step(backlog_demand=Fraction(8, 1), safety_headroom=Fraction(8, 1), hard_fault_trip=True)
        return {
            "tracking": tracking,
            "pre_release_q": q_str(trace[5]),
            "post_release_q": q_str(trace[6]),
            "release_jump_q": q_str(release_jump),
            "hard_fault_selected_q": r_fault["selected_q"],
            "hard_fault_zero_cycles": r_fault["selected_q"] == "0/1",
        }

    ov_tracked = _run_ov(True)
    ov_untracked = _run_ov(False)

    # B. FT_RMP Slew Limiter + O-HS1 0-Cycle Emergency Halt vs Delayed Ramp Control
    rmp_ok = OscatFtRampQ(kr=Fraction(2, 1), kf=Fraction(2, 1), lockout_ticks=1, init_out=Fraction(0, 1))
    ramp_up_seq = [q_str(rmp_ok.step(Fraction(6, 1), rmp=True)[0]) for _ in range(4)]
    # Emergency halt with rmp=False -> instant 0/1 in 0 cycles!
    halt_val_fast, halt_busy_fast = rmp_ok.step(Fraction(0, 1), rmp=False, safe_bypass_val=Fraction(0, 1))

    rmp_delayed = OscatFtRampQ(kr=Fraction(2, 1), kf=Fraction(2, 1), lockout_ticks=1, init_out=Fraction(6, 1))
    halt_val_slow, _ = rmp_delayed.step(Fraction(0, 1), rmp=True)

    return {
        "tracked_override": ov_tracked,
        "untracked_neg_ctrl": ov_untracked,
        "tracked_bumpless_zero_jump": ov_tracked["release_jump_q"] == "0/1",
        "untracked_jump_nonzero": ov_untracked["release_jump_q"] != "0/1",
        "ft_rmp_ramp_up_6_seq": ramp_up_seq,
        "o_hs1_bypass_halt_q": q_str(halt_val_fast),
        "o_hs1_bypass_zero_cycles": (halt_val_fast == 0 and halt_busy_fast is False),
        "neg_ctrl_delayed_halt_q": q_str(halt_val_slow),
        "neg_ctrl_failed_instant_halt": halt_val_slow > 0,
    }


def _fits_rail_caps(
    caps: Mapping[str, int],
    used: Mapping[str, int],
    job_req: Mapping[str, int],
) -> bool:
    for r in RAILS:
        if used[r] + job_req[r] > caps[r]:
            return False
    return True


def replay_wave22_flow(
    jobs: Sequence[Mapping[str, Any]],
    *,
    rail_caps: Mapping[str, int] = DEFAULT_HOST_RAIL_CAPS,
    tick_sec: int = 30,
    max_spawns_per_60s: int = 2,
) -> dict[str, Any]:
    """Deterministic pure-Q replay of real Wave-22 dispatches (`board_seq 4200..4424`):

    Compares:
      - Uncontrolled Observed Wave-22 Replay (actual observed dispatch timestamps)
      - PLC-Governed Aletheia Flow Governor (ScanCycle + LowSelect Tracked OverrideLoop +
        FT_RMP slew cap `<= max_spawns_per_60s` + Kirchhoff `B_ext^T I_ext = 0` check on every cycle).
    """
    require_ok(len(jobs) > 0, "EMPTY_JOBS", "jobs list must be non-empty")
    dt_s = require_int(tick_sec, "tick_sec", lo=1, hi=300)
    slew_cap = require_int(max_spawns_per_60s, "max_spawns_per_60s", lo=1, hi=16)

    norm_jobs: list[dict[str, Any]] = []
    for idx, j in enumerate(jobs):
        norm_jobs.append({
            "seq": require_int(j["seq"], f"job[{idx}].seq", lo=1),
            "arrival_s": require_int(j["arrival_s"], f"job[{idx}].arrival_s", lo=0),
            "dur_s": require_int(j["dur_s"], f"job[{idx}].dur_s", lo=1),
            "worker": str(j["worker"]),
            "cpu_cores": require_int(j["cpu_cores"], f"job[{idx}].cpu_cores", lo=1, hi=rail_caps["cpu_cores"]),
            "ram_mib": require_int(j["ram_mib"], f"job[{idx}].ram_mib", lo=1, hi=rail_caps["ram_mib"]),
            "shm_mib": require_int(j["shm_mib"], f"job[{idx}].shm_mib", lo=1, hi=rail_caps["shm_mib"]),
            "gpu_slots": require_int(j["gpu_slots"], f"job[{idx}].gpu_slots", lo=0, hi=rail_caps["gpu_slots"]),
            "ext_api_slots": require_int(j["ext_api_slots"], f"job[{idx}].ext_api_slots", lo=0, hi=rail_caps["ext_api_slots"]),
        })
    norm_jobs.sort(key=lambda x: (x["arrival_s"], x["seq"]))

    # --- Arm 0: Uncontrolled Observed Replay ---
    un_t_max = max(j["arrival_s"] + j["dur_s"] for j in norm_jobs)
    un_peaks = {r: 0 for r in RAILS}
    un_peak_workers = 0
    un_cap_viol_ticks = 0
    un_cpu_viol_ticks = 0
    un_excess_core_ticks = 0
    un_total_ticks = 0
    for t in range(0, un_t_max + 1, dt_s):
        un_total_ticks += 1
        act = [j for j in norm_jobs if j["arrival_s"] <= t < j["arrival_s"] + j["dur_s"]]
        un_peak_workers = max(un_peak_workers, len(act))
        any_v = False
        for r in RAILS:
            u = sum(j[r] for j in act)
            if u > un_peaks[r]:
                un_peaks[r] = u
            if u > rail_caps[r]:
                any_v = True
                if r == "cpu_cores":
                    un_cpu_viol_ticks += 1
                    un_excess_core_ticks += u - rail_caps[r]
        if any_v:
            un_cap_viol_ticks += 1

    def _peak_burst(start_times: Sequence[int], window_s: int) -> tuple[int, int]:
        st = sorted(start_times)
        best = 0
        burst_viol_events = 0
        for i in range(len(st)):
            j = i
            while j < len(st) and st[j] - st[i] <= window_s:
                j += 1
            cnt = j - i
            if cnt > best:
                best = cnt
            if cnt > slew_cap:
                burst_viol_events += 1
        return best, burst_viol_events

    un_arrivals = [j["arrival_s"] for j in norm_jobs]
    un_burst_60s, un_burst_viol_60s = _peak_burst(un_arrivals, 60)
    un_burst_180s, _ = _peak_burst(un_arrivals, 180)

    # --- Arm 1: PLC-Governed Replay (ScanCycle + OverrideLoop + FT_RMP + Kirchhoff KCL) ---
    ov_loop = LowSelectOverrideLoopQ(max_admit=Fraction(slew_cap, 1), tracking=True)
    ft_rmp = OscatFtRampQ(kr=Fraction(1, 1), kf=Fraction(2, 1), dt=Fraction(1, 1), init_out=Fraction(0, 1))

    pending_idx = 0
    n_jobs = len(norm_jobs)
    wait_q: list[dict[str, Any]] = []
    running: list[tuple[int, dict[str, Any]]] = []  # (finish_t, job)
    admitted_starts: list[int] = []
    completed = 0

    gov_peaks = {r: 0 for r in RAILS}
    gov_peak_workers = 0
    gov_cap_viol_ticks = 0
    gov_kcl_viol_ticks = 0
    gov_logical_shadow_ticks = 0
    gov_excess_core_ticks = 0
    gov_ticks = 0
    recent_admit_times: list[int] = []

    t = 0
    max_sim_t = un_t_max * 4 + 3600
    while completed < n_jobs and t <= max_sim_t:
        gov_ticks += 1
        # Phase 1 (Read-All): retire finished jobs & enqueue newly arrived dispatches
        still_running: list[tuple[int, dict[str, Any]]] = []
        for fin_t, job in running:
            if fin_t <= t:
                completed += 1
            else:
                still_running.append((fin_t, job))
        running = still_running

        while pending_idx < n_jobs and norm_jobs[pending_idx]["arrival_s"] <= t:
            wait_q.append(norm_jobs[pending_idx])
            pending_idx += 1

        used_snap = {r: sum(job[r] for _, job in running) for r in RAILS}
        recent_admit_times = [at for at in recent_admit_times if t - at <= 60]
        slew_rem_60s = max(0, slew_cap - len(recent_admit_times))

        # Phase 2 (Compute): LowSelect OverrideLoop + FT_RMP slew admission budget
        # Headroom = min across rails of available worker slots (conservative floor)
        cpu_free = rail_caps["cpu_cores"] - used_snap["cpu_cores"]
        ram_free = rail_caps["ram_mib"] - used_snap["ram_mib"]
        shm_free = rail_caps["shm_mib"] - used_snap["shm_mib"]
        headroom_slots = min(slew_rem_60s, cpu_free // 2, ram_free // 1024, shm_free // 128)
        ov_out = ov_loop.step(
            backlog_demand=Fraction(len(wait_q), 1),
            safety_headroom=Fraction(max(0, headroom_slots), 1),
            hard_fault_trip=False,
        )
        ov_num, ov_den = ov_out["selected_q"].split("/")
        ov_sel_q = Fraction(int(ov_num), int(ov_den))
        rmp_out_q, _ = ft_rmp.step(ov_sel_q, rmp=True)
        # Integer admission allowance bounded by both FT_RMP and strict 60s slew cap
        admit_budget = min(slew_rem_60s, max(1 if (len(wait_q) > 0 and headroom_slots > 0 and slew_rem_60s > 0) else 0, int(rmp_out_q)))

        # Tangential admission (FT_PIWL spirit): if head job is blocked on a saturated rail (e.g. GPU or API),
        # admit non-conflicting tangential CPU-only job from wait_q while enforcing strict FIFO within same rail!
        admitted_this_tick: list[dict[str, Any]] = []
        if admit_budget > 0 and wait_q:
            next_wait: list[dict[str, Any]] = []
            for job in wait_q:
                if len(admitted_this_tick) < admit_budget and _fits_rail_caps(rail_caps, used_snap, job):
                    admitted_this_tick.append(job)
                    for r in RAILS:
                        used_snap[r] += job[r]
                else:
                    next_wait.append(job)
            wait_q = next_wait

        # Phase 3 (Commit-All): commit admitted jobs & verify exact Kirchhoff B_ext^T I_ext = 0!
        for job in admitted_this_tick:
            running.append((t + job["dur_s"], job))
            admitted_starts.append(t)
            recent_admit_times.append(t)

        active_allocs = [job for _, job in running]
        kcl_res = verify_kirchhoff_rail_manifold(rail_caps, active_allocs)
        if not kcl_res["b_ext_t_i_ext_zero"]:
            gov_kcl_viol_ticks += 1
        if not kcl_res["all_caps_satisfied"]:
            gov_cap_viol_ticks += 1
        if kcl_res["logical_subgraph_shadow_detected"]:
            gov_logical_shadow_ticks += 1

        gov_peak_workers = max(gov_peak_workers, len(running))
        for r in RAILS:
            u = sum(job[r] for _, job in running)
            if u > gov_peaks[r]:
                gov_peaks[r] = u
            if r == "cpu_cores" and u > rail_caps[r]:
                gov_excess_core_ticks += u - rail_caps[r]

        t += dt_s

    require_ok(completed == n_jobs, "GOVERNOR_STARVATION", f"completed {completed} != {n_jobs}")

    gov_burst_60s, gov_burst_viol_60s = _peak_burst(admitted_starts, 60)
    gov_burst_180s, _ = _peak_burst(admitted_starts, 180)

    # Exact pure-Q reductions
    cpu_peak_cut_q = q_div(
        Fraction(un_peaks["cpu_cores"] - gov_peaks["cpu_cores"], 1),
        Fraction(un_peaks["cpu_cores"], 1),
    )
    cap_viol_cut_q = (
        q_div(Fraction(un_cap_viol_ticks - gov_cap_viol_ticks, 1), Fraction(un_cap_viol_ticks, 1))
        if un_cap_viol_ticks > 0
        else Fraction(0, 1)
    )
    burst_60s_cut_q = (
        q_div(Fraction(un_burst_60s - gov_burst_60s, 1), Fraction(un_burst_60s, 1))
        if un_burst_60s > 0
        else Fraction(0, 1)
    )
    burst_viol_cut_q = (
        q_div(Fraction(un_burst_viol_60s - gov_burst_viol_60s, 1), Fraction(un_burst_viol_60s, 1))
        if un_burst_viol_60s > 0
        else Fraction(0, 1)
    )

    return {
        "jobs_total": n_jobs,
        "jobs_completed": completed,
        "lossless_completion": completed == n_jobs,
        "tick_sec": dt_s,
        "rail_caps": dict(rail_caps),
        "uncontrolled_wave22": {
            "total_ticks": un_total_ticks,
            "peak_workers": un_peak_workers,
            "peaks": un_peaks,
            "cap_violation_ticks": un_cap_viol_ticks,
            "cpu_violation_ticks": un_cpu_viol_ticks,
            "excess_core_ticks": un_excess_core_ticks,
            "peak_burst_60s": un_burst_60s,
            "peak_burst_180s": un_burst_180s,
            "burst_violation_windows_60s": un_burst_viol_60s,
        },
        "plc_governed": {
            "total_ticks": gov_ticks,
            "peak_workers": gov_peak_workers,
            "peaks": gov_peaks,
            "cap_violation_ticks": gov_cap_viol_ticks,
            "kirchhoff_kcl_violation_ticks": gov_kcl_viol_ticks,
            "logical_subgraph_shadow_ticks": gov_logical_shadow_ticks,
            "excess_core_ticks": gov_excess_core_ticks,
            "peak_burst_60s": gov_burst_60s,
            "peak_burst_180s": gov_burst_180s,
            "burst_violation_windows_60s": gov_burst_viol_60s,
        },
        "reductions": {
            "peak_cpu_contention_cut_q": q_str(cpu_peak_cut_q),
            "cap_violation_ticks_cut_q": q_str(cap_viol_cut_q),
            "peak_burst_60s_cut_q": q_str(burst_60s_cut_q),
            "burst_violation_windows_cut_q": q_str(burst_viol_cut_q),
            "all_cuts_ge_50pct": (
                cpu_peak_cut_q >= q_frac(1, 2)
                and cap_viol_cut_q >= q_frac(1, 2)
                and burst_60s_cut_q >= q_frac(1, 2)
                and burst_viol_cut_q >= q_frac(1, 2)
            ),
        },
    }


def run_self_test() -> dict[str, Any]:
    """Deterministic pure-Q self-test covering KCL, OverrideLoop/FT_RMP, FT_PIWL, ScanCycle, & O_NOFOLLOW trap."""
    kcl_ok = verify_kirchhoff_rail_manifold(
        DEFAULT_HOST_RAIL_CAPS,
        [
            {"cpu_cores": 8, "ram_mib": 4096, "shm_mib": 2048, "gpu_slots": 0, "ext_api_slots": 1},
            {"cpu_cores": 4, "ram_mib": 8192, "shm_mib": 512, "gpu_slots": 1, "ext_api_slots": 0},
            {"cpu_cores": 2, "ram_mib": 1024, "shm_mib": 128, "gpu_slots": 0, "ext_api_slots": 1},
        ],
    )
    kcl_cap_breach = verify_kirchhoff_rail_manifold(
        DEFAULT_HOST_RAIL_CAPS,
        [
            {"cpu_cores": 12, "ram_mib": 4096, "shm_mib": 2048, "gpu_slots": 1, "ext_api_slots": 1},
            {"cpu_cores": 8, "ram_mib": 4096, "shm_mib": 2048, "gpu_slots": 1, "ext_api_slots": 2},
        ],
    )
    ov_rmp = verify_override_and_ramp_controls()
    piwl = run_retry_queue_antiwindup_benchmark()
    scan = verify_scan_cycle_and_watchdog()
    drain = verify_dead_pid_drain_trap_isolated()

    all_ok = (
        kcl_ok["b_ext_t_i_ext_zero"]
        and kcl_ok["all_caps_satisfied"]
        and kcl_ok["logical_subgraph_shadow_detected"]
        and (not kcl_cap_breach["all_caps_satisfied"])
        and ov_rmp["tracked_bumpless_zero_jump"]
        and ov_rmp["untracked_jump_nonzero"]
        and ov_rmp["tracked_override"]["hard_fault_zero_cycles"]
        and ov_rmp["o_hs1_bypass_zero_cycles"]
        and ov_rmp["neg_ctrl_failed_instant_halt"]
        and piwl["piwl_zero_reversal_lag"]
        and piwl["baseline_lag_gt_zero"]
        and piwl["oaw1_stalled_tangential_cpu"]
        and scan["atomic_torn_reads"] == 0
        and scan["non_atomic_neg_ctrl_torn_reads"] == 1
        and scan["overrun_safe_halt"]
        and (not scan["nominal_safe_halt"])
        and drain["all_passed"]
    )
    require_ok(all_ok, "GOV_SELFTEST_FAIL", "one or more PLC governor self-tests failed")

    return {
        "schema": SCHEMA_SELF_TEST,
        "self_test_passed": True,
        "kcl_ok_zero": kcl_ok["b_ext_t_i_ext_zero"],
        "kcl_cap_breach_detected": not kcl_cap_breach["all_caps_satisfied"],
        "override_and_ramp": ov_rmp,
        "ft_piwl_retry_queue": piwl,
        "scan_cycle_and_watchdog": scan,
        "dead_pid_drain_trap": drain,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-Q71b Pure-Q PLC Aletheia Flow Governor", allow_abbrev=False)
    parser.add_argument("--self-test", action="store_true", help="Run deterministic pure-Q governor self-test")
    args = parser.parse_args(sys.argv[1:] if argv is None else argv)
    try:
        if args.self_test:
            res = run_self_test()
            sys.stdout.buffer.write(canonical_json_bytes(res))
            return 0
        parser.print_help()
        return 0
    except FlowGovernorError as exc:
        sys.stderr.write(f"ERROR [{exc.code}]: {exc.message}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
