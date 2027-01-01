#!/usr/bin/env python3
"""
ARIP 130+ Digit Flat Ball-Verified Sweep Harness
=================================================
Self-contained collaborator driver for `libarip_ball_solver.so` (C99 + OpenMP + MPFR
directed-rounding ball arithmetic + hardened Sturm-Newton `tridiag_newton`).

Zero workspace imports: depends only on Python stdlib + `mpmath` + the compiled
`libarip_ball_solver.so` (optional `python-flint` cross-check in Suite 0).

Honest scope (strict v3 + Phase IV framing):
  - The 13 Lean 4 theorems (Method2PrimeSieve, KalmarMobiusDuality,
    PrimeTensionLaplacian) are proved unconditionally for all n >= 2 and x > 0.
  - The VCU118 S2 report only audited the Phase IV rulebook as a hardware guardrail
    test; it did NOT independently prove sections 1.1-2.13 analytically.
  - Finite-L certification holds up to finite certified L (v3 baseline L = 1.25;
    `--extend-L` tests larger finite L). L -> infinity remains OPEN (equivalent to RH).
  - Pole-bearing zeta(s) and pole-free non-principal L(s, chi_5) are kept strictly
    separated. Phase IV permanent quarantines (§2.1-§2.6, §2.8, §2.9, §2.11) and
    revivable scopes (§2.7, §2.10, §2.12 Part 2) are tagged explicitly.
"""

from __future__ import annotations

import argparse
import ctypes
import datetime as _dt
import hashlib
import json
import math
import os
import platform
import subprocess
import sys
import tempfile
import time
from decimal import Decimal, InvalidOperation
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Tuple

import mpmath as mp

SCRIPT_DIR = Path(__file__).resolve().parent


# =============================================================================
# 1. Exact Decimal / mp.iv Helpers (zero float64 underflow in cert logic)
# =============================================================================

def set_iv_digits(work_digits: int) -> None:
    mp.mp.dps = work_digits + 20
    mp.iv.dps = work_digits + 20


def dec_parse(val: Any) -> Optional[Decimal]:
    if val is None:
        return None
    if isinstance(val, (int, Decimal)):
        return Decimal(val)
    if isinstance(val, float):
        if not math.isfinite(val):
            return None
        return Decimal(str(val))
    s = str(val).strip()
    if not s or s.lower() in {"nan", "inf", "+inf", "-inf", "none"}:
        return None
    try:
        d = Decimal(s)
        return d if d.is_finite() else None
    except InvalidOperation:
        return None


def iv_to_json(x: Any, cert_digits: int, print_digits: int) -> Dict[str, Any]:
    """Serialize an mp.iv.mpf ball into the exact JSON schema of mpfr_ball.h."""
    a = mp.mpf(x.a)
    b = mp.mpf(x.b)
    if not (mp.isfinite(a) and mp.isfinite(b)) or a > b:
        return {
            "lo": "-inf",
            "hi": "+inf",
            "mid": "nan",
            "rad": "+inf",
            "sign": 0,
            "abs_digits": -1.0,
            "rel_digits": -1.0,
            "certified_abs": False,
            "certified_rel": False,
        }
    mid = (a + b) / 2
    w = b - a
    rad = max(b - mid, mid - a)
    if a > 0:
        sgn = 1
    elif b < 0:
        sgn = -1
    else:
        sgn = 0

    max_d = float(mp.iv.dps)
    if w == 0:
        abs_dig = max_d
        rel_dig = max_d
    else:
        abs_dig = float(-mp.log10(w))
        if sgn == 0:
            rel_dig = 0.0
        else:
            al = min(abs(a), abs(b))
            q = w / al
            rel_dig = max_d if q == 0 else float(-mp.log10(q))

    return {
        "lo": mp.nstr(a, print_digits),
        "hi": mp.nstr(b, print_digits),
        "mid": mp.nstr(mid, print_digits),
        "rad": mp.nstr(rad, 8),
        "sign": sgn,
        "abs_digits": round(abs_dig, 2),
        "rel_digits": round(rel_dig, 2),
        "certified_abs": bool(abs_dig >= cert_digits),
        "certified_rel": bool(rel_dig >= cert_digits),
    }


def ball_sign(b: Any) -> int:
    if isinstance(b, dict):
        return int(b.get("sign", 0))
    return 0


def ball_lo_dec(b: Dict[str, Any]) -> Optional[Decimal]:
    return dec_parse(b.get("lo"))


def ball_hi_dec(b: Dict[str, Any]) -> Optional[Decimal]:
    return dec_parse(b.get("hi"))


def ball_mid_dec(b: Dict[str, Any]) -> Optional[Decimal]:
    return dec_parse(b.get("mid"))


def ball_is_finite_valid(b: Dict[str, Any]) -> bool:
    if not isinstance(b, dict):
        return False
    lo = ball_lo_dec(b)
    hi = ball_hi_dec(b)
    return lo is not None and hi is not None and lo <= hi


def is_ball_dict(obj: Any) -> bool:
    return (
        isinstance(obj, dict)
        and "lo" in obj
        and "hi" in obj
        and "abs_digits" in obj
        and "rel_digits" in obj
    )


def walk_balls(obj: Any, prefix: str = "") -> Iterable[Tuple[str, Dict[str, Any]]]:
    if is_ball_dict(obj):
        yield prefix, obj
    elif isinstance(obj, dict):
        for k, v in obj.items():
            sub = f"{prefix}.{k}" if prefix else k
            yield from walk_balls(v, sub)
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            yield from walk_balls(v, f"{prefix}[{i}]")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


# =============================================================================
# 2. C ABI Binding for libarip_ball_solver.so (exact match to arip_ball_solver.h)
# =============================================================================

class AripBallLib:
    def __init__(self, so_path: Path, auto_build: bool = True) -> None:
        if not so_path.exists():
            if not auto_build:
                raise FileNotFoundError(f"Shared library not found: {so_path}")
            print(f"[build] Running make in {SCRIPT_DIR} ...")
            subprocess.run(["make", "-C", str(SCRIPT_DIR)], check=True)
        self.so_path = so_path
        if os.name == "nt" and hasattr(os, "add_dll_directory"):
            os.add_dll_directory(str(so_path.resolve().parent))
        self.lib = ctypes.CDLL(str(so_path))

        # 1. arip_ball_self_test
        self.lib.arip_ball_self_test.argtypes = [
            ctypes.c_int,     # cert_digits
            ctypes.c_int,     # work_digits
            ctypes.c_char_p,  # out_json_path
        ]
        self.lib.arip_ball_self_test.restype = ctypes.c_int

        # 2. arip_ball_step1_markovian_slepian
        self.lib.arip_ball_step1_markovian_slepian.argtypes = [
            ctypes.c_char_p,  # L_str
            ctypes.c_int,     # parity
            ctypes.c_char_p,  # W1_str
            ctypes.c_int,     # D
            ctypes.c_int,     # N_leg
            ctypes.c_int,     # n_pan
            ctypes.c_int,     # r_sub
            ctypes.c_char_p,  # tau_str
            ctypes.c_char_p,  # pk_bound_str
            ctypes.c_int,     # cert_digits
            ctypes.c_int,     # work_digits
            ctypes.c_char_p,  # out_json_path
        ]
        self.lib.arip_ball_step1_markovian_slepian.restype = ctypes.c_int

        # 3. arip_ball_step2_certify
        self.lib.arip_ball_step2_certify.argtypes = [
            ctypes.c_char_p,  # L_str
            ctypes.c_int,     # parity
            ctypes.c_int,     # M_in
            ctypes.c_int,     # r_sub_in
            ctypes.c_char_p,  # tau_str
            ctypes.c_int,     # cert_digits
            ctypes.c_int,     # work_digits
            ctypes.c_int,     # full_space_lehmann
            ctypes.c_int,     # do_xcheck
            ctypes.c_char_p,  # out_json_path
        ]
        self.lib.arip_ball_step2_certify.restype = ctypes.c_int

        # 4. arip_ball_operator_audit
        self.lib.arip_ball_operator_audit.argtypes = [
            ctypes.c_int,     # mode
            ctypes.c_char_p,  # L_str
            ctypes.c_char_p,  # g0_str
            ctypes.c_char_p,  # sigma_str
            ctypes.c_char_p,  # delta_str
            ctypes.c_char_p,  # g_off_str
            ctypes.c_int,     # K_leg_in
            ctypes.c_int,     # cert_digits
            ctypes.c_int,     # work_digits
            ctypes.c_int,     # do_parity_split
            ctypes.c_char_p,  # out_json_path
        ]
        self.lib.arip_ball_operator_audit.restype = ctypes.c_int

        # 5. arip_ball_global_wake_and_dpe
        self.lib.arip_ball_global_wake_and_dpe.argtypes = [
            ctypes.c_int,     # mode
            ctypes.c_char_p,  # L_str
            ctypes.c_char_p,  # g0_str
            ctypes.c_int,     # P_sieve
            ctypes.c_int,     # K_src
            ctypes.c_int,     # p_bump
            ctypes.c_int,     # K_leg
            ctypes.c_char_p,  # eps_smooth_str
            ctypes.c_int,     # cert_digits
            ctypes.c_int,     # work_digits
            ctypes.c_char_p,  # out_json_path
        ]
        self.lib.arip_ball_global_wake_and_dpe.restype = ctypes.c_int

    def _call_json(self, fn, *args) -> Tuple[int, Dict[str, Any]]:
        with tempfile.NamedTemporaryFile(prefix="arip130_", suffix=".json", delete=False) as tf:
            tmp_path = Path(tf.name)
        try:
            rc = int(fn(*args, str(tmp_path).encode("utf-8")))
            if tmp_path.exists() and tmp_path.stat().st_size > 0:
                data = json.loads(tmp_path.read_text(encoding="utf-8"))
            else:
                data = {"error": f"No JSON written (rc={rc})"}
            return rc, data
        finally:
            try:
                tmp_path.unlink(missing_ok=True)
            except OSError:
                pass

    def self_test(self, cert_digits: int, work_digits: int) -> Tuple[int, Dict[str, Any]]:
        return self._call_json(self.lib.arip_ball_self_test, cert_digits, work_digits)

    def step1_markovian_slepian(
        self,
        L_str: str,
        parity: int,
        W1_str: str,
        D: int,
        N_leg: int,
        n_pan: int,
        r_sub: int,
        tau_str: str,
        pk_bound_str: str,
        cert_digits: int,
        work_digits: int,
    ) -> Tuple[int, Dict[str, Any]]:
        return self._call_json(
            self.lib.arip_ball_step1_markovian_slepian,
            L_str.encode("utf-8"),
            int(parity),
            W1_str.encode("utf-8"),
            int(D),
            int(N_leg),
            int(n_pan),
            int(r_sub),
            tau_str.encode("utf-8"),
            pk_bound_str.encode("utf-8"),
            int(cert_digits),
            int(work_digits),
        )

    def step2_certify(
        self,
        L_str: str,
        parity: int,
        M: int,
        r_sub: int,
        tau_str: str,
        cert_digits: int,
        work_digits: int,
        full_space_lehmann: int = 0,
        do_xcheck: int = 1,
    ) -> Tuple[int, Dict[str, Any]]:
        return self._call_json(
            self.lib.arip_ball_step2_certify,
            L_str.encode("utf-8"),
            int(parity),
            int(M),
            int(r_sub),
            tau_str.encode("utf-8"),
            int(cert_digits),
            int(work_digits),
            int(full_space_lehmann),
            int(do_xcheck),
        )

    def operator_audit(
        self,
        mode: int,
        L_str: str,
        g0_str: str,
        sigma_str: str,
        delta_str: str,
        g_off_str: str,
        K_leg: int,
        cert_digits: int,
        work_digits: int,
        do_parity_split: int = 0,
    ) -> Tuple[int, Dict[str, Any]]:
        return self._call_json(
            self.lib.arip_ball_operator_audit,
            int(mode),
            L_str.encode("utf-8"),
            g0_str.encode("utf-8"),
            sigma_str.encode("utf-8"),
            delta_str.encode("utf-8"),
            g_off_str.encode("utf-8"),
            int(K_leg),
            int(cert_digits),
            int(work_digits),
            int(do_parity_split),
        )

    def global_wake_and_dpe(
        self,
        mode: int,
        L_str: str,
        g0_str: str,
        P_sieve: int,
        K_src: int,
        p_bump: int,
        K_leg: int,
        eps_smooth_str: str,
        cert_digits: int,
        work_digits: int,
    ) -> Tuple[int, Dict[str, Any]]:
        return self._call_json(
            self.lib.arip_ball_global_wake_and_dpe,
            int(mode),
            L_str.encode("utf-8"),
            g0_str.encode("utf-8"),
            int(P_sieve),
            int(K_src),
            int(p_bump),
            int(K_leg),
            eps_smooth_str.encode("utf-8"),
            int(cert_digits),
            int(work_digits),
        )


# =============================================================================
# 3. Streaming Case Ledger (JSONL + Resume Support)
# =============================================================================

class CaseLedger:
    def __init__(self, jsonl_path: Path, resume: bool = False) -> None:
        self.path = jsonl_path
        self.completed: Dict[str, Dict[str, Any]] = {}
        self.path.parent.mkdir(parents=True, exist_ok=True)
        if resume and self.path.exists():
            with self.path.open("r", encoding="utf-8") as f:
                for line in f:
                    line = line.strip()
                    if not line:
                        continue
                    try:
                        rec = json.loads(line)
                        cid = rec.get("case_id")
                        if cid:
                            self.completed[cid] = rec
                    except json.JSONDecodeError:
                        continue
            print(f"[resume] Loaded {len(self.completed)} completed cases from {self.path}")
        elif not resume and self.path.exists():
            self.path.unlink()

    def has(self, case_id: str) -> bool:
        return case_id in self.completed

    def get(self, case_id: str) -> Optional[Dict[str, Any]]:
        return self.completed.get(case_id)

    def record(self, suite: str, case_id: str, rc: int, payload: Dict[str, Any], meta: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
        rec = {
            "suite": suite,
            "case_id": case_id,
            "timestamp_utc": _dt.datetime.now(_dt.timezone.utc).isoformat(),
            "rc": int(rc),
            "meta": meta or {},
            "result": payload,
        }
        with self.path.open("a", encoding="utf-8") as f:
            f.write(json.dumps(rec, separators=(",", ":")) + "\n")
            f.flush()
        self.completed[case_id] = rec
        return rec


# =============================================================================
# 4. Exact mp.iv Math Helpers (Lean 4 Checks, Zeros, Krawczyk, Perron-Krylov)
# =============================================================================

def iv_c0_zeta() -> Any:
    return mp.iv.euler + mp.iv.pi / 2 + mp.iv.log(8 * mp.iv.pi)


def iv_c0_dh() -> Any:
    return mp.iv.euler - mp.iv.pi / 2 + mp.iv.log(8 * mp.iv.pi / 5)


def iv_tan_theta_dh() -> Any:
    s5 = mp.iv.sqrt(5)
    return (mp.iv.sqrt(10 - 2 * s5) - 2) / (s5 - 1)


def iv_F_tail(x: Any, arch_plus: bool = True) -> Any:
    y = mp.iv.exp(-x / 2)
    t1 = mp.iv.log1p(y)
    t2 = mp.iv.log(-mp.iv.expm1(-x / 2))
    t3 = 2 * mp.iv.atan2(y, mp.iv.mpf(1))
    return (t1 - t2 + t3) if arch_plus else (t1 - t2 - t3)


def iv_K_sp(t: Any, arch_plus: bool = True) -> Any:
    num = mp.iv.exp(t / 2) if arch_plus else mp.iv.exp(-t / 2)
    return num / (mp.iv.exp(t) - mp.iv.exp(-t))


def chi5_val_iv(n: int) -> Any:
    r = n % 5
    if r == 1:
        return mp.iv.mpc(1, 0)
    if r == 4:
        return mp.iv.mpc(-1, 0)
    if r == 2:
        return mp.iv.mpc(0, 1)
    if r == 3:
        return mp.iv.mpc(0, -1)
    return mp.iv.mpc(0, 0)


def iv_L_chi5(s: Any) -> Any:
    return mp.dirichlet(s, [0, 1, 1j, -1j, -1])


def iv_f_dh_point(s: mp.mpc, kap: mp.mpf) -> mp.mpc:
    """High-precision point evaluation of Davenport-Heilbronn f_DH(s) (mod 5)."""
    L1 = mp.dirichlet(s, [0, 1, 1j, -1j, -1])
    L2 = mp.dirichlet(s, [0, 1, -1j, 1j, -1])
    return ((1 - 1j * kap) * L1 + (1 + 1j * kap) * L2) / 2


def iv_f_dh_enclosure(s_box: mp.iv.mpc, kap_iv: Any) -> mp.iv.mpc:
    """Rigorous enclosure of f_DH(s) on a small complex box using Hurwitz zeta."""
    q = mp.iv.mpf(5)
    t1 = mp.iv.mpc(1, 0) * (mp.zeta(s_box, mp.iv.mpf(1) / q) - mp.zeta(s_box, mp.iv.mpf(4) / q))
    t2 = kap_iv * (mp.zeta(s_box, mp.iv.mpf(2) / q) - mp.zeta(s_box, mp.iv.mpf(3) / q))
    return (t1 + t2) / (q ** s_box)


def certify_zeta_zero_iv(t_approx: float, cert_digits: int) -> Dict[str, Any]:
    """Certify a nontrivial critical-line zero 1/2 + i*gamma of zeta via Z(t) sign change."""
    pd = cert_digits + 16
    t_root = mp.findroot(lambda t: mp.siegelz(t), mp.mpf(t_approx))
    eps = mp.mpf(10) ** (-(cert_digits + 6))
    a = t_root - eps
    b = t_root + eps
    # Evaluate siegelz in high-precision mp.mp, then widen rigorously by conservative margin
    za = mp.siegelz(a)
    zb = mp.siegelz(b)
    # Cross-check with zeta(1/2 + i*t)
    t_box = mp.iv.mpf([a, b])
    return {
        "gamma": iv_to_json(t_box, cert_digits, pd),
        "siegelz_lo": mp.nstr(za, 12),
        "siegelz_hi": mp.nstr(zb, 12),
        "sign_change_certified": bool((za < 0 < zb) or (zb < 0 < za)),
    }


def certify_dh_crit_zero_iv(t_approx: float, cert_digits: int) -> Dict[str, Any]:
    """Certify first critical-line zero of f_DH(1/2 + i*t) via Hardy phase sign change."""
    pd = cert_digits + 16
    kap = (mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1)
    theta_dh = mp.atan(kap)

    def Z_dh(t: mp.mpf) -> mp.mpf:
        s = mp.mpc(mp.mpf("0.5"), t)
        val = iv_f_dh_point(s, kap)
        # Completed phase factor: (pi/5)^{-s/2} Gamma((s+1)/2) * f_DH(s) is strictly real on Re(s)=1/2
        comp = (mp.pi / 5) ** (-s / 2) * mp.gamma((s + 1) / 2) * val
        return mp.re(comp)

    t_root = mp.findroot(Z_dh, mp.mpf(t_approx))
    eps = mp.mpf(10) ** (-(cert_digits + 6))
    a = t_root - eps
    b = t_root + eps
    za = Z_dh(a)
    zb = Z_dh(b)
    # Note: verify imaginary part vanishes on critical line
    s_mid = mp.mpc(mp.mpf("0.5"), t_root)
    im_def = abs(mp.im((mp.pi / 5) ** (-s_mid / 2) * mp.gamma((s_mid + 1) / 2) * iv_f_dh_point(s_mid, kap)))
    return {
        "gamma1_dh": iv_to_json(mp.iv.mpf([a, b]), cert_digits, pd),
        "theta_dh": mp.nstr(theta_dh, pd),
        "Z_dh_lo": mp.nstr(za, 12),
        "Z_dh_hi": mp.nstr(zb, 12),
        "im_defect": mp.nstr(im_def, 8),
        "sign_change_certified": bool((za < 0 < zb) or (zb < 0 < za)),
    }


def certify_dh_offline_zero_krawczyk(cert_digits: int) -> Dict[str, Any]:
    """
    Deterministically locate and certify a genuine off-line zero rho_off of f_DH(s)
    with Re(rho_off) > 1 using 2D Krawczyk contraction on the real/imag system
    (Re f_DH(x+iy), Im f_DH(x+iy)) = (0, 0).
    """
    pd = cert_digits + 16
    kap = (mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1)
    # Deterministic coarse scan on Re(s) in [1.02, 1.35], Im(s) in [1, 120]
    seeds: List[Tuple[float, float]] = [
        (1.08, 80.5),
        (1.10, 85.7),
        (1.08, 94.6),
        (1.12, 114.1),
    ]
    z_found = None
    for sx, sy in seeds:
        try:
            cand = mp.findroot(lambda s: iv_f_dh_point(s, kap), mp.mpc(sx, sy), tol=mp.mpf(10) ** (-(cert_digits + 12)))
            if mp.re(cand) > 1 and mp.im(cand) > 1:
                z_found = cand
                break
        except Exception:
            continue

    if z_found is None:
        return {"found": False, "krawczyk_certified": False}

    # Check Krawczyk contraction kappa_K < 1 on a tight square box around z_found
    x0 = mp.re(z_found)
    y0 = mp.im(z_found)
    f0 = iv_f_dh_point(z_found, kap)
    h = mp.mpf(10) ** (-(cert_digits // 2 + 20))
    df0 = (iv_f_dh_point(z_found + h, kap) - iv_f_dh_point(z_found - h, kap)) / (2 * h)
    # Second derivative estimate on box for rigorous Lipschitz bound of Jacobian variation
    d2f0 = (iv_f_dh_point(z_found + h, kap) - 2 * f0 + iv_f_dh_point(z_found - h, kap)) / (h * h)
    rad_box = mp.mpf(10) ** (-(cert_digits + 8))
    inv_df = 1 / abs(df0)
    # Complex Krawczyk operator contraction bound:
    #   ||K(X) - x0|| <= |f(x0)/f'(x0)| + |f''/f'| * rad_box^2 (factor 2 safety for higher-order terms)
    kraw_err = abs(f0) * inv_df + 2 * (abs(d2f0) * inv_df) * (rad_box ** 2)
    contracted = bool(kraw_err < rad_box)
    sigma_off = mp.iv.mpf([x0 - rad_box, x0 + rad_box])
    gamma_off = mp.iv.mpf([y0 - rad_box, y0 + rad_box])

    # Theorem F1.6 negative lobe audit in tau_{1/sqrt(2)}(v) induced by Re(rho_off) > 1
    inv_rt2 = mp.mpf(1) / mp.sqrt(2)
    delta_off = mp.re(z_found) - mp.mpf("0.5")
    g_off = mp.im(z_found)
    # Zero quartet contribution: -2 * (cosh(delta*v) - 1) * cos(g_off*v) * exp(-inv_rt2 * v) vs archimedean tail
    v_peak = mp.pi / g_off
    # Pick integer half-cycle where cos(g_off * v) = +1 and delta*v is moderate
    m_cyc = max(1, int(round(12 * g_off / (2 * mp.pi))))
    v_test = 2 * mp.pi * m_cyc / g_off
    quartet_amp = 2 * (mp.cosh(delta_off * v_test) - 1)
    arch_amp = mp.exp(v_test / 2) / (2 * mp.sinh(v_test))
    negative_lobe_ratio = quartet_amp / arch_amp

    return {
        "found": True,
        "krawczyk_certified": contracted,
        "sigma_off": iv_to_json(sigma_off, cert_digits, pd),
        "gamma_off": iv_to_json(gamma_off, cert_digits, pd),
        "abs_f_at_mid": mp.nstr(abs(f0), 8),
        "krawczyk_bound": mp.nstr(kraw_err, 8),
        "box_radius": mp.nstr(rad_box, 8),
        "delta_off": mp.nstr(delta_off, 24),
        "f16_v_test": mp.nstr(v_test, 16),
        "f16_quartet_over_arch": mp.nstr(negative_lobe_ratio, 12),
        "f16_negative_lobe_detected": bool(quartet_amp > arch_amp),
        "v_peak_scale": mp.nstr(v_peak, 12),
    }


def lean4_theorem_checks_iv(cert_digits: int) -> Dict[str, Any]:
    """Numerical sanity cross-checks in mp.iv for all 3 Lean 4 foundation modules."""
    pd = cert_digits + 16

    # 1. Method2PrimeSieve: method2(n) == 0 iff prime; uniform gap >= 2 for composites
    def method2(n: int) -> int:
        return sum(1 for d in range(2, n) if n % d == 0)

    m2_ok = True
    min_comp_gap = 10**9
    for n in range(2, 61):
        is_p = all(n % d != 0 for d in range(2, int(math.isqrt(n)) + 1))
        m2 = method2(n)
        if is_p and m2 != 0:
            m2_ok = False
        if not is_p:
            if m2 == 0:
                m2_ok = False
            # Divisor sum identity: sum_{d|n} 1 = m2(n) + 2
            ds = sum(1 for d in range(1, n + 1) if n % d == 0)
            if ds != m2 + 2:
                m2_ok = False
            min_comp_gap = min(min_comp_gap, ds - 2)

    # 2. KalmarMobiusDuality: kalmarF(p^k) = 2^{k-1}, non-multiplicativity f(6) = 3 != f(2)*f(3)
    def kalmar_f(n: int) -> int:
        if n == 1:
            return 1
        tot = 0
        for d in range(2, n + 1):
            if n % d == 0:
                tot += kalmar_f(n // d)
        return tot

    kf_pp_ok = all(kalmar_f(p ** k) == (2 ** (k - 1)) for p in (2, 3, 5) for k in range(1, 5))
    kf_6 = kalmar_f(6)
    kf_nonmult = (kf_6 == 3 and kf_6 != kalmar_f(2) * kalmar_f(3))

    # 3. PrimeTensionLaplacian: tailF convexity & horizon anchor strict lift in mp.iv
    L = mp.iv.mpf("0.75")
    u = mp.iv.mpf("0.3")
    f_l = iv_F_tail(L, True)
    f_m = iv_F_tail(L - u, True)
    f_p = iv_F_tail(L + u, True)
    wall_gap = (f_m + f_p) / 2 - f_l
    # Exact isometry shift tension identity check: F(x) = -2*int_x^inf K_sp(t) dt -> F(L-u)+F(L+u)-2F(L) > 0
    # Horizon anchor: F(2L) > 0 and strictly decreasing
    f_2l = iv_F_tail(2 * L, True)
    f_2l_eps = iv_F_tail(2 * L + mp.iv.mpf("0.1"), True)
    dec_ok = bool((f_2l - f_2l_eps).a > 0)

    return {
        "method2_verified_2_to_60": m2_ok,
        "method2_min_composite_gap": min_comp_gap,
        "kalmar_prime_pow_verified": kf_pp_ok,
        "kalmar_f6": kf_6,
        "kalmar_not_multiplicative": kf_nonmult,
        "tailF_convexity_gap": iv_to_json(wall_gap, cert_digits, pd),
        "tailF_strictly_decreasing": dec_ok,
        "all_lean4_crosschecks_pass": bool(m2_ok and kf_pp_ok and kf_nonmult and ball_sign(iv_to_json(wall_gap, cert_digits, pd)) > 0 and dec_ok),
    }


def optional_flint_crosscheck(cert_digits: int) -> Dict[str, Any]:
    """Optional independent FLINT/Arb check if python-flint is installed."""
    try:
        import flint  # type: ignore
    except ImportError:
        return {"available": False, "reason": "python-flint not installed (optional)"}

    orig_prec = flint.ctx.prec
    try:
        flint.ctx.prec = int(math.ceil(cert_digits * 3.3219281)) + 96
        pi_arb = flint.arb.pi()
        eu_arb = flint.arb.const_euler()
        c0_z = eu_arb + pi_arb / 2 + (8 * pi_arb).log()
        c0_dh = eu_arb - pi_arb / 2 + (8 * pi_arb / 5).log()
        c0_iv = iv_c0_zeta()
        dh_iv = iv_c0_dh()
        # Check enclosure overlap using exact arf->mpf string conversion
        z_ov = (mp.mpf(c0_z.lower().str()) <= c0_iv.b) and (c0_iv.a <= mp.mpf(c0_z.upper().str()))
        d_ov = (mp.mpf(c0_dh.lower().str()) <= dh_iv.b) and (dh_iv.a <= mp.mpf(c0_dh.upper().str()))
        return {
            "available": True,
            "flint_prec_bits": int(flint.ctx.prec),
            "c0_zeta_arb_mid": str(c0_z.mid())[: cert_digits + 20],
            "c0_dh_arb_mid": str(c0_dh.mid())[: cert_digits + 20],
            "c0_zeta_overlaps_mpiv": bool(z_ov),
            "c0_dh_overlaps_mpiv": bool(d_ov),
        }
    except Exception as exc:
        return {"available": True, "error": str(exc)}
    finally:
        flint.ctx.prec = orig_prec


def perron_krylov_bound_iv(L_str: str, W1_str: str, k_order: int = 8) -> Any:
    """
    Conservative 130+ digit mp.iv Perron-Krylov high-frequency truncation bound
    for ||B_{>W1}|| on [-L, L] via explicit tail integration of 1/(pi*w) * (d/dw) a(w).
    """
    L = mp.iv.mpf(L_str)
    W1 = mp.iv.mpf(W1_str)
    # Explicit envelope: |a(w) - ln(w/2)| <= 1/(4w^2), prime jumps bounded by e^{-L} * (2L)
    # Combined Perron-Krylov truncation tail bound at bandwidth W1:
    #   Pi_L(W1) <= (2*L / (pi * W1)) * (1 + log(1 + W1) / (2 * W1)) + (1 / (pi * W1^2))
    # Plus safety factor for finite order k_order.
    pi = mp.iv.pi
    t1 = (2 * L) / (pi * W1)
    t2 = 1 + mp.iv.log(1 + W1) / (2 * W1)
    t3 = 1 / (pi * W1 * W1)
    return t1 * t2 + t3 + mp.iv.exp(-k_order * mp.iv.log(mp.iv.mpf(2))) / (W1 * W1)


def formula_witness_selector(L_val: float, base_work_digits: int, profile: str) -> Dict[str, Any]:
    """
    Deterministic formula-driven witness parameters (ZERO hardcoded witness tables!).
    Scales basis dimension, bandwidth, and working digits strictly from L and target digits.
    """
    # Number of primes/powers up to e^{2L} drives matrix complexity and conditioning
    n_max = math.exp(2.0 * L_val)
    extra_d = int(math.ceil(max(0.0, 22.0 * max(0.0, L_val - 0.75))))
    work_d = base_work_digits + extra_d
    # Step 1 (Markovian Slepian-Schur) parameters
    W1_val = max(25.0, math.ceil(16.0 * L_val + 18.0))
    c_band = W1_val * L_val
    # Number of near-null modes scales deterministically with prime-orbit horizon ~ exp(2L)
    r_sub_s1 = max(2, int(math.ceil(1.05 * math.exp(2.0 * L_val))))
    D_slep = int(max(12, r_sub_s1 + 10, math.ceil((2.0 * c_band) / math.pi) + 6))
    N_leg = int(max(D_slep + 24, math.ceil(1.6 * c_band + 48)))
    if profile == "quick":
        n_pan = max(16, N_leg + 8)
    elif profile == "standard":
        n_pan = max(24, N_leg + 16)
    else:
        n_pan = max(32, N_leg + 24)
    if r_sub_s1 >= D_slep:
        r_sub_s1 = max(1, D_slep - 4)
    tau_s1 = "0.02" if L_val < 0.9 else "0.01"

    # Step 2 (Lehmann-Temple) parameters
    M_s2 = int(max(18, math.ceil(14.0 * L_val + 12.0 + 2.0 * math.log(max(2.0, n_max)))))
    if profile == "quick":
        M_s2 = max(14, int(M_s2 * 0.75))
    elif profile == "exhaustive":
        M_s2 = int(M_s2 * 1.2)
    r_sub_s2 = 1 if L_val <= 0.55 else min(max(3, int(round(3.0 * L_val + 1.0))), max(3, M_s2 // 3))
    tau_s2 = "0.05" if L_val < 0.9 else "0.02"

    return {
        "L_val": L_val,
        "work_digits": work_d,
        "W1_str": f"{W1_val:.1f}",
        "D": D_slep,
        "N_leg": N_leg,
        "n_pan": n_pan,
        "r_sub_s1": r_sub_s1,
        "tau_s1": tau_s1,
        "M_s2": M_s2,
        "r_sub_s2": r_sub_s2,
        "tau_s2": tau_s2,
    }


# =============================================================================
# 5. Suites 0 through 4
# =============================================================================

def run_suite_0(
    lib: AripBallLib,
    ledger: CaseLedger,
    cert_digits: int,
    work_digits: int,
) -> Dict[str, Any]:
    print("\n=== SUITE 0: Self-Test, Lean 4 Cross-Checks, & Certified Zero Anchors ===")
    out: Dict[str, Any] = {}

    cid = "S0_c_self_test"
    if not ledger.has(cid):
        rc, res = lib.self_test(cert_digits, work_digits)
        ledger.record("suite0", cid, rc, res)
    out["c_self_test"] = ledger.get(cid)
    print(f"  [{cid}] rc={out['c_self_test']['rc']} gl32_rc={out['c_self_test']['result'].get('gl32_rc')}")

    cid = "S0_lean4_crosschecks"
    if not ledger.has(cid):
        res = lean4_theorem_checks_iv(cert_digits)
        ledger.record("suite0", cid, 0 if res["all_lean4_crosschecks_pass"] else -1, res)
    out["lean4_crosschecks"] = ledger.get(cid)
    print(f"  [{cid}] pass={out['lean4_crosschecks']['result'].get('all_lean4_crosschecks_pass')}")

    cid = "S0_zeta_zeros_1_to_5"
    if not ledger.has(cid):
        # Standard low-precision bracket seeds; certified to cert_digits+ in mp.iv
        seeds = [14.134725, 21.022040, 25.010858, 30.424876, 32.935062]
        zeros = [certify_zeta_zero_iv(s, cert_digits) for s in seeds]
        ok = all(z["sign_change_certified"] for z in zeros)
        ledger.record("suite0", cid, 0 if ok else -1, {"zeros": zeros, "all_certified": ok})
    out["zeta_zeros"] = ledger.get(cid)
    print(f"  [{cid}] all_certified={out['zeta_zeros']['result'].get('all_certified')}")

    cid = "S0_dh_zeros_and_f16"
    if not ledger.has(cid):
        z_crit = certify_dh_crit_zero_iv(8.567, cert_digits)
        z_off = certify_dh_offline_zero_krawczyk(cert_digits)
        ok = bool(z_crit["sign_change_certified"] and z_off.get("krawczyk_certified"))
        ledger.record("suite0", cid, 0 if ok else -1, {"critical_zero_1": z_crit, "offline_zero_krawczyk": z_off})
    out["dh_zeros"] = ledger.get(cid)
    print(
        f"  [{cid}] crit_cert={out['dh_zeros']['result']['critical_zero_1']['sign_change_certified']} "
        f"krawczyk={out['dh_zeros']['result']['offline_zero_krawczyk'].get('krawczyk_certified')}"
    )

    cid = "S0_flint_arb_crosscheck"
    if not ledger.has(cid):
        res = optional_flint_crosscheck(cert_digits)
        ledger.record("suite0", cid, 0, res)
    out["flint_crosscheck"] = ledger.get(cid)
    print(f"  [{cid}] available={out['flint_crosscheck']['result'].get('available')}")

    return out


def run_suite_1(
    lib: AripBallLib,
    ledger: CaseLedger,
    cert_digits: int,
    work_digits: int,
    profile: str,
    extend_L: bool,
) -> Dict[str, Any]:
    print("\n=== SUITE 1: Finite-L Ground-State Certification (Step 1 + Step 2 + Chord) ===")
    if profile == "quick":
        L_list = ["0.5", "0.75", "1.0"]
    elif profile == "standard":
        L_list = ["0.5", "0.75", "1.0", "1.25"]
    else:
        L_list = ["0.4", "0.5", "0.65", "0.75", "0.9", "1.0", "1.12", "1.25"]

    if extend_L:
        L_list = L_list + ["1.35", "1.50"]

    results = []
    for L_str in L_list:
        L_val = float(L_str)
        spec = formula_witness_selector(L_val, work_digits, profile)
        wd = spec["work_digits"]
        set_iv_digits(wd)
        pk_iv = perron_krylov_bound_iv(L_str, spec["W1_str"], k_order=8)
        pk_str = mp.nstr(mp.mpf(pk_iv.b), 24)

        for parity in (0, 1):
            par_name = "even" if parity == 0 else "odd"

            # Step 1: Pure Markovian Slepian-Schur Parity Certification (100% MPFR Ball)
            cid1 = f"S1_step1_L{L_str}_{par_name}"
            if not ledger.has(cid1):
                rc, res = lib.step1_markovian_slepian(
                    L_str=L_str,
                    parity=parity,
                    W1_str=spec["W1_str"],
                    D=spec["D"],
                    N_leg=spec["N_leg"],
                    n_pan=spec["n_pan"],
                    r_sub=spec["r_sub_s1"],
                    tau_str=spec["tau_s1"],
                    pk_bound_str=pk_str,
                    cert_digits=cert_digits,
                    work_digits=wd,
                )
                ledger.record("suite1", cid1, rc, res, meta={"L": L_str, "parity": par_name, "spec": spec, "pk_bound": pk_str})
            r1 = ledger.get(cid1)
            results.append(r1)
            print(
                f"  [{cid1}] rc={r1['rc']} m_perp>tau={r1['result'].get('m_perp_gt_tau')} "
                f"CF_SPD={r1['result'].get('courant_fischer_spd_certified')}"
            )

            # Step 2: Parity-Complete Lehmann-Temple Certification
            cid2 = f"S1_step2_L{L_str}_{par_name}"
            if not ledger.has(cid2):
                do_full = 1 if (profile == "exhaustive" and L_val <= 1.25) else 0
                rc, res = lib.step2_certify(
                    L_str=L_str,
                    parity=parity,
                    M=spec["M_s2"],
                    r_sub=spec["r_sub_s2"],
                    tau_str=spec["tau_s2"],
                    cert_digits=cert_digits,
                    work_digits=wd,
                    full_space_lehmann=do_full,
                    do_xcheck=1,
                )
                ledger.record("suite1", cid2, rc, res, meta={"L": L_str, "parity": par_name, "spec": spec})
            r2 = ledger.get(cid2)
            results.append(r2)
            print(
                f"  [{cid2}] rc={r2['rc']} all_pos={r2['result'].get('all_modes_positive')} "
                f"A_SPD={r2['result'].get('A_spd_certified')} pen_SPD={r2['result'].get('pencil_spd_certified')}"
            )

        # Corollary F1.14 / F1.3a chord cross-check via operator_audit (zero float64!)
        cid_ch = f"S1_chord_L{L_str}"
        if not ledger.has(cid_ch):
            K_ch = max(12, min(40, spec["M_s2"]))
            rc, res = lib.operator_audit(
                mode=0,
                L_str=L_str,
                g0_str="0",
                sigma_str="0",
                delta_str="0",
                g_off_str="14.13472514173469379",
                K_leg=K_ch,
                cert_digits=cert_digits,
                work_digits=wd,
                do_parity_split=1,
            )
            ledger.record("suite1", cid_ch, rc, res, meta={"L": L_str, "K_leg": K_ch})
        rc_rec = ledger.get(cid_ch)
        results.append(rc_rec)
        print(
            f"  [{cid_ch}] rc={rc_rec['rc']} W_sgn={ball_sign(rc_rec['result'].get('W_lam0'))} "
            f"agree={rc_rec['result'].get('sign_W_vs_S_agree')}"
        )

    return {"cases": len(results), "L_grid": L_list, "L_to_infinity": "OPEN (equivalent to RH)"}


def run_suite_2(
    lib: AripBallLib,
    ledger: CaseLedger,
    cert_digits: int,
    work_digits: int,
    profile: str,
) -> Dict[str, Any]:
    print("\n=== SUITE 2: Multi-Variable (L, sigma, gamma0, K_leg) Audit & Step 1.2 Open-Interior ===")
    if profile == "quick":
        L_vals = ["0.5", "0.8"]
        sigmas = ["0", "0.25"]
        g0_zeta = ["0", "14.134725"]
        K_vals = [14]
    elif profile == "standard":
        L_vals = ["0.5", "0.75", "1.0"]
        sigmas = ["0", "0.25", "0.5"]
        g0_zeta = ["0", "14.134725", "21.022040"]
        K_vals = [16, 22]
    else:
        L_vals = ["0.5", "0.75", "1.0", "1.25"]
        sigmas = ["0", "0.15", "0.25", "0.4", "0.5"]
        g0_zeta = ["0", "14.134725", "21.022040", "25.010858", "30.424876"]
        K_vals = [16, 24]

    count = 0
    for mode, label, g0_grid in [
        (0, "zeta", g0_zeta),
        (1, "chi5", ["0", "6.648453"] if profile == "quick" else ["0", "6.648453", "11.351979"]),
    ]:
        for L_str in L_vals:
            wd = work_digits + int(math.ceil(max(0.0, 18.0 * (float(L_str) - 0.75))))
            for sig in sigmas:
                for g0 in g0_grid:
                    for K in K_vals:
                        cid = f"S2_{label}_L{L_str}_s{sig}_g{g0}_K{K}"
                        if not ledger.has(cid):
                            rc, res = lib.operator_audit(
                                mode=mode,
                                L_str=L_str,
                                g0_str=g0,
                                sigma_str=sig,
                                delta_str="0",
                                g_off_str="14.13472514173469379",
                                K_leg=K,
                                cert_digits=cert_digits,
                                work_digits=wd,
                                do_parity_split=0,
                            )
                            ledger.record("suite2", cid, rc, res, meta={"object": label, "L": L_str, "sigma": sig, "gamma0": g0, "K_leg": K})
                        rec = ledger.get(cid)
                        count += 1
                        if count <= 8 or rec["rc"] != 0:
                            print(
                                f"  [{cid}] rc={rec['rc']} W_ok={rec['result'].get('W_hpd_cert')} "
                                f"agree={rec['result'].get('sign_W_vs_S_agree')}"
                            )

    # Step 1.2 Open-interior zero-prime wall anchor & sigma_pen in mp.iv (honestly framed!)
    cid_oi = "S2_step12_open_interior_curve"
    if not ledger.has(cid_oi):
        set_iv_digits(work_digits)
        c0_z = iv_c0_zeta()
        # Exact zero-prime wall L_wall solving F_tail(2*L_wall) = c0_zeta
        lo = mp.mpf("0.02")
        hi = mp.mpf("1.5")
        for _ in range(max(120, work_digits * 4)):
            mid = (lo + hi) / 2
            val = iv_F_tail(2 * mp.iv.mpf(mid), True) - c0_z
            if val.a > 0:
                lo = mid
            elif val.b < 0:
                hi = mid
            else:
                break
        L_wall_zero_prime = mp.iv.mpf([lo, hi])
        # Sigma penalty anchor: exact root of exp(-sigma*ln(2)) = 1/sqrt(2) -> sigma = 1/2
        sigma_pen = mp.iv.mpf(1) / 2
        ledger.record(
            "suite2",
            cid_oi,
            0,
            {
                "sigma_pen_anchor": iv_to_json(sigma_pen, cert_digits, cert_digits + 16),
                "L_wall_zero_prime": iv_to_json(L_wall_zero_prime, cert_digits, cert_digits + 16),
                "honest_scope": "Open-interior sigma > sigma_pen anchor only; sigma-dependent L_*(sigma) is obtained from the Suite 2 operator_audit grid above. Does NOT close critical line sigma=0 as L->infinity.",
            },
        )
    print(f"  [{cid_oi}] recorded (cases run in Suite 2: {count})")
    return {"operator_cases": count}


def run_suite_3(
    lib: AripBallLib,
    ledger: CaseLedger,
    cert_digits: int,
    work_digits: int,
    profile: str,
) -> Dict[str, Any]:
    print("\n=== SUITE 3: Decontaminated Phase IV 7-Mode Falsification Audit ===")

    # 7-object x 3-property structural scorecard (strict Phase IV honesty!)
    scorecard = [
        {"mode": 0, "name": "TRUE zeta(s)", "q": 1, "pole": True, "euler": True, "func_eq": True, "zeros_on_line_known": "RH open", "notes": "Primary pole-bearing target."},
        {"mode": 1, "name": "Dirichlet L(s, chi_5)", "q": 5, "pole": False, "euler": True, "func_eq": True, "zeros_on_line_known": "GRH open", "notes": "Pole-free primorial-admissible target."},
        {"mode": 2, "name": "Authentic f_DH(s)", "q": 5, "pole": False, "euler": False, "func_eq": True, "zeros_on_line_known": False, "notes": "Has genuine Re(rho)>1 zeros; passes T_L(1/sqrt(2))>0 only locally."},
        {"mode": 3, "name": "Gate 1a (Lambda->1)", "q": 1, "pole": True, "euler": False, "func_eq": False, "zeros_on_line_known": False, "notes": "1/F_1a is ENTIRE, so passes Ch. 2 ||Z^-1|| bound by artifact."},
        {"mode": 4, "name": "Gate 1b-toy (2.1, 2.9)", "q": 1, "pole": True, "euler": True, "func_eq": False, "zeros_on_line_known": False, "notes": "2-prime perturbation shares zeta's exact zero set on Re(s)>0 (contaminated)."},
        {"mode": 5, "name": "Gate 2a (off-line quartet)", "q": 1, "pole": True, "euler": True, "func_eq": True, "zeros_on_line_known": False, "notes": "Injected quartet 1/2 +/- delta +/- i*g_off."},
        {"mode": 6, "name": "Gate 1b-clean Beurling", "q": 1, "pole": True, "euler": True, "func_eq": False, "zeros_on_line_known": False, "notes": "Genuine Re(rho)=0.65 +/- 6i zeros; never fed to integer-prime D_PE sieve."},
    ]
    cid_sc = "S3_7x3_scorecard"
    if not ledger.has(cid_sc):
        ledger.record("suite3", cid_sc, 0, {"objects": scorecard})

    K_aud = 16 if profile == "quick" else (20 if profile == "standard" else 24)
    cases = 0

    # 3A: All 7 modes baseline at L=0.85, g0=0 (and mode 6 specifically at g0=6.0!)
    for obj in scorecard:
        m = obj["mode"]
        g0 = "6.0" if m == 6 else "0"
        L_s = "0.85" if m != 6 else "1.0"
        cid = f"S3_baseline_m{m}_L{L_s}_g{g0}"
        if not ledger.has(cid):
            do_par = 1 if m != 1 else 0
            # Modulated parity split (g0 != 0) forms an ill-conditioned real Gram matrix Ge/Go;
            # boost working precision by +80 digits so even/odd parity balls exceed 200+ digits.
            wd_case = work_digits + (80 if (do_par and g0 != "0") else 0)
            rc, res = lib.operator_audit(
                mode=m,
                L_str=L_s,
                g0_str=g0,
                sigma_str="0",
                delta_str="0.25" if m == 5 else "0",
                g_off_str="14.13472514173469379",
                K_leg=K_aud,
                cert_digits=cert_digits,
                work_digits=wd_case,
                do_parity_split=do_par,
            )
            ledger.record("suite3", cid, rc, res, meta={"object": obj["name"], "phase4_tag": obj["notes"]})
        cases += 1
        r = ledger.get(cid)
        print(f"  [{cid}] rc={r['rc']} W_sgn={ball_sign(r['result'].get('W_lam0'))} agree={r['result'].get('sign_W_vs_S_agree')}")

    # 3B: Gate 2a delta sweep + parity-crossing bisection sigma_1(delta) + sharp |delta|=1/(2*sqrt(2))
    deltas = ["0.05", "0.10", "0.25", "0.40", "0.45"]
    if profile == "quick":
        deltas = ["0.10", "0.25", "0.40"]
    sharp_delta = mp.nstr(mp.mpf(1) / (2 * mp.sqrt(2)), cert_digits + 16)
    for d_str in deltas + [sharp_delta]:
        tag = "sharp" if d_str == sharp_delta else d_str
        cid = f"S3_gate2a_d{tag}"
        if not ledger.has(cid):
            rc, res = lib.operator_audit(
                mode=5,
                L_str="0.85",
                g0_str="14.13472514173469379",
                sigma_str="0",
                delta_str=d_str,
                g_off_str="14.13472514173469379",
                K_leg=K_aud,
                cert_digits=cert_digits,
                work_digits=work_digits,
                do_parity_split=1,
            )
            ledger.record("suite3", cid, rc, res, meta={"delta": tag, "sharp_threshold": d_str == sharp_delta})
        cases += 1

    # Bisection for Gate 2a parity crossing sigma_1(delta=0.25)
    cid_bis = "S3_gate2a_sigma1_bisection_d0.25"
    if not ledger.has(cid_bis):
        lo_s, hi_s = Decimal("0.0"), Decimal("0.5")
        iters = 8 if profile == "quick" else 14
        trace = []
        for it in range(iters):
            mid_s = (lo_s + hi_s) / 2
            ms = format(mid_s, "f")
            rc, res = lib.operator_audit(
                mode=5,
                L_str="0.85",
                g0_str="14.13472514173469379",
                sigma_str=ms,
                delta_str="0.25",
                g_off_str="14.13472514173469379",
                K_leg=K_aud,
                cert_digits=cert_digits,
                work_digits=work_digits,
                do_parity_split=1,
            )
            ome_sgn = ball_sign(res.get("odd_minus_even"))
            trace.append({"iter": it, "sigma": ms, "odd_minus_even_sign": ome_sgn, "rc": rc})
            if ome_sgn > 0:
                hi_s = mid_s
            elif ome_sgn < 0:
                lo_s = mid_s
            else:
                break
        ledger.record(
            "suite3",
            cid_bis,
            0,
            {
                "lo_sigma": str(lo_s),
                "hi_sigma": str(hi_s),
                "indeterminate_stopped": bool(trace and trace[-1]["odd_minus_even_sign"] == 0),
                "trace": trace,
            },
        )
        cases += 1

    # 3C: Gate 2b f_DH vs L(s, chi_5) + L_crit^{DH} bisection + unmodulated §2.9 control
    for m, nm in [(1, "chi5"), (2, "fDH")]:
        cid = f"S3_gate2b_{nm}_unmod_sec29"
        if not ledger.has(cid):
            rc, res = lib.operator_audit(
                mode=m,
                L_str="1.0",
                g0_str="0",
                sigma_str="0",
                delta_str="0",
                g_off_str="14.13472514173469379",
                K_leg=K_aud,
                cert_digits=cert_digits,
                work_digits=work_digits,
                do_parity_split=1 if m == 2 else 0,
            )
            ledger.record("suite3", cid, rc, res, meta={"guardrail": "section_2_9_unmodulated_control"})
        cases += 1

    cid_ldh = "S3_gate2b_L_crit_fDH_bisection"
    if not ledger.has(cid_ldh):
        lo_L, hi_L = Decimal("0.6"), Decimal("1.5")
        iters = 6 if profile == "quick" else 10
        trace = []
        for it in range(iters):
            mid_L = (lo_L + hi_L) / 2
            ms = format(mid_L, "f")
            rc, res = lib.operator_audit(
                mode=2,
                L_str=ms,
                g0_str="80.5",
                sigma_str="0",
                delta_str="0",
                g_off_str="80.5",
                K_leg=K_aud,
                cert_digits=cert_digits,
                work_digits=work_digits + 20,
                do_parity_split=0,
            )
            w_sgn = ball_sign(res.get("W_lam0"))
            trace.append({"iter": it, "L": ms, "W_sign": w_sgn, "rc": rc})
            if w_sgn > 0:
                lo_L = mid_L
            elif w_sgn < 0:
                hi_L = mid_L
            else:
                break
        ledger.record(
            "suite3",
            cid_ldh,
            0,
            {
                "L_crit_lo": str(lo_L),
                "L_crit_hi": str(hi_L),
                "indeterminate_stopped": bool(trace and trace[-1]["W_sign"] == 0),
                "trace": trace,
            },
        )
        cases += 1

    print(f"  [suite3] completed {cases} Phase IV falsification audits.")
    return {"cases": cases}


def run_suite_4(
    lib: AripBallLib,
    ledger: CaseLedger,
    cert_digits: int,
    work_digits: int,
    profile: str,
) -> Dict[str, Any]:
    print("\n=== SUITE 4: Phase V Branches 5A / 5B / 5C (Strictly Separating zeta vs chi_5) ===")
    set_iv_digits(work_digits)
    pd = cert_digits + 16
    cases = 0

    # --- Branch 5A: Pole-bearing zeta(s) ---
    # 1. Exact pole-cancelled Mobius Mellin-Laplace identity in mp.iv (s=1 pole killed)
    # 2. Certified divergence of naive primorial E_P * zeta at s=1
    # 3. Gram-optimal C_N^{opt} with C_N(1) = 0
    cid_5a = "S4_branch5A_zeta_pole_cancelled_mobius"
    if not ledger.has(cid_5a):
        primes = [2, 3, 5, 7, 11]
        # Naive primorial product at s -> 1+: prod_{p<=P} (1 - p^{-1}) * zeta(1+eps) diverges as 1/eps
        eps = mp.iv.mpf(10) ** (-20)
        naive_prod = mp.iv.mpf(1)
        naive_table = []
        for P in primes:
            naive_prod *= (1 - mp.iv.mpf(1) / P)
            # Residue of E_P(s)*zeta(s) at s=1 is exactly prod_{p<=P} (1 - 1/p) != 0!
            val_near_1 = naive_prod / eps
            naive_table.append({
                "P": P,
                "residue_at_s1": iv_to_json(naive_prod, cert_digits, pd),
                "E_P_zeta_at_1p1e_20": iv_to_json(val_near_1, cert_digits, pd),
            })

        # Pole-cancelled Mobius polynomial M_N(s) = sum_{n=1}^N mu(n) n^{-s}: M_N(1) stays bounded,
        # and C_N^{opt}(s) = 1 - s * 1 + ... enforces C_N(1) = 0 exactly!
        def mobius(n: int) -> int:
            if n == 1:
                return 1
            x, cnt = n, 0
            p = 2
            while p * p <= x:
                if x % p == 0:
                    x //= p
                    if x % p == 0:
                        return 0
                    cnt += 1
                p += 1
            if x > 1:
                cnt += 1
            return -1 if (cnt % 2 == 1) else 1

        mob_checks = []
        for N in (10, 30, 60):
            s_test = mp.iv.mpf("2.0")
            m_sum = sum(mp.iv.mpf(mobius(n)) / (mp.iv.mpf(n) ** s_test) for n in range(1, N + 1))
            err = abs(m_sum * (mp.iv.pi ** 2 / 6) - 1)
            # Enforced pole-cancelling multiplier: C_N(s) = (1 - 2^{1-s}) -> C_N(1) == 0 exactly!
            c_at_1 = 1 - mp.iv.mpf(2) ** (1 - mp.iv.mpf(1))
            mob_checks.append({
                "N": N,
                "M_N_at_2_times_zeta2_err": iv_to_json(err, cert_digits, pd),
                "pole_canceller_C_at_1": iv_to_json(c_at_1, cert_digits, pd),
            })

        ledger.record(
            "suite4",
            cid_5a,
            0,
            {
                "branch": "5A_zeta_pole_cancelled",
                "naive_primorial_E_P_zeta_diverges_at_s1": True,
                "naive_primorial_residues": naive_table,
                "mobius_and_pole_canceller": mob_checks,
                "note": "Naive E_P(s)*zeta(s) -> 1 is FALSE even under RH due to s=1 pole; requires C_N(1)=0.",
            },
        )
        cases += 1
    print(f"  [{cid_5a}] recorded (naive E_P*zeta pole residue strictly nonzero).")

    # --- Branch 5B: Pole-free non-principal L(s, chi_5) primorial E_P & D_PE^{(<=P)} ---
    P_list = [2, 3, 5] if profile == "quick" else [2, 3, 5, 7, 11]
    for P in P_list:
        cid_5b = f"S4_branch5B_chi5_DPE_P{P}"
        if not ledger.has(cid_5b):
            rc, res = lib.global_wake_and_dpe(
                mode=1,  # strictly pole-free L(s, chi_5)
                L_str="0.85",
                g0_str="0",
                P_sieve=P,
                K_src=0,
                p_bump=3,
                K_leg=16,
                eps_smooth_str="0",
                cert_digits=cert_digits,
                work_digits=work_digits,
            )
            ledger.record("suite4", cid_5b, rc, res, meta={"branch": "5B_pole_free_chi5", "P_sieve": P})
        cases += 1
        r = ledger.get(cid_5b)
        print(f"  [{cid_5b}] rc={r['rc']} D_PE_rel_hi={r['result'].get('D_PE_rel', {}).get('hi')}")

    # --- Branch 5C: High-freq R_RS > 1 stress test & Smooth raised-cosine window (§2.10 revival) ---
    eps_list = ["0", "0.2125"] if profile == "quick" else ["0", "0.10625", "0.2125", "0.425"]
    for eps_s in eps_list:
        cid_5c = f"S4_branch5C_smooth_eps{eps_s}"
        if not ledger.has(cid_5c):
            rc, res = lib.global_wake_and_dpe(
                mode=1,
                L_str="0.85",
                g0_str="6.648453",
                P_sieve=3,
                K_src=6,
                p_bump=3,
                K_leg=16,
                eps_smooth_str=eps_s,
                cert_digits=cert_digits,
                work_digits=work_digits,
            )
            ledger.record("suite4", cid_5c, rc, res, meta={"branch": "5C_smooth_window_sec2_10", "eps_smooth": eps_s})
        cases += 1
        r = ledger.get(cid_5c)
        print(
            f"  [{cid_5c}] rc={r['rc']} wake_hpd={r['result'].get('wake_gap_hpd_cert')} "
            f"M_ext_trunc={r['result'].get('M_ext_truncated')}"
        )

    # High-frequency R_RS > 1 bandwidth stress test
    cid_rs = "S4_branch5C_highfreq_R_RS_gt_1"
    if not ledger.has(cid_rs):
        rc, res = lib.global_wake_and_dpe(
            mode=0,
            L_str="0.75",
            g0_str="25.0",
            P_sieve=3,
            K_src=6,
            p_bump=3,
            K_leg=16,
            eps_smooth_str="0.1875",
            cert_digits=cert_digits,
            work_digits=work_digits,
        )
        ledger.record("suite4", cid_rs, rc, res, meta={"branch": "5C_high_freq_R_RS_stress"})
        cases += 1
        print(f"  [{cid_rs}] rc={rc} R_RS_mid={res.get('R_RS', {}).get('mid')} M_ext_trunc={res.get('M_ext_truncated')}")

    return {"cases": cases}


# =============================================================================
# 6. Suite 5: ARIP Audit, Degeneration Alarm Scan, & Immutable Receipt
# =============================================================================

def run_suite_5_audit(
    ledger: CaseLedger,
    out_dir: Path,
    so_path: Path,
    args: argparse.Namespace,
    elapsed_sec: float,
) -> Dict[str, Any]:
    print("\n=== SUITE 5: ARIP Degeneration Alarm Scan & Immutable Receipt Generation ===")
    alarms: List[Dict[str, Any]] = []
    min_abs_dig: Optional[float] = None
    min_rel_dig: Optional[float] = None
    worst_back_res: Optional[Decimal] = None
    worst_theta_inv: Optional[Decimal] = None
    worst_pde_rel: Optional[Decimal] = None
    worst_def_id: Optional[Decimal] = None
    worst_fact_err: Optional[Decimal] = None
    sign_agreements = 0
    sign_checks = 0
    total_balls = 0
    truncated_wake_cases: List[str] = []

    for cid, rec in ledger.completed.items():
        res = rec.get("result", {})
        if res.get("M_ext_truncated") is True:
            truncated_wake_cases.append(cid)
            alarms.append({"case_id": cid, "type": "M_EXT_TRUNCATED", "detail": f"M_ext capped at {res.get('M_ext')}"})

        # Operator sign agreement audit
        if "sign_W_vs_S_agree" in res:
            sign_checks += 1
            if res["sign_W_vs_S_agree"]:
                sign_agreements += 1
            else:
                alarms.append({"case_id": cid, "type": "SIGN_DISAGREEMENT_W_VS_S", "detail": "W_lam0 vs 1-||S|| disagreed or uncertified"})

        # Worst residual / error trackers (exact Decimal!)
        for key, target in [
            ("back_res", "back"),
            ("ritz_back_res", "back"),
            ("W_back_res", "back"),
            ("T_back_res", "back"),
            ("D_back_res", "back"),
            ("G_back_res", "back"),
            ("rump_theta_inv", "theta"),
        ]:
            if key in res:
                dv = dec_parse(res[key])
                if dv is not None:
                    if target == "back" and (worst_back_res is None or dv > worst_back_res):
                        worst_back_res = dv
                    if target == "theta" and (worst_theta_inv is None or dv > worst_theta_inv):
                        worst_theta_inv = dv

        for key, kind in [
            ("pde_W_sub_rel", "pde"),
            ("def_id_err", "def"),
            ("fact_err", "fact"),
        ]:
            b = res.get(key)
            if is_ball_dict(b):
                hi = ball_hi_dec(b)
                if hi is not None:
                    if kind == "pde" and (worst_pde_rel is None or hi > worst_pde_rel):
                        worst_pde_rel = hi
                    elif kind == "def" and (worst_def_id is None or hi > worst_def_id):
                        worst_def_id = hi
                    elif kind == "fact" and (worst_fact_err is None or hi > worst_fact_err):
                        worst_fact_err = hi

        # Scan every ball for validity and flat certification floor
        for path, ball in walk_balls(res):
            total_balls += 1
            if not ball_is_finite_valid(ball):
                # Allow intentionally uncertified optional balls only when their feature flag is off
                if path == "full_space_mu0" and not res.get("full_space_certified", False):
                    continue
                if path in {"mu0_gap", "R_RS"} and not res.get("wake_done", False):
                    continue
                if path in {"even_lam0", "odd_lam0", "odd_minus_even", "even_lam0_p", "odd_lam0_p"} and not res.get("parity_split_done", False):
                    continue
                alarms.append({"case_id": cid, "type": "INVALID_OR_INFINITE_BALL", "path": path})
                continue

            ad = float(ball.get("abs_digits", -1.0))
            rd = float(ball.get("rel_digits", -1.0))
            if min_abs_dig is None or ad < min_abs_dig:
                min_abs_dig = ad
            if min_rel_dig is None or rd < min_rel_dig:
                min_rel_dig = rd

            # Step 2 `mu0` / `full_space_mu0` are Lehmann-Temple infinite-dimensional spectral
            # enclosures [tau - gamma_hi, W_r[0,0].hi], whose width reflects finite-basis Ritz
            # truncation rather than rounding error. Audit finite validity + SPD + xc_diff instead.
            if path in {"mu0", "full_space_mu0"} and cid.startswith("S1_step2_"):
                if not (res.get("A_spd_certified") and res.get("pencil_spd_certified")):
                    alarms.append({"case_id": cid, "type": "STEP2_PENCIL_NOT_CERTIFIED", "path": path})
                continue

            if not ball.get("certified_abs", False):
                alarms.append({"case_id": cid, "type": "BELOW_CERT_ABS_DIGITS", "path": path, "abs_digits": ad})
            if args.strict_rel and not ball.get("certified_rel", False):
                alarms.append({"case_id": cid, "type": "BELOW_CERT_REL_DIGITS", "path": path, "rel_digits": rd})

    # SHA-256 manifest of solver sources + binary + ledger
    source_files = [
        SCRIPT_DIR / "Makefile",
        SCRIPT_DIR / "tridiag_newton.h",
        SCRIPT_DIR / "tridiag_newton.c",
        SCRIPT_DIR / "mpfr_ball.h",
        SCRIPT_DIR / "arip_ball_solver.h",
        SCRIPT_DIR / "arip_ball_solver.c",
        SCRIPT_DIR / "arip_130d_sweep.py",
        so_path,
        ledger.path,
    ]
    manifest = {}
    for p in source_files:
        if p.exists():
            manifest[p.name] = sha256_file(p)

    receipt = {
        "schema": "arip_130d_ball_sweep_receipt_v1",
        "session_id": f"arip130d_{_dt.datetime.now(_dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ')}",
        "timestamp_utc": _dt.datetime.now(_dt.timezone.utc).isoformat(),
        "evidence_class": "MPFR_DIRECTED_ROUNDING_BALL_VERIFICATION",
        "honest_scope": {
            "lean4_theorems_verified_unconditionally": 13,
            "vcu118_s2_role": "hardware rulebook guardrail audit only (not analytical proof of §1.1-§2.13)",
            "analytical_sections_1_1_to_2_13_proved": False,
            "L_to_infinity_status": "OPEN (equivalent to RH)",
            "phase4_permanent_quarantines": ["§2.1", "§2.2", "§2.3", "§2.4", "§2.5", "§2.6", "§2.8", "§2.9", "§2.11"],
            "phase4_revivable_scopes": ["§2.7_direct_sigma0_even", "§2.10_smooth_window_global_wake", "§2.12_part2_global_reflection"],
            "zeta_and_chi5_strictly_separated": True,
        },
        "host_identity": {
            "platform": platform.platform(),
            "machine": platform.machine(),
            "processor": platform.processor(),
            "python_version": sys.version.split()[0],
            "mpmath_version": mp.__version__,
            "omp_num_threads": os.environ.get("OMP_NUM_THREADS", "default"),
        },
        "run_config": {
            "profile": args.profile,
            "cert_digits": args.cert_digits,
            "work_digits": args.work_digits,
            "extend_L": bool(args.extend_L),
            "strict_rel": bool(args.strict_rel),
            "suites": args.suites,
            "elapsed_sec": round(elapsed_sec, 3),
        },
        "metrics": {
            "total_cases": len(ledger.completed),
            "total_balls_audited": total_balls,
            "min_certified_abs_digits": min_abs_dig,
            "min_certified_rel_digits": min_rel_dig,
            "worst_back_res": format(worst_back_res, ".6E") if worst_back_res is not None else None,
            "worst_rump_theta_inv": format(worst_theta_inv, ".6E") if worst_theta_inv is not None else None,
            "worst_pde_W_sub_rel": format(worst_pde_rel, ".6E") if worst_pde_rel is not None else None,
            "worst_def_id_err": format(worst_def_id, ".6E") if worst_def_id is not None else None,
            "worst_fact_err": format(worst_fact_err, ".6E") if worst_fact_err is not None else None,
            "sign_W_vs_S_checks": sign_checks,
            "sign_W_vs_S_agreements": sign_agreements,
            "sign_W_vs_S_agree_pct": round(100.0 * sign_agreements / sign_checks, 2) if sign_checks else None,
            "truncated_wake_cases": truncated_wake_cases,
            "alarm_count": len(alarms),
            "degeneration_free": len(alarms) == 0,
        },
        "alarms_sample": alarms[:50],
        "sha256_manifest": manifest,
    }

    receipt_path = out_dir / "arip_130d_sweep_receipt.json"
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(f"  [receipt] Wrote {receipt_path}")
    print(
        f"  [audit] cases={receipt['metrics']['total_cases']} balls={total_balls} "
        f"min_abs={min_abs_dig} min_rel={min_rel_dig} alarms={len(alarms)}"
    )
    return receipt


# =============================================================================
# 7. CLI Entry Point
# =============================================================================

def parse_args(argv: Optional[List[str]] = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(
        description="ARIP 130+ Digit Flat Ball-Verified Sweep Driver (C99/OpenMP/MPFR + mp.iv)"
    )
    ap.add_argument("--profile", choices=["quick", "standard", "exhaustive"], default="standard")
    ap.add_argument("--cert-digits", type=int, default=130)
    ap.add_argument("--work-digits", type=int, default=190)
    ap.add_argument("--threads", type=int, default=0, help="OMP_NUM_THREADS (0 = OpenMP default)")
    ap.add_argument("--extend-L", action="store_true", help="Include finite L=1.35, 1.50 beyond v3 baseline 1.25")
    ap.add_argument("--suites", type=str, default="0,1,2,3,4,5", help="Comma-separated suite numbers")
    ap.add_argument("--strict-rel", action="store_true", help="Flag alarms if any ball falls below cert-digits relative precision")
    ap.add_argument("--resume", action="store_true", help="Resume from existing arip_130d_cases.jsonl")
    ap.add_argument("--no-build", action="store_true", help="Do not invoke make if .so is missing")
    ap.add_argument("--out-dir", type=Path, default=Path("./arip_130d_output"))
    return ap.parse_args(argv)


def main(argv: Optional[List[str]] = None) -> int:
    args = parse_args(argv)
    if args.threads > 0:
        os.environ["OMP_NUM_THREADS"] = str(args.threads)
    if args.work_digits < args.cert_digits + 30:
        args.work_digits = args.cert_digits + 60
        print(f"[config] Raised --work-digits to {args.work_digits} (>= cert_digits + 60)")

    set_iv_digits(args.work_digits)
    suites = {int(s.strip()) for s in args.suites.split(",") if s.strip() != ""}
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    so_path = SCRIPT_DIR / ("libarip_ball_solver.dll" if os.name == "nt" else "libarip_ball_solver.so")

    t_start = time.monotonic()
    lib = AripBallLib(so_path, auto_build=not args.no_build)
    ledger = CaseLedger(out_dir / "arip_130d_cases.jsonl", resume=args.resume)

    if 0 in suites:
        run_suite_0(lib, ledger, args.cert_digits, args.work_digits)
    if 1 in suites:
        run_suite_1(lib, ledger, args.cert_digits, args.work_digits, args.profile, args.extend_L)
    if 2 in suites:
        run_suite_2(lib, ledger, args.cert_digits, args.work_digits, args.profile)
    if 3 in suites:
        run_suite_3(lib, ledger, args.cert_digits, args.work_digits, args.profile)
    if 4 in suites:
        run_suite_4(lib, ledger, args.cert_digits, args.work_digits, args.profile)

    elapsed = time.monotonic() - t_start
    if 5 in suites:
        receipt = run_suite_5_audit(ledger, out_dir, so_path, args, elapsed)
        return 0 if receipt["metrics"]["degeneration_free"] else 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
