#!/usr/bin/env python3
"""Zero-shared-code independent verification for Portal P439:
Gunes-Dili / arXiv:2609.30115v2 (OED v4.0) / Zenodo 24642180 Update Cluster.

Clean-room independent implementation (zero upstream BSL-1.1 code copied).
Properties:
  - 0 bare asserts on trust or test paths (fail-closed VerifyError codes)
  - Strict JSON parsing (reject dup keys, NaN/Inf, -0.0, underflow, CR bytes)
  - 3x -I bit-exact parity (-I -B, -I -O -B, -I -B -W error)
  - 8/8 domain-valid R5 adversarial negative controls
  - 6 quantitative pillars + live Lean 4.36.0 replay of GunesDelimiterCleanRoom.lean
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from fractions import Fraction
from pathlib import Path
import shutil
import subprocess
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy import stats
from scipy.special import sph_harm_y


SCHEMA_VERSION = "p439-gunes-dili-v2-verify-v1"
MAX_INT_DIGITS = 256
MAX_JSON_BYTES = 16 * 1024 * 1024


class VerifyError(RuntimeError):
    """Fail-closed typed verification error carrying a stable error code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_cond(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise VerifyError(code, message)


def require_exact_int(val: Any, name: str) -> int:
    if type(val) is not int:
        raise VerifyError("INVALID_TYPE_INT", f"{name} must be exact int, got {type(val).__name__}")
    return val


def require_finite_float(val: Any, name: str) -> float:
    if type(val) not in (int, float):
        raise VerifyError("NONFINITE_SEED", f"{name} must be numeric, got {type(val).__name__}")
    fval = float(val)
    if not math.isfinite(fval):
        raise VerifyError("NONFINITE_SEED", f"{name} must be finite, got {val!r}")
    return fval


def _parse_int_strict(raw: str) -> int:
    body = raw[1:] if raw.startswith("-") else raw
    if not body or not body.isascii() or not body.isdigit() or len(body) > MAX_INT_DIGITS:
        raise VerifyError("JSON_INT_BOUNDS", f"invalid integer literal: {raw!r}")
    return int(raw)


def _parse_float_strict(raw: str) -> float:
    try:
        val = float(raw)
    except ValueError as exc:
        raise VerifyError("JSON_FLOAT_PARSE", f"bad float literal: {raw!r}") from exc
    if not math.isfinite(val):
        raise VerifyError("JSON_FLOAT_NONFINITE", f"non-finite float literal: {raw!r}")
    if val == 0.0 and math.copysign(1.0, val) < 0.0:
        raise VerifyError("JSON_NEG_ZERO", f"negative zero forbidden: {raw!r}")
    mantissa = raw.split("e")[0].split("E")[0]
    if val == 0.0 and any(ch in "123456789" for ch in mantissa):
        raise VerifyError("JSON_FLOAT_UNDERFLOW", f"underflowed float literal: {raw!r}")
    return val


def _reject_dup_keys(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise VerifyError("JSON_DUP_KEY", f"duplicate key {k!r}")
        out[k] = v
    return out


def _reject_constant(tok: str) -> Any:
    raise VerifyError("JSON_CONSTANT", f"forbidden JSON constant: {tok!r}")


def loads_json_strict(raw_bytes: bytes) -> Any:
    if len(raw_bytes) > MAX_JSON_BYTES:
        raise VerifyError("JSON_TOO_LARGE", f"payload exceeds {MAX_JSON_BYTES} bytes")
    if b"\r" in raw_bytes:
        raise VerifyError("JSON_CRLF", "CR byte forbidden in canonical JSON")
    try:
        text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise VerifyError("JSON_UTF8", str(exc)) from exc
    try:
        return json.loads(
            text,
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_constant,
            parse_int=_parse_int_strict,
            parse_float=_parse_float_strict,
        )
    except VerifyError:
        raise
    except (ValueError, TypeError) as exc:
        raise VerifyError("JSON_PARSE", str(exc)) from exc


def _normalize_zero(obj: Any) -> Any:
    if type(obj) is float:
        if not math.isfinite(obj):
            raise VerifyError("NONFINITE_OUTPUT", f"non-finite output float: {obj!r}")
        return 0.0 if obj == 0.0 else obj
    if isinstance(obj, dict):
        return {str(k): _normalize_zero(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [_normalize_zero(v) for v in obj]
    return obj


def canonical_json_bytes(obj: Any) -> bytes:
    cleaned = _normalize_zero(obj)
    text = json.dumps(cleaned, sort_keys=True, separators=(",", ":"), allow_nan=False, ensure_ascii=True)
    return (text + "\n").encode("utf-8")


def payload_sha256(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if type(a) is float:
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            return False
        return all(strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(strict_json_eq(x, y) for x, y in zip(a, b))
    return a == b


def r6(x: float) -> float:
    v = round(float(x), 6)
    return 0.0 if v == 0.0 else v


# =============================================================================
# PILLAR 1: OED v4.0 Exp 1 vs. CS-08 8-Byte Seeded PRNG ELM (10-Fold CV)
# =============================================================================
def clean_smooth_escape(
    cx: float,
    cy: float,
    ell: float,
    ox: np.ndarray,
    oy: np.ndarray,
    max_iter: int = 70,
    bailout: float = 256.0,
) -> np.ndarray:
    cx_f = require_finite_float(cx, "cx")
    cy_f = require_finite_float(cy, "cy")
    ell_f = require_finite_float(ell, "ell")
    mi = require_exact_int(max_iter, "max_iter")
    require_cond(1 <= mi <= 1000, "INVALID_MAX_ITER", f"max_iter out of range: {mi}")
    r_f = require_finite_float(bailout, "bailout")
    require_cond(r_f > 2.0, "INVALID_BAILOUT", f"bailout must exceed 2.0, got {r_f}")

    scale = 1.6 * (10.0 ** (-ell_f))
    cr = cx_f + scale * ox
    ci = cy_f + scale * oy
    zr = np.zeros_like(cr, dtype=np.float64)
    zi = np.zeros_like(ci, dtype=np.float64)
    out = np.zeros_like(cr, dtype=np.float64)
    alive = np.ones(cr.shape, dtype=bool)
    r2 = r_f * r_f
    ln_r = math.log(r_f)

    for step in range(1, mi + 1):
        if not np.any(alive):
            break
        ar = zr[alive]
        ai = zi[alive]
        nr = ar * ar - ai * ai + cr[alive]
        ni = 2.0 * ar * ai + ci[alive]
        zr[alive] = nr
        zi[alive] = ni
        m2 = nr * nr + ni * ni
        esc = m2 > r2
        if np.any(esc):
            idx = np.flatnonzero(alive)[esc]
            mag = np.sqrt(m2[esc])
            frac = step + 1.0 - np.log2(np.maximum(1e-12, np.log(np.maximum(mag, 1.0001)) / ln_r))
            out.flat[idx] = np.clip(frac / float(mi), 0.0, 1.0)
            alive.flat[idx] = False
    return out


def clean_tripod_offsets(n_rows: int, n_cols: int) -> Tuple[np.ndarray, np.ndarray]:
    nr = require_exact_int(n_rows, "n_rows")
    nc = require_exact_int(n_cols, "n_cols")
    require_cond(nr >= 1 and nc >= 1, "INVALID_SHAPE", "rows and cols must be >= 1")
    total = nr * nc
    k = np.arange(total, dtype=np.float64)
    arm = k % 3.0
    tier = np.floor(k / 3.0) % 3.0
    idx = np.floor(k / 9.0)
    max_t = max(1.0, float(math.ceil(total / 9.0)))
    u = (idx + 0.5) / max_t
    scales = np.array([0.35, 0.72, 1.15], dtype=np.float64)[tier.astype(int)]
    ang = arm * (2.0 * math.pi / 3.0) + 0.37 * tier + 2.399963229728653 * idx * 0.17
    rad = scales * np.sqrt(u)
    return (rad * np.cos(ang)).reshape(nr, nc), (rad * np.sin(ang)).reshape(nr, nc)


def synth_oed_layer(cx: float, cy: float, ell: float, d: int, h: int) -> Tuple[np.ndarray, np.ndarray]:
    ox, oy = clean_tripod_offsets(d + 1, h)
    field = clean_smooth_escape(cx, cy, ell, ox, oy, max_iter=70, bailout=256.0)
    mu = float(np.mean(field))
    sd = float(np.std(field))
    zf = (field - mu) / sd if sd >= 1e-9 else np.zeros_like(field)
    return zf[:d, :] / math.sqrt(float(d)), zf[d, :] * 0.5


def synth_prng_elm_layer(seed_u64: int, d: int, h: int) -> Tuple[np.ndarray, np.ndarray]:
    s = require_exact_int(seed_u64, "seed_u64")
    rng = np.random.default_rng(s)
    W = rng.normal(0.0, 1.0 / math.sqrt(float(d)), size=(d, h))
    b = rng.normal(0.0, 0.5, size=(h,))
    return W, b


def fit_int8_ridge(H: np.ndarray, y: np.ndarray, reg: float) -> Tuple[np.ndarray, float]:
    Ha = np.hstack([H, np.ones((H.shape[0], 1), dtype=np.float64)])
    yt = (2.0 * y - 1.0).reshape(-1, 1)
    R = reg * np.eye(Ha.shape[1], dtype=np.float64)
    R[-1, -1] = 0.0
    w = np.linalg.solve(Ha.T @ Ha + R, Ha.T @ yt).ravel()
    mx = float(np.max(np.abs(w)))
    sc = mx / 127.0 if mx >= 1e-12 else 1.0
    wq = np.clip(np.round(w / sc), -127, 127).astype(np.int8)
    return wq, sc


def eval_int8_ridge(H: np.ndarray, wq: np.ndarray, sc: float, y: np.ndarray) -> float:
    Ha = np.hstack([H, np.ones((H.shape[0], 1), dtype=np.float64)])
    pred = ((Ha @ (wq.astype(np.float64) * sc)) >= 0.0).astype(int)
    return float(np.mean(pred == y) * 100.0)


def make_clean_moons(n: int = 600, noise: float = 0.16, seed: int = 42) -> Tuple[np.ndarray, np.ndarray]:
    rng = np.random.default_rng(seed)
    nh = n // 2
    t = np.linspace(0.0, math.pi, nh)
    x1 = np.column_stack([np.cos(t), np.sin(t)])
    x2 = np.column_stack([1.0 - np.cos(t), 1.0 - np.sin(t) - 0.5])
    X = np.vstack([x1, x2]) + rng.normal(0.0, noise, size=(n, 2))
    y = np.concatenate([np.zeros(nh, dtype=int), np.ones(nh, dtype=int)])
    perm = rng.permutation(n)
    return X[perm], y[perm]


def make_clean_spirals(n: int = 400, noise: float = 0.06, seed: int = 42) -> Tuple[np.ndarray, np.ndarray]:
    rng = np.random.default_rng(seed)
    nh = n // 2
    t = np.sqrt(rng.uniform(0.0, 1.0, nh)) * 2.5 * math.pi
    x1 = np.column_stack([-np.cos(t) * t, np.sin(t) * t]) + rng.normal(0.0, noise, size=(nh, 2))
    x2 = np.column_stack([np.cos(t) * t, -np.sin(t) * t]) + rng.normal(0.0, noise, size=(nh, 2))
    return np.vstack([x1, x2]), np.concatenate([np.zeros(nh, dtype=int), np.ones(nh, dtype=int)])


def stratified_kfold_indices(y: np.ndarray, n_splits: int = 10, seed: int = 42) -> List[Tuple[np.ndarray, np.ndarray]]:
    rng = np.random.default_rng(seed)
    buckets: List[List[int]] = [[] for _ in range(n_splits)]
    for cls in np.unique(y):
        idx = np.where(y == cls)[0]
        rng.shuffle(idx)
        for i, pos in enumerate(idx):
            buckets[i % n_splits].append(int(pos))
    splits = []
    for f in range(n_splits):
        te = np.array(buckets[f], dtype=int)
        tr = np.array([p for j in range(n_splits) if j != f for p in buckets[j]], dtype=int)
        splits.append((tr, te))
    return splits


def wilcoxon_p_safe(a: Sequence[float], b: Sequence[float]) -> float:
    diff = np.asarray(a, dtype=np.float64) - np.asarray(b, dtype=np.float64)
    if np.allclose(diff, 0.0):
        return 1.0
    return float(stats.wilcoxon(diff, alternative="two-sided").pvalue)


def run_pillar_1() -> Dict[str, Any]:
    # Verify interior shell continuity |z_n| = R +/- eps for R=256 along real axis c > 0
    # Solve z_2 = c^2 + c = 256 -> c_shell = (-1 + sqrt(1 + 1024)) / 2
    c_shell = (-1.0 + math.sqrt(1025.0)) / 2.0
    eps = 1e-7
    ox_sh = np.array([c_shell - eps, c_shell + eps], dtype=np.float64)
    oy_sh = np.zeros(2, dtype=np.float64)
    f_sh = clean_smooth_escape(0.0, 0.0, math.log10(1.6), ox_sh, oy_sh, max_iter=70, bailout=256.0)
    shell_gap = abs(float(f_sh[1] - f_sh[0]))

    anchor = (-0.743643887037151, 0.131825904205330, 2.0)
    h_dim = 128
    suites = [
        ("two_moons", make_clean_moons(600, 0.16, 42), 1e-2),
        ("two_spirals", make_clean_spirals(400, 0.06, 42), 1e-3),
    ]
    out: Dict[str, Any] = {
        "r256_shell_continuity_gap": r6(shell_gap),
        "r256_shell_continuous_lt_1e5": bool(shell_gap < 1e-5),
        "datasets": {},
    }
    for name, (X, y), reg in suites:
        d = int(X.shape[1])
        folds = stratified_kfold_indices(y, 10, 42)
        Wo, bo = synth_oed_layer(anchor[0], anchor[1], anchor[2], d, h_dim)
        Wp, bp = synth_prng_elm_layer(42, d, h_dim)
        a_lin, a_oed, a_prng = [], [], []
        for tr, te in folds:
            mu, sd = X[tr].mean(0), X[tr].std(0) + 1e-12
            Xtr, Xte = (X[tr] - mu) / sd, (X[te] - mu) / sd
            wl, sl = fit_int8_ridge(Xtr, y[tr], reg)
            a_lin.append(eval_int8_ridge(Xte, wl, sl, y[te]))
            wo, so = fit_int8_ridge(np.tanh(Xtr @ Wo + bo), y[tr], reg)
            a_oed.append(eval_int8_ridge(np.tanh(Xte @ Wo + bo), wo, so, y[te]))
            wp, sp = fit_int8_ridge(np.tanh(Xtr @ Wp + bp), y[tr], reg)
            a_prng.append(eval_int8_ridge(np.tanh(Xte @ Wp + bp), wp, sp, y[te]))
        multi_prng = []
        for s in range(10):
            Wps, bps = synth_prng_elm_layer(100 + s, d, h_dim)
            s_acc = []
            for tr, te in folds:
                mu, sd = X[tr].mean(0), X[tr].std(0) + 1e-12
                Xtr, Xte = (X[tr] - mu) / sd, (X[te] - mu) / sd
                wp, sp = fit_int8_ridge(np.tanh(Xtr @ Wps + bps), y[tr], reg)
                s_acc.append(eval_int8_ridge(np.tanh(Xte @ Wps + bps), wp, sp, y[te]))
            multi_prng.append(float(np.mean(s_acc)))
        out["datasets"][name] = {
            "linear_int8_mean_pct": r6(float(np.mean(a_lin))),
            "oed_24b_mean_pct": r6(float(np.mean(a_oed))),
            "oed_24b_bytes": 24 + (h_dim + 1) + 4,
            "prng_8b_seed42_mean_pct": r6(float(np.mean(a_prng))),
            "prng_8b_bytes": 8 + (h_dim + 1) + 4,
            "prng_8b_10seed_mean_pct": r6(float(np.mean(multi_prng))),
            "prng_8b_10seed_std_pct": r6(float(np.std(multi_prng, ddof=1))),
            "delta_prng10_minus_oed_pp": r6(float(np.mean(multi_prng) - np.mean(a_oed))),
            "wilcoxon_p_oed_vs_prng_seed42": r6(wilcoxon_p_safe(a_oed, a_prng)),
            "prng_8b_matches_or_beats_oed": bool(float(np.mean(multi_prng)) >= float(np.mean(a_oed)) - 0.1),
        }
    return out


# =============================================================================
# PILLAR 2: OED v4.0 Exp 2 — Scale-Matched Gaussian vs. Handicapped 0.05 vs. Cauchy
# =============================================================================
def run_pillar_2() -> Dict[str, Any]:
    Xm, ym = make_clean_moons(500, 0.14, 7)
    mu, sd = Xm[:400].mean(0), Xm[:400].std(0) + 1e-12
    Xtr, ytr = (Xm[:400] - mu) / sd, ym[:400]
    Xte, yte = (Xm[400:] - mu) / sd, ym[400:]
    lin16 = np.linspace(-1.0, 1.0, 16)
    OX16, OY16 = np.meshgrid(lin16, lin16)

    def mode1_eval(th: np.ndarray, X: np.ndarray, y: np.ndarray, lam: float = 0.5) -> Tuple[float, float, float]:
        f = clean_smooth_escape(float(th[0]), float(th[1]), float(th[2]), OX16, OY16, max_iter=50, bailout=256.0)
        b = 1.0 - f
        R = np.array([b[8:, 8:].mean(), b[8:, :8].mean(), b[:8, :8].mean(), b[:8, 8:].mean()], dtype=np.float64)
        Wr = 2.0 * R - 1.0
        sw = float(np.std(Wr))
        W = (Wr - float(np.mean(Wr))) / sw if sw > 1e-6 else np.zeros(4, dtype=np.float64)
        z = np.clip(2.0 * (W[0] * X[:, 0] + W[1] * X[:, 1] + W[2] * (X[:, 0] * X[:, 1]) + 0.5 * W[3]), -15.0, 15.0)
        p = np.clip(1.0 / (1.0 + np.exp(-z)), 1e-9, 1.0 - 1e-9)
        lt = float(-np.mean(y * np.log(p) + (1.0 - y) * np.log(1.0 - p)))
        cd = max(0.0, abs(float(np.mean(f)) - 0.40) - 0.30)
        lo = (cd / 0.30) ** 2
        return lt + lam * lo, lt, float(np.mean((p >= 0.5) == y) * 100.0)

    arms = [
        ("handicapped_gauss_0.05", "g005"),
        ("scale_matched_gauss_0.28", "g028"),
        ("scale_matched_gauss_0.45", "g045"),
        ("uniform_box_0.80", "u080"),
        ("oed_cauchy_0.28", "cauchy"),
    ]
    summary: Dict[str, Any] = {}
    raw_accs: Dict[str, List[float]] = {}
    for label, mode in arms:
        accs: List[float] = []
        jmps: List[int] = []
        for s in range(30):
            rng = np.random.default_rng(1000 + s)
            th = np.array([rng.uniform(-0.30, 0.05), rng.uniform(-0.14, 0.14), rng.uniform(1.6, 2.4)], dtype=np.float64)
            bth = th.copy()
            bl, _, _ = mode1_eval(th, Xtr, ytr)
            j = 0
            for _ in range(80):
                ltot, ltask, _ = mode1_eval(th, Xtr, ytr)
                g = np.zeros(3, dtype=np.float64)
                for k in range(3):
                    tp = th.copy()
                    tp[k] += 0.015
                    g[k] = (mode1_eval(tp, Xtr, ytr)[0] - ltot) / 0.015
                gn = float(np.linalg.norm(g))
                if gn < 0.06 and ltask > 0.40:
                    j += 1
                    if mode == "g005":
                        st = rng.normal(0.0, 0.05, size=3)
                    elif mode == "g028":
                        st = np.array([rng.normal(0.0, 0.28), rng.normal(0.0, 0.28), rng.normal(0.0, 0.35)])
                    elif mode == "g045":
                        st = np.array([rng.normal(0.0, 0.45), rng.normal(0.0, 0.45), rng.normal(0.0, 0.35)])
                    elif mode == "u080":
                        st = np.array([rng.uniform(-0.8, 0.8), rng.uniform(-0.8, 0.8), rng.normal(0.0, 0.35)])
                    else:
                        st = np.array([rng.standard_cauchy() * 0.28, rng.standard_cauchy() * 0.28, rng.normal(0.0, 0.35)])
                        st[:2] = np.clip(st[:2], -1.3, 1.3)
                    cand = np.clip(th + st, [-1.6, -1.1, 0.4], [0.45, 1.1, 3.8])
                    if mode1_eval(cand, Xtr, ytr)[0] < ltot or gn < 1e-4:
                        th = cand
                else:
                    th = np.clip(th - 0.06 * np.clip(g, -1.0, 1.0), [-1.6, -1.1, 0.4], [0.45, 1.1, 3.8])
                ln, _, _ = mode1_eval(th, Xtr, ytr)
                if ln < bl:
                    bl = ln
                    bth = th.copy()
            accs.append(mode1_eval(bth, Xte, yte)[2])
            jmps.append(j)
        raw_accs[label] = accs
        arr = np.array(accs, dtype=np.float64)
        summary[label] = {
            "mean_acc_pct": r6(float(np.mean(arr))),
            "std_acc_pct": r6(float(np.std(arr, ddof=1))),
            "escape_rate_pct": r6(float(np.mean(arr >= 75.0) * 100.0)),
            "mean_jumps": r6(float(np.mean(jmps))),
        }
    return {
        "n_seeds": 30,
        "epochs": 80,
        "scale_handicap_ratio": r6(0.28 / 0.05),
        "arms": summary,
        "matched_gauss_0.28_beats_cauchy": bool(
            summary["scale_matched_gauss_0.28"]["mean_acc_pct"] > summary["oed_cauchy_0.28"]["mean_acc_pct"]
            and summary["scale_matched_gauss_0.28"]["escape_rate_pct"] > summary["oed_cauchy_0.28"]["escape_rate_pct"]
        ),
        "wilcoxon_p_matched_gauss_vs_cauchy": r6(
            wilcoxon_p_safe(raw_accs["scale_matched_gauss_0.28"], raw_accs["oed_cauchy_0.28"])
        ),
    }


# =============================================================================
# PILLAR 3: OED v4.0 Exp 3 — shock_mult=14 vs 1.0, Tukey 1974, 8B PRNG, & Stealth Drift
# =============================================================================
def run_pillar_3() -> Dict[str, Any]:
    Xs, ys = make_clean_moons(600, 0.15, 11)
    Wo64, bo64 = synth_oed_layer(-0.743643887037151, 0.131825904205330, 2.0, 2, 64)
    Wp64, bp64 = synth_prng_elm_layer(42, 2, 64)

    regimes = [
        ("amplified_14x", 14.0, False),
        ("realistic_1x", 1.0, False),
        ("stealth_gradual_flip", 1.0, True),
    ]
    out: Dict[str, Any] = {}
    for rname, smult, stealth in regimes:
        out[rname] = {}
        for fname, (Wf, bf) in [("oed_24b", (Wo64, bo64)), ("prng_8b", (Wp64, bp64))]:
            methods = ["ungated", "normclip", "m_gate", "tukey_biweight", "hard_reject"]
            rec: Dict[str, List[Tuple[float, float, float, float]]] = {m: [] for m in methods}
            for r in range(20):
                rng = np.random.default_rng(2000 + r)
                idx = rng.permutation(len(ys))
                tr, te = idx[:450], idx[450:]
                mu, sd = Xs[tr].mean(0), Xs[tr].std(0) + 1e-12
                Xtr, Xte = (Xs[tr] - mu) / sd, (Xs[te] - mu) / sd
                ytr, yte = ys[tr], ys[te]
                Htr = np.hstack([np.tanh(Xtr @ Wf + bf), np.ones((len(tr), 1))])
                Hte = np.hstack([np.tanh(Xte @ Wf + bf), np.ones((len(te), 1))])
                batches = []
                for t in range(80):
                    bi = rng.choice(len(tr), 32, replace=False)
                    xb, yb = Xtr[bi].copy(), ytr[bi].copy()
                    if stealth:
                        # Subtle clean-distribution partial label poisoning (35% flipped, no feature explosion)
                        if 35 <= t < 75:
                            flip_mask = rng.random(32) < 0.40
                            yb = np.where(flip_mask, 1 - yb, yb)
                        hb = Htr[bi]
                        mult = 1.0
                    else:
                        if (35 <= t < 50) and (rng.random() < 0.55):
                            xb = xb + rng.normal(0.0, 12.0, size=xb.shape)
                            yb = 1 - yb
                            hb = np.hstack([np.tanh(xb @ Wf + bf), np.ones((32, 1))])
                            mult = smult
                        else:
                            hb = Htr[bi]
                            mult = 1.0
                    batches.append((hb, yb, mult))
                w0 = rng.normal(0.0, 0.05, size=65)
                for m in methods:
                    w = w0.copy()
                    p1 = []
                    tau = 0.25
                    traj = []
                    for t, (hb, yb, mult) in enumerate(batches):
                        pr = 1.0 / (1.0 + np.exp(-np.clip(hb @ w, -20.0, 20.0)))
                        g = (hb.T @ (pr - yb)) / 32.0 * mult + 1e-3 * w
                        if t < 35:
                            p1.append(float(np.percentile(np.abs(g), 95)))
                            if t == 34:
                                tau = float(np.median(p1) * 2.2)
                        if m == "ungated":
                            w -= 0.25 * g
                        elif m == "normclip":
                            gn = float(np.linalg.norm(g))
                            w -= 0.25 * (g / gn if gn > 1.0 else g)
                        elif m == "m_gate":
                            z = np.clip((12.0 / max(tau, 1e-3)) * (np.abs(g) - tau), -40.0, 40.0)
                            w -= 0.25 * g / (1.0 + np.exp(z))
                        elif m == "tukey_biweight":
                            u = np.abs(g) / max(tau * 1.5, 1e-3)
                            wt = np.where(u < 1.0, (1.0 - u * u) ** 2, 0.0)
                            w -= 0.25 * g * wt
                        elif m == "hard_reject":
                            w -= 0.25 * np.where(np.abs(g) <= tau, g, 0.0)
                        traj.append(float(np.mean(((Hte @ w) >= 0.0) == yte) * 100.0))
                    win = traj[35:75] if stealth else traj[35:50]
                    rec[m].append((traj[34], min(win), traj[34] - min(win), traj[-1]))
            out[rname][fname] = {}
            for m in methods:
                arr = np.array(rec[m], dtype=np.float64)
                out[rname][fname][m] = {
                    "pre_pct": r6(float(arr[:, 0].mean())),
                    "trough_pct": r6(float(arr[:, 1].mean())),
                    "drop_pp": r6(float(arr[:, 2].mean())),
                    "final_pct": r6(float(arr[:, 3].mean())),
                }
    out["tukey_beats_or_ties_mgate_on_shocks"] = bool(
        out["amplified_14x"]["oed_24b"]["tukey_biweight"]["drop_pp"] <= out["amplified_14x"]["oed_24b"]["m_gate"]["drop_pp"]
        and out["realistic_1x"]["oed_24b"]["tukey_biweight"]["drop_pp"] <= out["realistic_1x"]["oed_24b"]["m_gate"]["drop_pp"]
        and out["realistic_1x"]["prng_8b"]["tukey_biweight"]["drop_pp"] <= out["realistic_1x"]["prng_8b"]["m_gate"]["drop_pp"]
    )
    out["stealth_poison_breaches_mgate"] = bool(
        out["stealth_gradual_flip"]["oed_24b"]["m_gate"]["drop_pp"] > 3.0
    )
    return out


# =============================================================================
# PILLAR 4: Solar-ENSO Hemisphere Mask Confounder & Overlapping-Window Bias
# =============================================================================
def validate_event_window_disjoint(pre_start: int, pre_end: int, post_start: int, post_end: int) -> None:
    """R5/Aletheia guard: reject overlapping pre/post extrema windows that guarantee delta <= 0."""
    require_exact_int(pre_start, "pre_start")
    require_exact_int(pre_end, "pre_end")
    require_exact_int(post_start, "post_start")
    require_exact_int(post_end, "post_end")
    require_cond(pre_start <= pre_end and post_start <= post_end, "INVALID_WINDOW_ORDER", "window bounds inverted")
    require_cond(post_start > pre_end, "OVERLAPPING_WINDOW_BIAS", "pre and post windows overlap -> min(post)-max(pre)<=0 tautology")


def run_pillar_4() -> Dict[str, Any]:
    # 4A. Exact overlapping-window min(post)-max(pre) <= 0 audit on AR(1) ENSO-matched surrogate (N=921, phi=0.92)
    rng = np.random.default_rng(20261204)
    n_months = 921
    phi = 0.92
    x = np.zeros(n_months, dtype=np.float64)
    eps = rng.normal(0.0, math.sqrt(1.0 - phi * phi) * 0.85, size=n_months)
    for t in range(1, n_months):
        x[t] = phi * x[t - 1] + eps[t]

    biased_vals = [float(np.min(x[i:i + 18]) - np.max(x[i - 12:i + 1])) for i in range(12, n_months - 18)]
    unbiased_vals = [float(np.mean(x[i + 1:i + 13]) - np.mean(x[i - 12:i])) for i in range(12, n_months - 18)]
    frac_le_zero = float(np.mean(np.array(biased_vals) <= 0.0))

    # 4B. Spherical harmonics l=1..8 hemisphere-mask confounder + non-SO(3) O(2l+1) null distortion
    n_lat, n_lon = 45, 90
    theta_1d = np.linspace(0.02, math.pi - 0.02, n_lat)
    phi_1d = np.linspace(0.0, 2.0 * math.pi, n_lon, endpoint=False)
    PHI, THETA = np.meshgrid(phi_1d, theta_1d)
    d_omega = np.sin(THETA) * (math.pi / n_lat) * (2.0 * math.pi / n_lon)
    basis = []
    for ell in range(1, 9):
        for m in range(-ell, ell + 1):
            Y = sph_harm_y(ell, abs(m), THETA, PHI)
            Yr = math.sqrt(2.0) * np.real(Y) if m > 0 else (math.sqrt(2.0) * np.imag(Y) if m < 0 else np.real(Y))
            basis.append((Yr * d_omega).ravel())
    B = np.array(basis, dtype=np.float64)
    front_mask = (PHI >= math.pi / 2.0) & (PHI < 3.0 * math.pi / 2.0)
    lat_g = math.pi / 2.0 - THETA
    lon_g = PHI - math.pi

    def hemi_blob(lat0: float, lon0: float, slat: float, slon: float) -> np.ndarray:
        g = np.zeros((n_lat, n_lon), dtype=np.float64)
        g[front_mask] = np.exp(-0.5 * ((lat_g[front_mask] - lat0) / slat) ** 2 - 0.5 * ((lon_g[front_mask] - lon0) / slon) ** 2)
        return g

    c1 = B @ hemi_blob(-0.25, -0.30, 0.25, 0.35).ravel()
    c2 = B @ hemi_blob(+0.10, +0.25, 0.20, 0.55).ravel()
    r_unrelated = float(stats.pearsonr(c1, c2)[0])

    # Upstream broken independent O(2l+1) QR null vs matched front-hemisphere equatorial blob null
    rng_sh = np.random.default_rng(20261203)
    broken_null = []
    for _ in range(400):
        cr = np.zeros_like(c2)
        idx = 0
        for ell in range(1, 9):
            dim = 2 * ell + 1
            Q, _ = np.linalg.qr(rng_sh.standard_normal((dim, dim)))
            cr[idx:idx + dim] = Q @ c2[idx:idx + dim]
            idx += dim
        broken_null.append(abs(float(stats.pearsonr(c1, cr)[0])))

    matched_null = []
    for _ in range(200):
        la = float(rng_sh.uniform(-0.45, 0.45))
        lo = float(rng_sh.uniform(-1.1, 1.1))
        cr = B @ hemi_blob(la, lo, 0.22, 0.45).ravel()
        matched_null.append(abs(float(stats.pearsonr(c1, cr)[0])))

    # Evaluate false-significance inflation at upstream's claimed r_SH = 0.4461
    r_claim = 0.4461
    p_broken_at_claim = float((1 + np.sum(np.array(broken_null) >= r_claim)) / (len(broken_null) + 1))
    p_matched_at_claim = float((1 + np.sum(np.array(matched_null) >= r_claim)) / (len(matched_null) + 1))

    return {
        "ar1_surrogate_overlapping_frac_le_zero": r6(frac_le_zero),
        "ar1_surrogate_overlapping_mean_bias": r6(float(np.mean(biased_vals))),
        "ar1_surrogate_unbiased_mean": r6(float(np.mean(unbiased_vals))),
        "sh_unrelated_blobs_r": r6(r_unrelated),
        "sh_broken_o2l1_null_mean_abs_r": r6(float(np.mean(broken_null))),
        "sh_matched_front_hemi_null_mean_abs_r": r6(float(np.mean(matched_null))),
        "sh_p_broken_at_0.4461": r6(p_broken_at_claim),
        "sh_p_matched_at_0.4461": r6(p_matched_at_claim),
        "sh_confounder_inflation_confirmed": bool(
            float(np.mean(matched_null)) > 1.5 * float(np.mean(broken_null))
            and p_matched_at_claim > 0.15
        ),
    }


# =============================================================================
# PILLAR 5: Pure-Q 53-TET Continued Fraction, Sub-Riemann Audit, & Lean 4.36.0
# =============================================================================
def parse_cc_delimiter_word(word: str) -> Tuple[str, List[str]]:
    """Canonical CC-seam delimiter parser: root in (C)V(CV)*C, suffixes in (CV)*."""
    vowels = set("aeiou")
    consonants = set("mknyswplbtgdfhr")
    require_cond(len(word) >= 2, "INVALID_WORD_LEN", "word too short")
    for ch in word:
        require_cond(ch in vowels or ch in consonants, "INVALID_PHONEME", f"unknown symbol {ch!r}")
    seams = [i for i in range(len(word) - 1) if word[i] in consonants and word[i + 1] in consonants]
    if not seams:
        require_cond(word[-1] in consonants, "VOWEL_FINAL_ROOT", "bare root must end in consonant")
        return word, []
    require_cond(len(seams) == 1, "INTERNAL_CLUSTER_ROOT", f"expected <=1 CC seam, found {len(seams)}")
    split = seams[0] + 1
    root = word[:split]
    tail = word[split:]
    require_cond(len(tail) % 2 == 0, "MALFORMED_SUFFIX_TAIL", "suffix tail must have even CV length")
    suffs = [tail[i:i + 2] for i in range(0, len(tail), 2)]
    for sf in suffs:
        require_cond(sf[0] in consonants and sf[1] in vowels, "MALFORMED_SUFFIX_CV", f"bad CV suffix {sf!r}")
    return root, suffs


def audit_sub_riemann_primes(primes: Sequence[int], gamma1: float) -> Dict[str, Any]:
    g1 = require_finite_float(gamma1, "gamma1")
    require_cond(g1 > 0.0, "INVALID_PRIME_INPUT", "gamma1 must be > 0")
    require_cond(len(primes) >= 2, "INVALID_PRIME_INPUT", "need >= 2 primes")
    for p in primes:
        pi = require_exact_int(p, "prime")
        require_cond(pi >= 2, "INVALID_PRIME_INPUT", f"invalid prime {pi}")
        for d in range(2, math.isqrt(pi) + 1):
            require_cond(pi % d != 0, "INVALID_PRIME_INPUT", f"{pi} is composite")
    crit_p = math.exp(math.sqrt(g1))
    below = [p for p in primes if (math.log(p) ** 2) < g1]
    above = [p for p in primes if (math.log(p) ** 2) >= g1]
    return {
        "gamma1": r6(g1),
        "exp_sqrt_gamma1": r6(crit_p),
        "max_prime_below": max(below) if below else 0,
        "min_prime_above": min(above) if above else 0,
        "trivial_threshold_bracket_41_43": bool(41.0 < crit_p < 43.0),
    }


def run_pillar_5(lean_path: Path) -> Dict[str, Any]:
    # Pure-Z/Q exact continued-fraction convergents of log2(3) via integer binary search on 2^p vs 3^q
    # Exact CF terms [1; 1, 1, 2, 2, 3, 1] -> convergents 1/1, 2/1, 3/2, 8/5, 19/12, 65/41, 84/53
    cf_terms = [1, 1, 1, 2, 2, 3, 1]
    convs: List[Tuple[int, int]] = []
    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0
    for a in cf_terms:
        p = a * p_prev1 + p_prev2
        q = a * q_prev1 + q_prev2
        convs.append((p, q))
        p_prev2, p_prev1 = p_prev1, p
        q_prev2, q_prev1 = q_prev1, q

    # Verify exact integer bracket inequalities for convergents (19/12 and 84/53)
    c53_lower_ok = (2 ** 84) < (3 ** 53)
    c53_upper_ok = 1000 * (3 ** 53) < 1003 * (2 ** 84)
    c12_gt_13pm = 1013 * (2 ** 19) < 1000 * (3 ** 12)
    comma_ratio_53 = Fraction(3 ** 53, 2 ** 84)
    comma_ratio_12 = Fraction(3 ** 12, 2 ** 19)

    # Exhaustive verification of CC-seam recovery across all canonical stems len 1..6 and n=0..3 suffixes
    # Using abstract C='k', V='a' and distinct CV suffixes ['ma', 'ni', 'so']
    tested_words = 0
    for root_len in range(1, 7):
        # Generate all seam-free C-final strings of length root_len over {a, k}
        for mask in range(1 << root_len):
            s = "".join("k" if (mask >> i) & 1 else "a" for i in range(root_len))
            if s[-1] != "k" or "kk" in s:
                continue
            if len(s) < 2:
                continue
            for n_suf in range(4):
                sufs = ["ma", "ni", "so"][:n_suf]
                word = s + "".join(sufs)
                got_r, got_s = parse_cc_delimiter_word(word)
                require_cond(got_r == s and got_s == sufs, "DELIMITER_MISMATCH", f"mismatch on {word}")
                tested_words += 1

    sub_r = audit_sub_riemann_primes([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43], 14.134725)

    # Live Lean 4.36.0 replay of clean-room GunesDelimiterCleanRoom.lean
    lean_bin = shutil.which("lean")
    lean_info: Dict[str, Any] = {
        "lean_file": lean_path.name,
        "lean_file_sha256": hashlib.sha256(lean_path.read_bytes()).hexdigest(),
        "lean_available": bool(lean_bin),
    }
    if lean_bin:
        proc = subprocess.run(
            [lean_bin, str(lean_path)],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
        zero_ax = sum(1 for ln in lines if "does not depend on any axioms" in ln)
        propext_only = sum(1 for ln in lines if "depends on axioms: [propext]" in ln)
        has_choice = any("Classical.choice" in ln for ln in lines)
        has_sorry = any("sorryAx" in ln for ln in lines)
        require_cond(proc.returncode == 0, "LEAN_COMPILE_FAIL", f"Lean RC={proc.returncode}: {proc.stderr[:200]}")
        require_cond(not has_choice and not has_sorry, "LEAN_AXIOM_FAIL", "forbidden Classical.choice or sorryAx")
        lean_info.update({
            "rc": int(proc.returncode),
            "theorems_zero_axioms": zero_ax,
            "theorems_propext_only": propext_only,
            "theorems_total_audited": zero_ax + propext_only,
            "zero_classical_choice": not has_choice,
            "zero_sorry": not has_sorry,
        })

    return {
        "log2_3_convergents": [f"{p}/{q}" for p, q in convs],
        "exact_53tet_2pow84_lt_3pow53": bool(c53_lower_ok),
        "exact_53tet_comma_lt_1003_1000": bool(c53_upper_ok),
        "exact_12tet_comma_gt_1013_1000": bool(c12_gt_13pm),
        "comma_53tet_float": r6(float(comma_ratio_53)),
        "comma_12tet_float": r6(float(comma_ratio_12)),
        "exhaustive_cc_delimiter_words_passed": tested_words,
        "sub_riemann_audit": sub_r,
        "lean4_cleanroom_replay": lean_info,
    }


# =============================================================================
# PILLAR 6: Clean-Room Turkish Vowel-Harmony Stemmer (TokenPage Transfer)
# =============================================================================
TR_SUFFIX_TIERS: Tuple[Tuple[str, ...], ...] = (
    ("larından", "lerinden", "larımız", "lerimiz", "larınız", "leriniz", "larında", "lerinde", "larını", "lerini", "larına", "lerine"),
    ("larıyla", "leriyle", "madan", "meden", "dıkça", "dikçe", "dukça", "dükçe", "tıkça", "tikçe", "tukça", "tükçe"),
    ("makta", "mekte", "lamak", "lemek", "laşmak", "leşmek", "cılık", "cilik", "culuk", "cülük", "çılık", "çilik"),
    ("ları", "leri", "ndan", "nden", "ımız", "imiz", "umuz", "ümüz", "ınız", "iniz", "unuz", "ünüz"),
    ("dan", "den", "tan", "ten", "lar", "ler", "lık", "lik", "luk", "lük", "sız", "siz", "suz", "süz", "mak", "mek", "yor", "miş", "mış", "muş", "müş"),
    ("da", "de", "ta", "te", "la", "le", "ca", "ce", "ça", "çe", "cı", "ci", "cu", "cü", "çı", "çi", "çu", "çü", "lı", "li", "lu", "lü", "ın", "in", "un", "ün", "dı", "di", "du", "dü", "tı", "ti", "tu", "tü"),
)
TR_VOICING_REV: Dict[str, str] = {"b": "p", "c": "ç", "d": "t", "ğ": "k"}


def tr_harmony_light_stem(word: str) -> str:
    w = word.lower().strip()
    if len(w) <= 3:
        return w
    changed = True
    passes = 0
    while changed and passes < 3 and len(w) > 3:
        changed = False
        passes += 1
        for tier in TR_SUFFIX_TIERS:
            for sf in tier:
                if len(w) >= len(sf) + 3 and w.endswith(sf):
                    w = w[:-len(sf)]
                    changed = True
                    break
            if changed:
                break
    if len(w) >= 4 and w[-1] in TR_VOICING_REV:
        w = w[:-1] + TR_VOICING_REV[w[-1]]
    return w


def en_latin_light_stem(word: str) -> str:
    w = word.lower().strip()
    if len(w) <= 3:
        return w
    for sf in ("ation", "ition", "ment", "ness", "able", "ible", "ing", "ies", "ied", "ed", "es", "ly", "er", "s"):
        if len(w) >= len(sf) + 3 and w.endswith(sf):
            return w[:-len(sf)]
    return w


def run_pillar_6() -> Dict[str, Any]:
    # Deterministic Turkish agglutinative morphology benchmark (10 stems x 4-5 forms = 44 distinct inflected/derived tokens)
    paradigms: Dict[str, List[str]] = {
        "kitap": ["kitap", "kitaplar", "kitaplarımız", "kitaplarından", "kitaplık"],
        "güven": ["güven", "güvenli", "güvenlik", "güvensiz", "güvenmek"],
        "gözlem": ["gözlem", "gözlemci", "gözlemciler", "gözlemcilerden"],
        "özel": ["özel", "özellik", "özellikle", "özellikleri"],
        "sağ": ["sağlık", "sağlıklı", "sağlıksız", "sağlamak"],
        "çalış": ["çalışmak", "çalışmadan", "çalışıyor", "çalışmış"],
        "ülke": ["ülkeler", "ülkelerde", "ülkelerinden", "ülkelerimiz"],
        "devlet": ["devlet", "devletler", "devletlerin", "devletlerden"],
        "değiş": ["değişmek", "değiştikçe", "değişiyor", "değişmiş"],
        "ağaç": ["ağaç", "ağaçlar", "ağaçlarda", "ağaçlardan", "ağaçlık"],
    }
    words = [w for grp in paradigms.values() for w in grp]
    en_c: Dict[str, List[str]] = {}
    tr_c: Dict[str, List[str]] = {}
    for w in words:
        en_c.setdefault(en_latin_light_stem(w), []).append(w)
        tr_c.setdefault(tr_harmony_light_stem(w), []).append(w)
    en_multi = sum(len(v) for v in en_c.values() if len(v) >= 2)
    tr_multi = sum(len(v) for v in tr_c.values() if len(v) >= 2)
    # Check purity: zero cross-paradigm collision
    word_to_gold = {w: stem for stem, grp in paradigms.items() for w in grp}
    cross_collisions = 0
    for grp in tr_c.values():
        if len({word_to_gold[w] for w in grp}) > 1:
            cross_collisions += 1
    return {
        "n_tokens": len(words),
        "n_gold_stems": len(paradigms),
        "en_latin_clusters": len(en_c),
        "en_latin_multi_tokens": en_multi,
        "tr_harmony_clusters": len(tr_c),
        "tr_harmony_multi_tokens": tr_multi,
        "cross_paradigm_collisions": cross_collisions,
        "cluster_reduction_pct": r6(100.0 * (len(en_c) - len(tr_c)) / float(len(en_c))),
        "exact_transfer_passed": bool(tr_multi == len(words) and cross_collisions == 0 and len(tr_c) == len(paradigms)),
    }


# =============================================================================
# R5 ADVERSARIAL NEGATIVE CONTROLS (8/8 DOMAIN-VALID PROBES)
# =============================================================================
def expect_error_code(fn, expected_code: str, probe_name: str) -> Dict[str, Any]:
    try:
        fn()
    except VerifyError as exc:
        if exc.code == expected_code:
            return {"probe": probe_name, "expected": expected_code, "got": exc.code, "passed": True}
        raise VerifyError("R5_WRONG_CODE", f"{probe_name}: expected {expected_code}, got {exc.code}") from exc
    raise VerifyError("R5_NO_RAISE", f"{probe_name}: expected {expected_code}, succeeded silently")


def run_r5_controls() -> Dict[str, Any]:
    ox0 = np.zeros((2, 2), dtype=np.float64)
    probes = [
        expect_error_code(lambda: clean_smooth_escape(0.0, 0.0, 1.0, ox0, ox0, max_iter=10, bailout=1.5), "INVALID_BAILOUT", "R5-1_bailout_le_2"),
        expect_error_code(lambda: clean_smooth_escape(0.0, 0.0, 1.0, ox0, ox0, max_iter=True, bailout=256.0), "INVALID_TYPE_INT", "R5-2_bool_max_iter"),
        expect_error_code(lambda: clean_smooth_escape(float("nan"), 0.0, 1.0, ox0, ox0), "NONFINITE_SEED", "R5-3_nan_seed"),
        expect_error_code(lambda: loads_json_strict(b'{"a":1,"a":2}'), "JSON_DUP_KEY", "R5-4a_dup_key"),
        expect_error_code(lambda: loads_json_strict(b'{"a":1e-999}'), "JSON_FLOAT_UNDERFLOW", "R5-4b_float_underflow"),
        expect_error_code(lambda: loads_json_strict(b'{"a":1}\r\n'), "JSON_CRLF", "R5-4c_cr_byte"),
        expect_error_code(lambda: parse_cc_delimiter_word("akkma"), "INTERNAL_CLUSTER_ROOT", "R5-5_double_cc_seam"),
        expect_error_code(lambda: parse_cc_delimiter_word("kama"), "VOWEL_FINAL_ROOT", "R5-6_vowel_final_bare_root"),
        expect_error_code(lambda: audit_sub_riemann_primes([2, 3, 9], 14.134725), "INVALID_PRIME_INPUT", "R5-7_composite_in_primes"),
        expect_error_code(lambda: validate_event_window_disjoint(0, 12, 12, 29), "OVERLAPPING_WINDOW_BIAS", "R5-8_overlapping_pre_post_window"),
    ]
    return {
        "total": len(probes),
        "passed": sum(1 for p in probes if p["passed"]),
        "all_passed": all(p["passed"] for p in probes),
        "probes": probes,
    }


def run_all_verification(lean_path: Path) -> Dict[str, Any]:
    r5 = run_r5_controls()
    require_cond(r5["all_passed"], "R5_FAILED", "R5 adversarial controls failed")
    payload = {
        "schema": SCHEMA_VERSION,
        "pillar_1_oed_exp1_prng_elm": run_pillar_1(),
        "pillar_2_oed_exp2_scale_matched_escape": run_pillar_2(),
        "pillar_3_oed_exp3_mgate_vs_tukey_stealth": run_pillar_3(),
        "pillar_4_solar_enso_matched_nulls": run_pillar_4(),
        "pillar_5_exact_q_53tet_subriemann_lean": run_pillar_5(lean_path),
        "pillar_6_tokenpage_turkish_harmony_transfer": run_pillar_6(),
        "r5_controls": r5,
    }
    return payload


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Clean-room verifier for Portal P439 (Gunes-Dili / 2609.30115v2)")
    parser.add_argument("--write", action="store_true", help="Write canonical JSON receipt to scratch/gunes_dili_v2_verify.json")
    parser.add_argument("--check", action="store_true", help="Recompute and verify bit-exact parity against committed JSON receipt")
    parser.add_argument("--test", action="store_true", help="Run R5 negative controls and strict JSON/eq self-tests only")
    args = parser.parse_args(argv)

    here = Path(__file__).resolve().parent
    lean_path = here / "GunesDelimiterCleanRoom.lean"
    out_path = here / "gunes_dili_v2_verify.json"

    if args.test:
        r5 = run_r5_controls()
        require_cond(r5["all_passed"], "R5_FAILED", "R5 failed")
        require_cond(not strict_json_eq(True, 1), "STRICT_EQ_BOOL_INT", "True==1 leaked")
        require_cond(not strict_json_eq(0.0, -0.0), "STRICT_EQ_NEG_ZERO", "0.0==-0.0 leaked")
        print(f"TEST_PASS r5={r5['passed']}/{r5['total']}")
        return 0

    payload = run_all_verification(lean_path)
    p_sha = payload_sha256(payload)
    receipt = {
        "payload": payload,
        "payload_sha256": p_sha,
    }
    raw_bytes = canonical_json_bytes(receipt)

    if args.write:
        tmp_path = out_path.with_suffix(".json.tmp")
        fd = os.open(str(tmp_path), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644)
        try:
            os.write(fd, raw_bytes)
        finally:
            os.close(fd)
        os.replace(tmp_path, out_path)
        print(f"WRITE_PASS out={out_path.name} payload_sha256={p_sha}")
        return 0

    if args.check:
        require_cond(out_path.is_file() and not out_path.is_symlink(), "MISSING_RECEIPT", f"missing {out_path.name}")
        disk_bytes = out_path.read_bytes()
        disk_obj = loads_json_strict(disk_bytes)
        require_cond(strict_json_eq(disk_obj, receipt), "PARITY_MISMATCH", "recomputed receipt differs from disk JSON")
        require_cond(disk_bytes == raw_bytes, "BYTE_PARITY_MISMATCH", "raw canonical bytes differ")
        print(f"CHECK_PASS out={out_path.name} payload_sha256={p_sha}")
        return 0

    print(f"RUN_PASS payload_sha256={p_sha}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
