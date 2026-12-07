#!/usr/bin/env python3
"""
Track S169b — Stage-1b Clean-EEG Rapid Kill-Gate Probe (EXP-Q58-CLEAN).

Steelmans Track S169's 3T-MRI hardware confound (ds002725 18.5/37 Hz gradient
harmonics + ~40 Hz low-pass ceiling) using real clean sound-booth non-MRI
human cortical EEG (32 ch, 10,000 Hz -> 250 Hz) from OpenNeuro ds006735
(v2.0.0, CC0, Shan et al. J. Neurosci. 2026) paired with exact precomputed
IDyOM melodic surprisal / entropy & downbeat regressors (maddoxlab/Chimeric_music).

Strict Stage-1b Discipline:
- CPU-only (CUDA_VISIBLE_DEVICES=""), deterministic (seed=20261126), B=200 nulls.
- Strictly equal-duration 2.0 s vs 2.0 s matched windows throughout (zero length bias).
- Zero synthetic proxies, zero bare asserts, zero unseeded RNG, zero personal path literals.
"""
from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import sys
import time
from typing import Any

import numpy as np
from scipy import signal, stats

_ALETHEIA_ROOT = Path(__file__).resolve().parent.parent / "publish" / "aletheia"
if _ALETHEIA_ROOT.is_dir() and str(_ALETHEIA_ROOT) not in sys.path:
    sys.path.insert(0, str(_ALETHEIA_ROOT))
from aletheia import calculus as acalc  # noqa: E402

SEED = 20261126
N_PERM = 200
FS_RAW = 10000.0
FS_EEG = 250.0  # Nyquist = 125 Hz -> unattenuated 30-70 Hz clean gamma!
FS_REG = 125.0
WIN_SEC = 2.0   # Strictly equal-duration 2s / 2s matched windows!
SUBJECTS = ["sub-001", "sub-002", "sub-003", "sub-004"]

PATCH_CHANNELS: dict[str, tuple[str, ...]] = {
    "Aud": ("t7", "t8", "tp9", "tp10", "cp5", "cp6", "ft9", "ft10"),
    "PF": ("fp1", "fp2", "f3", "f4", "f7", "f8", "fz"),
    "Mot": ("fc1", "fc2", "fc5", "fc6", "c3", "c4", "cz"),
    "Par": ("cp1", "cp2", "p3", "p4", "p7", "p8", "pz", "o1", "oz", "o2"),
}
PATCH_NAMES = ("Aud", "PF", "Mot", "Par")
K4_EDGES = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
K4_B_RED = np.array(
    [
        [-1.0, 0.0, 0.0],
        [0.0, -1.0, 0.0],
        [0.0, 0.0, -1.0],
        [1.0, -1.0, 0.0],
        [1.0, 0.0, -1.0],
        [0.0, 1.0, -1.0],
    ],
    dtype=np.float64,
)
K4_EYE3 = np.eye(3, dtype=np.float64)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"S169B_STAGE1B_ERROR: {msg}")


def cache_root() -> Path:
    xdg = os.environ.get("XDG_CACHE_HOME")
    base = Path(xdg) if xdg else (Path.home() / ".cache")
    return base / "aletheia-data" / "ds006735"


def q16(val: float) -> Fraction:
    if not math.isfinite(val):
        return Fraction(0, 1)
    return Fraction(int(round(val * 65536.0)), 65536)


def clean_float(x: float) -> float:
    if not math.isfinite(x):
        return 0.0
    return float(x)


def holm_adjust(pvals: list[float]) -> list[float]:
    m = len(pvals)
    order = sorted(range(m), key=lambda i: pvals[i])
    adj = [1.0] * m
    running = 0.0
    for rank, idx in enumerate(order):
        val = min(1.0, pvals[idx] * (m - rank))
        running = max(running, val)
        adj[idx] = running
    return adj


def perm_p_less(obs: float, null_arr: np.ndarray) -> float:
    return float((1 + np.sum(null_arr <= obs)) / (len(null_arr) + 1))


def perm_p_greater(obs: float, null_arr: np.ndarray) -> float:
    return float((1 + np.sum(null_arr >= obs)) / (len(null_arr) + 1))


def cohens_d_1samp(x: np.ndarray) -> float:
    sd = float(np.std(x, ddof=1)) if len(x) > 1 else 0.0
    return clean_float(float(np.mean(x)) / sd) if sd > 1e-12 else 0.0


def cohens_d_paired(a: np.ndarray, b: np.ndarray) -> float:
    diff = a - b
    sd = float(np.std(diff, ddof=1)) if len(diff) > 1 else 0.0
    return clean_float(float(np.mean(diff)) / sd) if sd > 1e-12 else 0.0


def cohens_d_ind(a: np.ndarray, b: np.ndarray) -> float:
    if len(a) < 2 or len(b) < 2:
        return 0.0
    va = float(np.var(a, ddof=1))
    vb = float(np.var(b, ddof=1))
    pooled = math.sqrt(((len(a) - 1) * va + (len(b) - 1) * vb) / max(1, len(a) + len(b) - 2))
    return clean_float((float(np.mean(a)) - float(np.mean(b))) / pooled) if pooled > 1e-12 else 0.0


# =============================================================================
# Raw 10 kHz Clean-Spectrum Audit & 10,000 Hz -> 250 Hz Preprocessing
# =============================================================================

def parse_vhdr_scales(vhdr_path: Path) -> dict[str, float]:
    """Read exact BrainVision per-channel resolution scaling factor (in microvolts)."""
    require(vhdr_path.is_file(), f"Missing VHDR: {vhdr_path.name}")
    scales: dict[str, float] = {}
    in_ch = False
    for line in vhdr_path.read_text(encoding="utf-8", errors="ignore").splitlines():
        ls = line.strip()
        if ls == "[Channel Infos]":
            in_ch = True
            continue
        if ls.startswith("[") and ls != "[Channel Infos]":
            in_ch = False
        if in_ch and ls.startswith("Ch") and "=" in ls:
            rhs = ls.split("=", 1)[1]
            parts = rhs.split(",")
            name = parts[0].strip().lower()
            res = float(parts[2].strip()) if len(parts) >= 3 and parts[2].strip() else 1.0
            scales[name] = res
    return scales


def inspect_and_preprocess_slice(
    slice_path: Path,
    n_channels: int,
    ch_names: list[str],
    ch_scales_uv: dict[str, float],
    pad_pre_samp: int,
    n_stim_samp: int,
) -> tuple[np.ndarray, np.ndarray, dict[str, float]]:
    """Load raw 10 kHz float32 slice, apply exact VHDR uV scale, audit clean PSD, downsample to 250 Hz."""
    require(slice_path.is_file(), f"Missing EEG slice: {slice_path.name}")
    raw = np.fromfile(slice_path, dtype="<f4")
    require(raw.size % n_channels == 0, f"Slice size not divisible by {n_channels}: {slice_path.name}")
    n_samp = raw.size // n_channels
    data = raw.reshape(n_samp, n_channels).T.astype(np.float64)

    idx_map = {c.lower(): i for i, c in enumerate(ch_names)}
    ch_names_32 = [c for p in PATCH_NAMES for c in PATCH_CHANNELS[p]]
    ch_idx = [idx_map[c] for c in ch_names_32]
    scales = np.array([ch_scales_uv.get(c, 1.0) for c in ch_names_32], dtype=np.float64)
    eeg_raw = data[ch_idx] * scales[:, None]

    # Trim to stimulus core for raw 10 kHz spectrum check (calibrated uV, before any notch/filter)
    core = eeg_raw[:, pad_pre_samp : pad_pre_samp + n_stim_samp]
    core_car = core - core.mean(axis=0, keepdims=True)
    f_psd, pxx = signal.welch(core_car, fs=FS_RAW, nperseg=16384, axis=1)
    pxx_m = pxx.mean(axis=0)

    def band_mean(lo: float, hi: float) -> float:
        m = (f_psd >= lo) & (f_psd <= hi)
        return float(pxx_m[m].mean()) if np.any(m) else 0.0

    def line_peak_ratio(f0: float) -> tuple[float, float]:
        pk = float(pxx_m[np.argmin(np.abs(f_psd - f0))])
        flank = ((f_psd >= f0 - 3.0) & (f_psd <= f0 - 1.2)) | ((f_psd >= f0 + 1.2) & (f_psd <= f0 + 3.0))
        fl = float(np.median(pxx_m[flank])) if np.any(flank) else 1e-12
        return pk, pk / (fl + 1e-12)

    p18, r18 = line_peak_ratio(18.5)
    p37, r37 = line_peak_ratio(37.0)
    p60, r60 = line_peak_ratio(60.0)
    g30_70 = 0.5 * (band_mean(30.0, 57.0) + band_mean(63.0, 70.0))
    g45_70 = float(
        np.mean(pxx_m[((f_psd >= 45.0) & (f_psd <= 57.0)) | ((f_psd >= 63.0) & (f_psd <= 70.0))])
    )
    dt_pow = band_mean(1.0, 8.0)

    # Re-reference: primary CAR + secondary linked-mastoid (TP9/TP10, maddoxlab standard)
    eeg_car = eeg_raw - eeg_raw.mean(axis=0, keepdims=True)
    tp9_i = ch_names_32.index("tp9")
    tp10_i = ch_names_32.index("tp10")
    mast = 0.5 * (eeg_raw[tp9_i] + eeg_raw[tp10_i])
    eeg_mast = eeg_raw - mast[None, :]

    def clean_and_downsample_32(sig_10k: np.ndarray) -> np.ndarray:
        s_1k = signal.resample_poly(sig_10k, 1, 10, axis=1)
        s_250 = signal.resample_poly(s_1k, 1, 4, axis=1)
        sos_hp = signal.butter(3, 0.5, btype="highpass", fs=FS_EEG, output="sos")
        s_250 = signal.sosfiltfilt(sos_hp, s_250, axis=1)
        b60, a60 = signal.iirnotch(60.0, 30.0, fs=FS_EEG)
        s_250 = signal.filtfilt(b60, a60, s_250, axis=1)
        b120, a120 = signal.iirnotch(120.0, 30.0, fs=FS_EEG)
        s_250 = signal.filtfilt(b120, a120, s_250, axis=1)
        i0 = int(round(pad_pre_samp / 40.0))
        n_out = int(round(n_stim_samp / 40.0))
        return s_250[:, i0 : i0 + n_out]

    def to_patches(s_trim: np.ndarray) -> np.ndarray:
        patches = np.zeros((4, s_trim.shape[1]), dtype=np.float64)
        off = 0
        for p_i, p_name in enumerate(PATCH_NAMES):
            cnt = len(PATCH_CHANNELS[p_name])
            patches[p_i] = s_trim[off : off + cnt].mean(axis=0)
            off += cnt
        return patches

    s32_car = clean_and_downsample_32(eeg_car)
    s32_mast = clean_and_downsample_32(eeg_mast)
    patches_car = to_patches(s32_car)
    patches_mast = to_patches(s32_mast)

    # Verify post-HP/post-notch calibrated 32-ch PSD at 250 Hz
    f_250, pxx_250 = signal.welch(s32_car, fs=FS_EEG, nperseg=1024, axis=1)
    pxx_250_m = pxx_250.mean(axis=0)
    dt_post = float(pxx_250_m[(f_250 >= 1.0) & (f_250 <= 8.0)].mean())
    p60_post = float(pxx_250_m[np.argmin(np.abs(f_250 - 60.0))])
    g45_post = float(
        np.mean(pxx_250_m[((f_250 >= 45.0) & (f_250 <= 57.0)) | ((f_250 >= 63.0) & (f_250 <= 70.0))])
    )

    psd_diag = {
        "psd_1_8hz_raw_uV2_Hz": clean_float(dt_pow),
        "psd_1_8hz_postHP_uV2_Hz": clean_float(dt_post),
        "psd_8_24hz_raw_uV2_Hz": clean_float(band_mean(8.0, 24.0)),
        "psd_18p5hz_uV2_Hz": clean_float(p18),
        "psd_18p5hz_peak_to_flank": clean_float(r18),
        "psd_37p0hz_uV2_Hz": clean_float(p37),
        "psd_37p0hz_peak_to_flank": clean_float(r37),
        "psd_60p0hz_raw_uV2_Hz": clean_float(p60),
        "psd_60p0hz_raw_peak_to_flank": clean_float(r60),
        "psd_60p0hz_post_notch_uV2_Hz": clean_float(p60_post),
        "psd_30_70hz_excl60_uV2_Hz": clean_float(g30_70),
        "psd_45_70hz_excl60_uV2_Hz": clean_float(g45_70),
        "psd_45_70hz_post250_32ch_uV2_Hz": clean_float(g45_post),
        "gamma45_to_theta_ratio": clean_float(g45_70 / (dt_pow + 1e-12)),
        "gamma45_to_theta_postHP_ratio": clean_float(g45_post / (dt_post + 1e-12)),
    }
    return patches_car, patches_mast, psd_diag


# =============================================================================
# IDyOM Regressor Alignment & High-Surprisal Tension -> Low-Surprisal Resolution
# =============================================================================

def align_regressors_250(
    reg_npz: dict[str, np.ndarray],
    reg_idx: int,
    n_samp_250: int,
) -> tuple[np.ndarray, dict[str, np.ndarray]]:
    """Map exact 125 Hz IDyOM + onset impulse trains to 250 Hz grid (zero smearing)."""
    keys = ("onset", "sp", "hp", "so", "ho", "db_both")
    raw_dict: dict[str, np.ndarray] = {}
    feats = np.zeros((len(keys), n_samp_250), dtype=np.float64)
    for k_i, k in enumerate(keys):
        arr125 = reg_npz[f"r{reg_idx}_{k}"].astype(np.float64)
        arr250 = np.zeros(n_samp_250, dtype=np.float64)
        n_copy = min(len(arr125), (n_samp_250 + 1) // 2)
        arr250[0 : 2 * n_copy : 2] = arr125[:n_copy]
        raw_dict[k] = arr250
        # Z-score for TRF stability (matching maddoxlab convention)
        sd = float(np.std(arr250))
        feats[k_i] = (arr250 - float(np.mean(arr250))) / (sd + 1e-9)
    return feats, raw_dict


def extract_surprisal_resolution_boundaries(
    raw_reg: dict[str, np.ndarray],
    n_samp_250: int,
    max_peaks: int = 6,
) -> list[dict[str, float]]:
    """
    Detect non-overlapping IDyOM High-Surprisal Tension -> Low-Surprisal Resolution
    transitions ("the click") on strictly equal 2.0 s pre/post windows!
    """
    w = int(round(WIN_SEC * FS_EEG))  # 500 samples = 2.0 s
    s_tot = raw_reg["sp"] + raw_reg["so"]
    on = (raw_reg["onset"] > 0.0).astype(np.float64)
    cs_s = np.concatenate([[0.0], np.cumsum(s_tot)])
    cs_n = np.concatenate([[0.0], np.cumsum(on)])

    # Restrict tau to [3.5 s, dur - 3.0 s] so [tau-2s, tau] starts >= 1.5 s (past onset transient)
    lo_i = int(round(3.5 * FS_EEG))
    hi_i = n_samp_250 - int(round(3.0 * FS_EEG))
    if hi_i <= lo_i:
        return []

    idx_grid = np.arange(lo_i, hi_i, dtype=np.int64)
    n_pre = cs_n[idx_grid] - cs_n[idx_grid - w]
    n_post = cs_n[idx_grid + w] - cs_n[idx_grid]
    mean_pre = (cs_s[idx_grid] - cs_s[idx_grid - w]) / np.maximum(n_pre, 1.0)
    mean_post = (cs_s[idx_grid + w] - cs_s[idx_grid]) / np.maximum(n_post, 1.0)
    # Require >= 2 notes in both pre and post 2s windows so surprisal is well-defined
    valid = (n_pre >= 2.0) & (n_post >= 2.0)
    drop = np.where(valid, mean_pre - mean_post, -1e9)

    # Smooth drop slightly (100 ms boxcar) to find robust local maxima >= 4.0 s apart
    kern = np.ones(25, dtype=np.float64) / 25.0
    drop_sm = np.convolve(np.where(valid, mean_pre - mean_post, 0.0), kern, mode="same")
    peaks, _ = signal.find_peaks(drop_sm, distance=int(round(4.0 * FS_EEG)), prominence=0.15)
    cand = [int(p) for p in peaks if valid[p] and drop[p] > 0.25]
    cand.sort(key=lambda p: float(drop[p]), reverse=True)
    chosen = sorted(cand[:max_peaks])

    out: list[dict[str, float]] = []
    for p in chosen:
        c_i = int(idx_grid[p])
        out.append({
            "sample": float(c_i),
            "time_s": float(c_i / FS_EEG),
            "surprisal_pre_2s": float(mean_pre[p]),
            "surprisal_post_2s": float(mean_post[p]),
            "surprisal_drop": float(drop[p]),
            "n_notes_pre": float(n_pre[p]),
            "n_notes_post": float(n_post[p]),
        })
    return out


# =============================================================================
# Arm 1: Exact Q16.16 & Batch-Vectorized Cech 1-Cocycle Obstruction ⧇
# =============================================================================

def exact_cech_k4_acalc(omega: np.ndarray, weights: np.ndarray) -> Fraction:
    edges_q = tuple(
        (u, v, max(Fraction(1, 65536), q16(float(w))))
        for (u, v), w in zip(K4_EDGES, weights)
    )
    omega_q = tuple(q16(float(x)) for x in omega)
    g = acalc.WeightedGraph(n_verts=4, edges=edges_q, boundary=(0,))
    return acalc.op_cohom_obstruction(acalc.OneCochain(graph=g, omega=omega_q))


def cech_k4_fast(omega: np.ndarray, weights: np.ndarray) -> float:
    w = np.maximum(1.0 / 65536.0, weights)
    norm_sq = float(np.sum(w * omega * omega))
    if norm_sq <= 1e-15:
        return 0.0
    wb = w[:, None] * K4_B_RED
    l_red = K4_B_RED.T @ wb
    rhs = wb.T @ omega
    phi_red = np.linalg.solve(l_red + 1e-12 * K4_EYE3, rhs)
    harm = omega - (K4_B_RED @ phi_red)
    return float(np.sum(w * harm * harm) / norm_sq)


def cech_k4_batch(omega_b: np.ndarray, weights_b: np.ndarray) -> np.ndarray:
    w = np.maximum(1.0 / 65536.0, weights_b)
    norm_sq = np.sum(w * omega_b * omega_b, axis=1)
    wb = w[:, :, None] * K4_B_RED[None, :, :]
    l_red = np.einsum("ei,bej->bij", K4_B_RED, wb) + 1e-12 * K4_EYE3[None, :, :]
    rhs = np.einsum("bei,be->bi", wb, omega_b)
    phi_red = np.linalg.solve(l_red, rhs[:, :, None])[:, :, 0]
    grad = np.einsum("ei,bi->be", K4_B_RED, phi_red)
    harm = omega_b - grad
    harm_sq = np.sum(w * harm * harm, axis=1)
    return np.where(norm_sq > 1e-15, harm_sq / np.maximum(norm_sq, 1e-15), 0.0)


def window_cech_cocycle(u_patches: np.ndarray, i0: int, i1: int) -> tuple[np.ndarray, np.ndarray]:
    seg = u_patches[:, i0:i1]
    omega = np.empty(6, dtype=np.float64)
    weights = np.empty(6, dtype=np.float64)
    for e_i, (a, b) in enumerate(K4_EDGES):
        csd = np.mean(seg[a] * np.conj(seg[b]))
        omega[e_i] = float(np.angle(csd) / math.pi)
        weights[e_i] = float(np.abs(csd))
    return omega, weights


def prefix_cech_batch(u_patches: np.ndarray, starts: np.ndarray, w_len: int) -> np.ndarray:
    t_len = u_patches.shape[1]
    cs = np.zeros((6, t_len + 1), dtype=np.complex128)
    for e_i, (a, b) in enumerate(K4_EDGES):
        cs[e_i, 1:] = np.cumsum(u_patches[a] * np.conj(u_patches[b]))
    csd_b = (cs[:, starts + w_len] - cs[:, starts]).T / float(w_len)
    return cech_k4_batch(np.angle(csd_b) / math.pi, np.abs(csd_b))


def iaaft_surrogates_batch(x: np.ndarray, n_surr: int, rng: np.random.Generator, n_iter: int = 6) -> np.ndarray:
    n = len(x)
    x_sorted = np.sort(x)
    amp = np.abs(np.fft.rfft(x))
    surr = np.empty((n_surr, n), dtype=np.float64)
    for b in range(n_surr):
        surr[b] = rng.permutation(x)
    for _ in range(n_iter):
        fft_s = np.fft.rfft(surr, axis=1)
        spec_matched = np.fft.irfft(amp[None, :] * np.exp(1j * np.angle(fft_s)), n=n, axis=1)
        ranks = np.argsort(np.argsort(spec_matched, axis=1), axis=1)
        surr = x_sorted[ranks]
    return surr


# =============================================================================
# Arm 2: TRF, Schur ⧄, Dark-Mode ⧅, Krein ⦺, Clean-Gamma 1-8 -> 30-70 Hz PAC
# =============================================================================

def build_lag_design(x_feat: np.ndarray, lags_samp: tuple[int, ...]) -> np.ndarray:
    d, t_len = x_feat.shape
    out = np.zeros((t_len, d * len(lags_samp)), dtype=np.float64)
    for k, lag in enumerate(lags_samp):
        if lag == 0:
            out[:, k * d : (k + 1) * d] = x_feat.T
        elif lag > 0:
            out[lag:, k * d : (k + 1) * d] = x_feat[:, :-lag].T
        else:
            out[:lag, k * d : (k + 1) * d] = x_feat[:, -lag:].T
    return out


def tort_pac_mi(phase_low: np.ndarray, amp_high: np.ndarray, n_bins: int = 18) -> float:
    bin_idx = np.clip(np.floor(((phase_low + math.pi) / (2.0 * math.pi)) * n_bins).astype(np.int64), 0, n_bins - 1)
    sums = np.bincount(bin_idx, weights=amp_high, minlength=n_bins)
    cnts = np.bincount(bin_idx, minlength=n_bins)
    means = np.where(cnts > 0, sums / np.maximum(cnts, 1), 0.0)
    tot = float(np.sum(means))
    if tot <= 1e-15:
        return 0.0
    p = means / tot
    nz = p > 0
    return max(0.0, (math.log(n_bins) - (-float(np.sum(p[nz] * np.log(p[nz]))))) / math.log(n_bins))


def tort_pac_circ_batch(phase_4: np.ndarray, amp_4: np.ndarray, shifts: np.ndarray, n_bins: int = 18) -> np.ndarray:
    w_len = phase_4.shape[1]
    b_cnt = len(shifts)
    idx_base = np.arange(w_len)[None, :]
    rolled_idx = (idx_base - shifts[:, None]) % w_len
    out = np.zeros(b_cnt, dtype=np.float64)
    log_nb = math.log(n_bins)
    for p_i in range(4):
        b_idx = np.clip(np.floor(((phase_4[p_i] + math.pi) / (2.0 * math.pi)) * n_bins).astype(np.int64), 0, n_bins - 1)
        cnts = np.bincount(b_idx, minlength=n_bins).astype(np.float64)
        inv_cnts = np.where(cnts > 0, 1.0 / np.maximum(cnts, 1.0), 0.0)
        one_hot = np.zeros((n_bins, w_len), dtype=np.float64)
        one_hot[b_idx, np.arange(w_len)] = inv_cnts[b_idx]
        amps_b = amp_4[p_i][rolled_idx]
        means = amps_b @ one_hot.T
        tots = np.sum(means, axis=1, keepdims=True)
        probs = np.where(tots > 1e-15, means / np.maximum(tots, 1e-15), 0.0)
        ent = -np.sum(np.where(probs > 0, probs * np.log(np.maximum(probs, 1e-30)), 0.0), axis=1)
        out += np.maximum(0.0, (log_nb - ent) / log_nb)
    return out / 4.0


def schur_and_dark_mode_window(y_win: np.ndarray, x_win: np.ndarray) -> dict[str, float]:
    yc = y_win - y_win.mean(axis=1, keepdims=True)
    xc = x_win - x_win.mean(axis=1, keepdims=True)
    n = max(1, y_win.shape[1] - 1)
    m_yy = (yc @ yc.T) / n
    m_yx = (yc @ xc.T) / n
    m_xx = 0.5 * (((xc @ xc.T) / n) + ((xc @ xc.T) / n).T)
    evals, evecs = np.linalg.eigh(m_xx)
    tot_x = float(np.sum(np.maximum(evals, 0.0))) + 1e-12
    dark_mask = (evals / tot_x) < 0.10
    if not np.any(dark_mask):
        dark_mask[0] = True
    act_mask = ~dark_mask
    if np.any(act_mask):
        v_act = evecs[:, act_mask]
        m_xx_pinv = (v_act * (1.0 / np.maximum(evals[act_mask], 1e-9))[None, :]) @ v_act.T
    else:
        m_xx_pinv = np.zeros_like(m_xx)
    tr_yy = float(np.trace(m_yy))
    tr_schur = float(tr_yy - np.sum((m_yx @ m_xx_pinv) * m_yx))
    c_dark = m_yx @ evecs[:, dark_mask]
    dark_norm = float(np.linalg.norm(c_dark, ord="fro"))
    return {
        "tr_yy": tr_yy,
        "tr_schur": tr_schur,
        "schur_frac": tr_schur / (tr_yy + 1e-12),
        "dark_norm": dark_norm,
        "dark_norm_rel": dark_norm / (math.sqrt(tr_yy * tot_x) + 1e-12),
        "dim_dark": float(np.sum(dark_mask)),
    }


def schur_dark_circ_batch(y_full: np.ndarray, x_win: np.ndarray, starts: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    w_len = x_win.shape[1]
    n = max(1, w_len - 1)
    xc = x_win - x_win.mean(axis=1, keepdims=True)
    m_xx = 0.5 * (((xc @ xc.T) / n) + ((xc @ xc.T) / n).T)
    evals, evecs = np.linalg.eigh(m_xx)
    tot_x = float(np.sum(np.maximum(evals, 0.0))) + 1e-12
    dark_mask = (evals / tot_x) < 0.10
    if not np.any(dark_mask):
        dark_mask[0] = True
    act_mask = ~dark_mask
    if np.any(act_mask):
        v_act = evecs[:, act_mask]
        m_xx_pinv = (v_act * (1.0 / np.maximum(evals[act_mask], 1e-9))[None, :]) @ v_act.T
    else:
        m_xx_pinv = np.zeros_like(m_xx)
    v_dark = evecs[:, dark_mask]

    idx = starts[:, None] + np.arange(w_len)[None, :]
    y_b = y_full[:, idx].transpose(1, 0, 2)
    yc = y_b - y_b.mean(axis=2, keepdims=True)
    tr_yy = np.sum(yc * yc, axis=(1, 2)) / n
    m_yx = np.einsum("biw,jw->bij", yc, xc) / n
    quad = np.einsum("bij,jk,bik->b", m_yx, m_xx_pinv, m_yx)
    schur_frac = (tr_yy - quad) / (tr_yy + 1e-12)
    c_dark = np.einsum("bij,jk->bik", m_yx, v_dark)
    dark_norm = np.sqrt(np.sum(c_dark * c_dark, axis=(1, 2)))
    dark_rel = dark_norm / (np.sqrt(tr_yy * tot_x) + 1e-12)
    return schur_frac, dark_rel


def exact_gobs_acalc_check(y_win: np.ndarray, x_win: np.ndarray) -> dict[str, Any]:
    yc = y_win - y_win.mean(axis=1, keepdims=True)
    xc = x_win - x_win.mean(axis=1, keepdims=True)
    n = max(1, y_win.shape[1] - 1)
    m_yy = (yc @ yc.T) / n
    m_yx = (yc @ xc.T) / n
    m_xx = 0.5 * (((xc @ xc.T) / n) + ((xc @ xc.T) / n).T)
    evals, evecs = np.linalg.eigh(m_xx)
    v_act_q = [[q16(float(evecs[r, c])) for c in range(1, 4)] for r in range(4)]
    lam_q = [max(Fraction(1, 65536), q16(float(evals[c]))) for c in range(1, 4)]
    m_xx_q = [[Fraction(0)] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            m_xx_q[i][j] = sum(lam_q[k] * v_act_q[i][k] * v_act_q[j][k] for k in range(3))
    m_yy_s = 0.5 * (m_yy + m_yy.T)
    m_rows = [[Fraction(0)] * 8 for _ in range(8)]
    for i in range(4):
        for j in range(4):
            m_rows[i][j] = q16(float(m_yy_s[i, j]))
            qyx = q16(float(m_yx[i, j]))
            m_rows[i][4 + j] = qyx
            m_rows[4 + j][i] = qyx
            m_rows[4 + i][4 + j] = m_xx_q[i][j]
    m_exact = tuple(tuple(row) for row in m_rows)
    elim = acalc.IndexSet((4, 5, 6, 7))
    schur_q = acalc.op_schur_pushforward(m_exact, elim)
    shadow_q = acalc.op_dark_mode_shadow(m_exact, elim)
    tr_schur_q = sum((schur_q[i][i] for i in range(4)), Fraction(0))
    return {
        "tr_schur_q_float": float(tr_schur_q),
        "dim_dark_exact": shadow_q.dim_dark,
        "r_cross_exact": shadow_q.r_cross,
    }


def directed_lag_sym(y_win: np.ndarray, lag: int = 12) -> np.ndarray:
    """Directed lag-coupled symmetric shift at 48 ms (12 samples at 250 Hz, matching S169)."""
    yc = y_win - y_win.mean(axis=1, keepdims=True)
    y0 = yc[:, :-lag]
    y1 = yc[:, lag:]
    c_lag = (y0 @ y1.T) / max(1, y0.shape[1] - 1)
    return 0.5 * (c_lag + c_lag.T)


# =============================================================================
# Per-Subject Deterministic Worker (Parallel Across 4 CPU Cores)
# =============================================================================

def process_subject(args: tuple[int, str, list[dict[str, Any]], str]) -> dict[str, Any]:
    s_idx, sub, sub_slices, cache_str = args
    t_sub = time.time()
    rng = np.random.default_rng(SEED + 1009 * s_idx)
    croot = Path(cache_str)

    reg_npz_obj = np.load(croot / "regressors" / "regressors_125hz.npz")
    reg_npz = {k: reg_npz_obj[k] for k in reg_npz_obj.files}

    sos_dt = signal.butter(3, [1.0, 8.0], btype="bandpass", fs=FS_EEG, output="sos")
    sos_ab = signal.butter(3, [8.0, 24.0], btype="bandpass", fs=FS_EEG, output="sos")
    sos_beta = signal.butter(3, [12.0, 30.0], btype="bandpass", fs=FS_EEG, output="sos")
    sos_gamma = signal.butter(3, [30.0, 70.0], btype="bandpass", fs=FS_EEG, output="sos")
    sos_g_low = signal.butter(3, [30.0, 55.0], btype="bandpass", fs=FS_EEG, output="sos")

    # TRF lags: 0..480 ms at 40 ms step (13 lags at 250 Hz)
    lags_trf = tuple(range(0, 121, 10))
    w_len = int(round(WIN_SEC * FS_EEG))  # 500 samples = EXACTLY 2.0 s!

    trials: list[dict[str, Any]] = []
    psd_list: list[dict[str, float]] = []
    ch_scales_uv = parse_vhdr_scales(croot / sub / "eeg" / f"{sub}_task-ChimericMusic_eeg.vhdr")

    for sl in sub_slices:
        p_car, p_mast, psd_d = inspect_and_preprocess_slice(
            croot / sl["rel_path"],
            int(sl["n_channels"]),
            list(sl["channels"]),
            ch_scales_uv,
            int(sl["pad_pre_samp"]),
            int(sl["n_stim_samp"]),
        )
        psd_list.append(psd_d)
        t_len = p_car.shape[1]
        feats_6, raw_reg = align_regressors_250(reg_npz, int(sl["reg_idx"]), t_len)
        bounds = extract_surprisal_resolution_boundaries(raw_reg, t_len, max_peaks=6)

        y_dt = signal.sosfiltfilt(sos_dt, p_car, axis=1)
        y_dt_mast = signal.sosfiltfilt(sos_dt, p_mast, axis=1)
        y_ab = signal.sosfiltfilt(sos_ab, p_car, axis=1)
        y_beta = signal.sosfiltfilt(sos_beta, p_car, axis=1)
        y_gamma = signal.sosfiltfilt(sos_gamma, p_car, axis=1)
        y_glow = signal.sosfiltfilt(sos_g_low, p_car, axis=1)

        # Smooth 4-feature stimulus block X_gobs for Schur/Dark-Mode (200 ms Gaussian kernel)
        # prevents sparse-impulse rank collapse inside 2s windows
        gk_t = np.arange(-25, 26, dtype=np.float64)
        gk = np.exp(-0.5 * (gk_t / 8.0) ** 2)
        gk /= np.sum(gk)
        x_gobs = np.vstack([
            np.convolve(feats_6[0], gk, mode="same"),
            np.convolve(feats_6[1], gk, mode="same"),
            np.convolve(feats_6[2], gk, mode="same"),
            np.convolve(feats_6[3], gk, mode="same"),
        ])

        trials.append({
            "reg_idx": int(sl["reg_idx"]),
            "stim_name": str(sl["stim_name"]),
            "type": int(sl["type"]),  # 0=original, 1=chimeric
            "t_len": t_len,
            "feats_6": feats_6,
            "raw_reg": raw_reg,
            "x_gobs": x_gobs,
            "x_des_full": build_lag_design(feats_6, lags_trf),
            "x_des_ac": build_lag_design(feats_6[:1], lags_trf),  # onset-only linear acoustic
            "y_dt": y_dt,
            "y_dt_mast": y_dt_mast,
            "y_ab": y_ab,
            "y_beta": y_beta,
            "y_gamma": y_gamma,
            "y_glow": y_glow,
            "bounds": bounds,
        })

    # Average PSD diagnostics across subject's 6 clean slices
    psd_diag = {
        k: clean_float(float(np.mean([d[k] for d in psd_list])))
        for k in psd_list[0].keys()
    }

    # --- Out-of-Sample LOTO Ridge TRF (Positive Control + Residualization) ---
    trf_r_all: list[float] = []
    trf_r_orig: list[float] = []
    trf_r_chim: list[float] = []
    trf_r_null = np.zeros(N_PERM, dtype=np.float64)

    # Whole-trial matched 2.0 s windows (Original vs Chimeric)
    win_cech_dt_orig: list[float] = []
    win_cech_dt_chim: list[float] = []
    win_cech_mast_orig: list[float] = []
    win_cech_mast_chim: list[float] = []
    win_cech_ab_orig: list[float] = []
    win_cech_ab_chim: list[float] = []
    win_cech_g_orig: list[float] = []
    win_cech_g_chim: list[float] = []
    win_pac_g_orig: list[float] = []
    win_pac_g_chim: list[float] = []
    win_pac_b_orig: list[float] = []
    win_pac_b_chim: list[float] = []
    win_schur_orig: list[float] = []
    win_schur_chim: list[float] = []
    win_dark_orig: list[float] = []
    win_dark_chim: list[float] = []

    # Boundary-locked equal 2s/2s IDyOM High-Surprisal Tension -> Low-Surprisal Resolution
    b_cech_dt: dict[int, list[float]] = {0: [], 1: []}
    b_cech_mast: dict[int, list[float]] = {0: [], 1: []}
    b_cech_ab: dict[int, list[float]] = {0: [], 1: []}
    b_cech_g: dict[int, list[float]] = {0: [], 1: []}
    b_cech_dt_iaaft: dict[int, np.ndarray] = {0: np.zeros(N_PERM), 1: np.zeros(N_PERM)}
    b_cech_dt_jitter: dict[int, np.ndarray] = {0: np.zeros(N_PERM), 1: np.zeros(N_PERM)}

    b_schur_delta: dict[int, list[float]] = {0: [], 1: []}
    b_schur_match: dict[int, list[float]] = {0: [], 1: []}
    b_schur_circ: dict[int, np.ndarray] = {0: np.zeros(N_PERM), 1: np.zeros(N_PERM)}
    b_dark_delta: dict[int, list[float]] = {0: [], 1: []}
    b_dark_match: dict[int, list[float]] = {0: [], 1: []}
    b_dark_circ: dict[int, np.ndarray] = {0: np.zeros(N_PERM), 1: np.zeros(N_PERM)}

    b_pac_g_res: dict[int, list[float]] = {0: [], 1: []}
    b_pac_g_tens: dict[int, list[float]] = {0: [], 1: []}
    b_pac_g_match: dict[int, list[float]] = {0: [], 1: []}
    b_pac_g_circ: dict[int, np.ndarray] = {0: np.zeros(N_PERM), 1: np.zeros(N_PERM)}

    b_pac_gl_res: dict[int, list[float]] = {0: [], 1: []}
    b_pac_gl_tens: dict[int, list[float]] = {0: [], 1: []}
    b_pac_gl_match: dict[int, list[float]] = {0: [], 1: []}
    b_pac_gl_circ: dict[int, np.ndarray] = {0: np.zeros(N_PERM), 1: np.zeros(N_PERM)}

    b_pac_b_res: dict[int, list[float]] = {0: [], 1: []}
    b_pac_b_tens: dict[int, list[float]] = {0: [], 1: []}
    b_pac_b_match: dict[int, list[float]] = {0: [], 1: []}
    b_pac_b_circ: dict[int, np.ndarray] = {0: np.zeros(N_PERM), 1: np.zeros(N_PERM)}

    krein_inertias: dict[int, list[tuple[int, int, int]]] = {0: [], 1: []}
    psd_coherence_inertias: list[tuple[int, int, int]] = []
    exact_cech_max_err = 0.0
    exact_gobs_check: dict[str, Any] = {}

    for ti, tr in enumerate(trials):
        tt = tr["type"]
        t_len = tr["t_len"]
        others = [trials[j] for j in range(len(trials)) if j != ti]

        # (1) Full 6-feature LOTO TRF positive control (onset + IDyOM sp/hp/so/ho + downbeat)
        x_tr_f = np.vstack([o["x_des_full"] for o in others])
        y_tr_dt = np.vstack([o["y_dt"].T for o in others])
        pf = x_tr_f.shape[1]
        lam_f = 10.0 * float(np.trace(x_tr_f.T @ x_tr_f)) / pf
        w_full = np.linalg.solve(x_tr_f.T @ x_tr_f + lam_f * np.eye(pf), x_tr_f.T @ y_tr_dt)
        y_hat_full = (tr["x_des_full"] @ w_full).T

        # Trim first 1.0 s transient for TRF correlation
        c0 = int(round(1.0 * FS_EEG))
        yd = tr["y_dt"][:, c0:]
        yh = y_hat_full[:, c0:]
        n_c = yd.shape[1]
        yd_z = (yd - yd.mean(axis=1, keepdims=True)) / (yd.std(axis=1, keepdims=True) + 1e-12)
        yh_z = (yh - yh.mean(axis=1, keepdims=True)) / (yh.std(axis=1, keepdims=True) + 1e-12)
        r_tr = float(np.mean(np.sum(yd_z * yh_z, axis=1) / n_c))
        trf_r_all.append(r_tr)
        if tt == 0:
            trf_r_orig.append(r_tr)
        else:
            trf_r_chim.append(r_tr)
        cc_full = np.fft.irfft(np.fft.rfft(yd_z, axis=1) * np.conj(np.fft.rfft(yh_z, axis=1)), n=n_c, axis=1) / n_c
        cc_mean = np.mean(cc_full, axis=0)
        sh_trf = rng.integers(int(4 * FS_EEG), n_c - int(4 * FS_EEG), size=N_PERM)
        trf_r_null += cc_mean[sh_trf]

        # (2) Linear acoustic-onset TRF residualization (removes linear evoked onset ERP!)
        x_tr_a = np.vstack([o["x_des_ac"] for o in others])
        pa = x_tr_a.shape[1]
        lam_a = 10.0 * float(np.trace(x_tr_a.T @ x_tr_a)) / pa
        xtx_a_inv = np.linalg.inv(x_tr_a.T @ x_tr_a + lam_a * np.eye(pa))
        y_resid_dt = tr["y_dt"] - (tr["x_des_ac"] @ (xtx_a_inv @ (x_tr_a.T @ y_tr_dt))).T
        y_tr_g = np.vstack([o["y_gamma"].T for o in others])
        y_tr_gl = np.vstack([o["y_glow"].T for o in others])
        y_tr_b = np.vstack([o["y_beta"].T for o in others])
        y_resid_g = tr["y_gamma"] - (tr["x_des_ac"] @ (xtx_a_inv @ (x_tr_a.T @ y_tr_g))).T
        y_resid_gl = tr["y_glow"] - (tr["x_des_ac"] @ (xtx_a_inv @ (x_tr_a.T @ y_tr_gl))).T
        y_resid_b = tr["y_beta"] - (tr["x_des_ac"] @ (xtx_a_inv @ (x_tr_a.T @ y_tr_b))).T

        # Analytic signals for Cech & PAC
        z_dt = signal.hilbert(tr["y_dt"], axis=1)
        u_dt = z_dt / (np.abs(z_dt) + 1e-12)
        z_dt_m = signal.hilbert(tr["y_dt_mast"], axis=1)
        u_dt_m = z_dt_m / (np.abs(z_dt_m) + 1e-12)
        z_ab = signal.hilbert(tr["y_ab"], axis=1)
        u_ab = z_ab / (np.abs(z_ab) + 1e-12)
        z_g = signal.hilbert(tr["y_gamma"], axis=1)
        u_g = z_g / (np.abs(z_g) + 1e-12)

        phase_dt_r = np.angle(signal.hilbert(y_resid_dt, axis=1))
        amp_g_r = np.abs(signal.hilbert(y_resid_g, axis=1))
        amp_gl_r = np.abs(signal.hilbert(y_resid_gl, axis=1))
        amp_b_r = np.abs(signal.hilbert(y_resid_b, axis=1))

        # (3) Whole-trial non-overlapping strictly equal 2.0 s windows (skip first/last 1.5 s)
        s0_w = int(round(1.5 * FS_EEG))
        s1_w = t_len - int(round(1.5 * FS_EEG))
        win_starts = np.arange(s0_w, s1_w - w_len + 1, w_len, dtype=np.int64)
        c_dt_w = prefix_cech_batch(u_dt, win_starts, w_len).tolist()
        c_m_w = prefix_cech_batch(u_dt_m, win_starts, w_len).tolist()
        c_ab_w = prefix_cech_batch(u_ab, win_starts, w_len).tolist()
        c_g_w = prefix_cech_batch(u_g, win_starts, w_len).tolist()
        p_g_w = [
            float(np.mean([tort_pac_mi(phase_dt_r[p, ws : ws + w_len], amp_g_r[p, ws : ws + w_len]) for p in range(4)]))
            for ws in win_starts
        ]
        p_b_w = [
            float(np.mean([tort_pac_mi(phase_dt_r[p, ws : ws + w_len], amp_b_r[p, ws : ws + w_len]) for p in range(4)]))
            for ws in win_starts
        ]
        s_w = []
        d_w = []
        for ws in win_starts:
            gw = schur_and_dark_mode_window(tr["y_dt"][:, ws : ws + w_len], tr["x_gobs"][:, ws : ws + w_len])
            s_w.append(gw["schur_frac"])
            d_w.append(gw["dark_norm_rel"])

        if tt == 0:
            win_cech_dt_orig.extend(c_dt_w)
            win_cech_mast_orig.extend(c_m_w)
            win_cech_ab_orig.extend(c_ab_w)
            win_cech_g_orig.extend(c_g_w)
            win_pac_g_orig.extend(p_g_w)
            win_pac_b_orig.extend(p_b_w)
            win_schur_orig.extend(s_w)
            win_dark_orig.extend(d_w)
        else:
            win_cech_dt_chim.extend(c_dt_w)
            win_cech_mast_chim.extend(c_m_w)
            win_cech_ab_chim.extend(c_ab_w)
            win_cech_g_chim.extend(c_g_w)
            win_pac_g_chim.extend(p_g_w)
            win_pac_b_chim.extend(p_b_w)
            win_schur_chim.extend(s_w)
            win_dark_chim.extend(d_w)

        # (4) Precompute IAAFT surrogates (at 31.25 Hz -> 8x decimation for 1-8 Hz) & prefix sums
        y_dt_ds8 = tr["y_dt"][:, ::8]
        surr_dt_u = np.empty((4, N_PERM, y_dt_ds8.shape[1]), dtype=np.complex128)
        for p_i in range(4):
            zs = signal.hilbert(iaaft_surrogates_batch(y_dt_ds8[p_i], N_PERM, rng, n_iter=6), axis=1)
            surr_dt_u[p_i] = zs / (np.abs(zs) + 1e-12)

        cs_dt = np.zeros((6, t_len + 1), dtype=np.complex128)
        for e_i, (pa_i, pb_i) in enumerate(K4_EDGES):
            cs_dt[e_i, 1:] = np.cumsum(u_dt[pa_i] * np.conj(u_dt[pb_i]))

        on_arr = (tr["raw_reg"]["onset"] > 0.0).astype(np.float64)
        min_c = int(round(3.5 * FS_EEG))
        max_c = t_len - int(round(3.0 * FS_EEG))
        span_c = max(1, max_c - min_c)
        bounds_s = [b["time_s"] for b in tr["bounds"]]

        # (5) Boundary-locked strictly equal 2.0 s vs 2.0 s IDyOM Tension -> Resolution
        for b_idx, binfo in enumerate(tr["bounds"]):
            c_idx = int(round(binfo["sample"]))
            t0_i, t1_i = c_idx - w_len, c_idx
            r0_i, r1_i = c_idx, c_idx + w_len
            if t0_i < 0 or r1_i > t_len:
                continue

            # Arm 1: Cech 1-cocycle gluing collapse Δ⧇ = ⧇_res(2s) - ⧇_tens(2s)
            om_t, wt_t = window_cech_cocycle(u_dt, t0_i, t1_i)
            om_r, wt_r = window_cech_cocycle(u_dt, r0_i, r1_i)
            b_cech_dt[tt].append(cech_k4_fast(om_r, wt_r) - cech_k4_fast(om_t, wt_t))

            if b_idx == 0:
                exact_q = float(exact_cech_k4_acalc(om_r, wt_r))
                om_qf = np.array([float(q16(float(x))) for x in om_r])
                wt_qf = np.array([float(max(Fraction(1, 65536), q16(float(w)))) for w in wt_r])
                exact_cech_max_err = max(exact_cech_max_err, abs(exact_q - cech_k4_fast(om_qf, wt_qf)))

            om_tm, wt_tm = window_cech_cocycle(u_dt_m, t0_i, t1_i)
            om_rm, wt_rm = window_cech_cocycle(u_dt_m, r0_i, r1_i)
            b_cech_mast[tt].append(cech_k4_fast(om_rm, wt_rm) - cech_k4_fast(om_tm, wt_tm))

            om_tab, wt_tab = window_cech_cocycle(u_ab, t0_i, t1_i)
            om_rab, wt_rab = window_cech_cocycle(u_ab, r0_i, r1_i)
            b_cech_ab[tt].append(cech_k4_fast(om_rab, wt_rab) - cech_k4_fast(om_tab, wt_tab))

            om_tg, wt_tg = window_cech_cocycle(u_g, t0_i, t1_i)
            om_rg, wt_rg = window_cech_cocycle(u_g, r0_i, r1_i)
            b_cech_g[tt].append(cech_k4_fast(om_rg, wt_rg) - cech_k4_fast(om_tg, wt_tg))

            # IAAFT equal 2s/2s null
            t0_8, t1_8, r0_8, r1_8 = t0_i // 8, t1_i // 8, r0_i // 8, r1_i // 8
            csd_t_s = np.empty((N_PERM, 6), dtype=np.complex128)
            csd_r_s = np.empty((N_PERM, 6), dtype=np.complex128)
            for e_i, (pa_i, pb_i) in enumerate(K4_EDGES):
                csd_t_s[:, e_i] = np.mean(surr_dt_u[pa_i, :, t0_8:t1_8] * np.conj(surr_dt_u[pb_i, :, t0_8:t1_8]), axis=1)
                csd_r_s[:, e_i] = np.mean(surr_dt_u[pa_i, :, r0_8:r1_8] * np.conj(surr_dt_u[pb_i, :, r0_8:r1_8]), axis=1)
            b_cech_dt_iaaft[tt] += (
                cech_k4_batch(np.angle(csd_r_s) / math.pi, np.abs(csd_r_s))
                - cech_k4_batch(np.angle(csd_t_s) / math.pi, np.abs(csd_t_s))
            )

            # Circular time-jitter equal 2s/2s null (|shift| >= 4.0 s)
            jit_min = int(round(4.0 * FS_EEG))
            jit_off = rng.integers(jit_min, max(jit_min + 1, span_c - jit_min), size=N_PERM)
            jc = min_c + ((c_idx - min_c + jit_off) % span_c)
            jt0 = jc - w_len
            csd_jt = (cs_dt[:, jt0 + w_len] - cs_dt[:, jt0]).T / float(w_len)
            csd_jr = (cs_dt[:, jc + w_len] - cs_dt[:, jc]).T / float(w_len)
            b_cech_dt_jitter[tt] += (
                cech_k4_batch(np.angle(csd_jr) / math.pi, np.abs(csd_jr))
                - cech_k4_batch(np.angle(csd_jt) / math.pi, np.abs(csd_jt))
            )

            # Onset-density-matched non-boundary equal 2.0 s control window
            res_on = float(np.sum(on_arr[r0_i:r1_i]))
            cand_m = []
            for pos in range(min_c, max_c, int(round(1.0 * FS_EEG))):
                if all(abs(pos / FS_EEG - bs) >= 3.5 for bs in bounds_s):
                    cand_m.append((abs(float(np.sum(on_arr[pos : pos + w_len])) - res_on), pos))
            m_pos = min(cand_m, key=lambda z: z[0])[1] if cand_m else (min_c + ((c_idx - min_c + int(5 * FS_EEG)) % span_c))
            mr0, mr1 = m_pos, m_pos + w_len

            # Arm 2: Schur ⧄ & Dark-Mode ⧅ (strictly equal 2s / 2s!)
            g_tens = schur_and_dark_mode_window(tr["y_dt"][:, t0_i:t1_i], tr["x_gobs"][:, t0_i:t1_i])
            g_res = schur_and_dark_mode_window(tr["y_dt"][:, r0_i:r1_i], tr["x_gobs"][:, r0_i:r1_i])
            g_mat = schur_and_dark_mode_window(tr["y_dt"][:, mr0:mr1], tr["x_gobs"][:, mr0:mr1])
            b_schur_delta[tt].append(g_res["schur_frac"] - g_tens["schur_frac"])
            b_schur_match[tt].append(g_res["schur_frac"] - g_mat["schur_frac"])
            b_dark_delta[tt].append(g_res["dark_norm_rel"] - g_tens["dark_norm_rel"])
            b_dark_match[tt].append(g_res["dark_norm_rel"] - g_mat["dark_norm_rel"])

            if ti == 0 and b_idx == 0:
                exact_gobs_check = exact_gobs_acalc_check(tr["y_dt"][:, r0_i:r1_i], tr["x_gobs"][:, r0_i:r1_i])

            # Circular-shift Schur / Dark-Mode equal 2s/2s null
            sh_y = rng.integers(int(4 * FS_EEG), t_len - int(4 * FS_EEG), size=N_PERM)
            st_t = (t0_i + sh_y) % (t_len - w_len)
            st_r = (r0_i + sh_y) % (t_len - w_len)
            sf_t, dr_t = schur_dark_circ_batch(tr["y_dt"], tr["x_gobs"][:, t0_i:t1_i], st_t)
            sf_r, dr_r = schur_dark_circ_batch(tr["y_dt"], tr["x_gobs"][:, r0_i:r1_i], st_r)
            b_schur_circ[tt] += sf_r - sf_t
            b_dark_circ[tt] += dr_r - dr_t

            # Exact Krein inertia ⦺ & Gate-5 Sylvester non-congruence check
            d_shift = directed_lag_sym(y_resid_dt[:, r0_i:r1_i]) - directed_lag_sym(y_resid_dt[:, t0_i:t1_i])
            d_shift_q = tuple(tuple(q16(float(d_shift[a, b])) for b in range(4)) for a in range(4))
            krein_inertias[tt].append(acalc.op_krein_inertia(d_shift_q).as_tuple())
            if b_idx == 0:
                cov_r = np.cov(y_resid_dt[:, r0_i:r1_i])
                cov_r = 0.5 * (cov_r + cov_r.T) + 1e-3 * np.eye(4)
                cov_q = tuple(tuple(q16(float(cov_r[a, b])) for b in range(4)) for a in range(4))
                psd_coherence_inertias.append(acalc.op_krein_inertia(cov_q).as_tuple())

            # Clean-Gamma 1-8 Hz -> 30-70 Hz TRF-Residual PAC (equal 2s/2s!) + Low-Gamma & Beta
            b_pac_g_res[tt].append(float(np.mean([tort_pac_mi(phase_dt_r[p, r0_i:r1_i], amp_g_r[p, r0_i:r1_i]) for p in range(4)])))
            b_pac_g_tens[tt].append(float(np.mean([tort_pac_mi(phase_dt_r[p, t0_i:t1_i], amp_g_r[p, t0_i:t1_i]) for p in range(4)])))
            b_pac_g_match[tt].append(float(np.mean([tort_pac_mi(phase_dt_r[p, mr0:mr1], amp_g_r[p, mr0:mr1]) for p in range(4)])))

            b_pac_gl_res[tt].append(float(np.mean([tort_pac_mi(phase_dt_r[p, r0_i:r1_i], amp_gl_r[p, r0_i:r1_i]) for p in range(4)])))
            b_pac_gl_tens[tt].append(float(np.mean([tort_pac_mi(phase_dt_r[p, t0_i:t1_i], amp_gl_r[p, t0_i:t1_i]) for p in range(4)])))
            b_pac_gl_match[tt].append(float(np.mean([tort_pac_mi(phase_dt_r[p, mr0:mr1], amp_gl_r[p, mr0:mr1]) for p in range(4)])))

            b_pac_b_res[tt].append(float(np.mean([tort_pac_mi(phase_dt_r[p, r0_i:r1_i], amp_b_r[p, r0_i:r1_i]) for p in range(4)])))
            b_pac_b_tens[tt].append(float(np.mean([tort_pac_mi(phase_dt_r[p, t0_i:t1_i], amp_b_r[p, t0_i:t1_i]) for p in range(4)])))
            b_pac_b_match[tt].append(float(np.mean([tort_pac_mi(phase_dt_r[p, mr0:mr1], amp_b_r[p, mr0:mr1]) for p in range(4)])))

            sh_p = rng.integers(int(0.25 * w_len), int(0.75 * w_len), size=N_PERM)
            b_pac_g_circ[tt] += tort_pac_circ_batch(phase_dt_r[:, r0_i:r1_i], amp_g_r[:, r0_i:r1_i], sh_p)
            b_pac_gl_circ[tt] += tort_pac_circ_batch(phase_dt_r[:, r0_i:r1_i], amp_gl_r[:, r0_i:r1_i], sh_p)
            b_pac_b_circ[tt] += tort_pac_circ_batch(phase_dt_r[:, r0_i:r1_i], amp_b_r[:, r0_i:r1_i], sh_p)

    # Within-subject window-label permutation nulls for Original vs Chimeric (B=200)
    def label_perm_diff(a: list[float], b: list[float]) -> np.ndarray:
        arr = np.array(a + b, dtype=np.float64)
        na = len(a)
        diffs = np.empty(N_PERM, dtype=np.float64)
        for k in range(N_PERM):
            perm = rng.permutation(arr)
            diffs[k] = float(np.mean(perm[:na]) - np.mean(perm[na:]))
        return diffs

    perm_cech_oc = label_perm_diff(win_cech_dt_orig, win_cech_dt_chim)
    perm_pac_g_oc = label_perm_diff(win_pac_g_orig, win_pac_g_chim)
    perm_schur_oc = label_perm_diff(win_schur_orig, win_schur_chim)
    perm_dark_oc = label_perm_diff(win_dark_orig, win_dark_chim)

    rec = {
        "n_trials_orig": sum(1 for t in trials if t["type"] == 0),
        "n_trials_chim": sum(1 for t in trials if t["type"] == 1),
        "n_bounds_orig": len(b_cech_dt[0]),
        "n_bounds_chim": len(b_cech_dt[1]),
        "n_win2s_orig": len(win_cech_dt_orig),
        "n_win2s_chim": len(win_cech_dt_chim),
        "elapsed_sec": round(time.time() - t_sub, 2),
        "psd_diag": psd_diag,
        "trf_r_all": clean_float(float(np.mean(trf_r_all))),
        "trf_r_orig": clean_float(float(np.mean(trf_r_orig))),
        "trf_r_chim": clean_float(float(np.mean(trf_r_chim))),
        "cech_dt_win2s_orig": clean_float(float(np.mean(win_cech_dt_orig))),
        "cech_dt_win2s_chim": clean_float(float(np.mean(win_cech_dt_chim))),
        "cech_mast_win2s_orig": clean_float(float(np.mean(win_cech_mast_orig))),
        "cech_mast_win2s_chim": clean_float(float(np.mean(win_cech_mast_chim))),
        "delta_cech_dt_orig": clean_float(float(np.mean(b_cech_dt[0]))) if b_cech_dt[0] else 0.0,
        "delta_cech_dt_chim": clean_float(float(np.mean(b_cech_dt[1]))) if b_cech_dt[1] else 0.0,
        "delta_cech_mast_orig": clean_float(float(np.mean(b_cech_mast[0]))) if b_cech_mast[0] else 0.0,
        "pac_g_win2s_orig": clean_float(float(np.mean(win_pac_g_orig))),
        "pac_g_win2s_chim": clean_float(float(np.mean(win_pac_g_chim))),
        "pac_g_res_orig": clean_float(float(np.mean(b_pac_g_res[0]))) if b_pac_g_res[0] else 0.0,
        "pac_g_tens_orig": clean_float(float(np.mean(b_pac_g_tens[0]))) if b_pac_g_tens[0] else 0.0,
        "pac_g_match_orig": clean_float(float(np.mean(b_pac_g_match[0]))) if b_pac_g_match[0] else 0.0,
        "delta_schur_orig": clean_float(float(np.mean(b_schur_delta[0]))) if b_schur_delta[0] else 0.0,
        "delta_dark_orig": clean_float(float(np.mean(b_dark_delta[0]))) if b_dark_delta[0] else 0.0,
        "dark_win2s_orig": clean_float(float(np.mean(win_dark_orig))),
        "dark_win2s_chim": clean_float(float(np.mean(win_dark_chim))),
        "schur_win2s_orig": clean_float(float(np.mean(win_schur_orig))),
        "schur_win2s_chim": clean_float(float(np.mean(win_schur_chim))),
    }

    print(
        f"{sub} done in {rec['elapsed_sec']:.1f}s | g45/th={psd_diag['gamma45_to_theta_ratio']:.4f} "
        f"TRF_r={rec['trf_r_all']:+.4f} (orig={rec['trf_r_orig']:+.4f} chim={rec['trf_r_chim']:+.4f}) "
        f"Cech(o/c)={rec['cech_dt_win2s_orig']:.4f}/{rec['cech_dt_win2s_chim']:.4f} "
        f"dCech_o={rec['delta_cech_dt_orig']:+.4f} "
        f"PACg(res/tens/m)={rec['pac_g_res_orig']:.5f}/{rec['pac_g_tens_orig']:.5f}/{rec['pac_g_match_orig']:.5f}",
        flush=True,
    )

    return {
        "sub": sub,
        "rec": rec,
        "trf_r_all": trf_r_all,
        "trf_r_orig": trf_r_orig,
        "trf_r_chim": trf_r_chim,
        "trf_r_null": trf_r_null,
        "win_cech_dt_orig": win_cech_dt_orig,
        "win_cech_dt_chim": win_cech_dt_chim,
        "win_cech_mast_orig": win_cech_mast_orig,
        "win_cech_mast_chim": win_cech_mast_chim,
        "win_cech_ab_orig": win_cech_ab_orig,
        "win_cech_ab_chim": win_cech_ab_chim,
        "win_cech_g_orig": win_cech_g_orig,
        "win_cech_g_chim": win_cech_g_chim,
        "win_pac_g_orig": win_pac_g_orig,
        "win_pac_g_chim": win_pac_g_chim,
        "win_pac_b_orig": win_pac_b_orig,
        "win_pac_b_chim": win_pac_b_chim,
        "win_schur_orig": win_schur_orig,
        "win_schur_chim": win_schur_chim,
        "win_dark_orig": win_dark_orig,
        "win_dark_chim": win_dark_chim,
        "perm_cech_oc": perm_cech_oc,
        "perm_pac_g_oc": perm_pac_g_oc,
        "perm_schur_oc": perm_schur_oc,
        "perm_dark_oc": perm_dark_oc,
        "b_cech_dt": b_cech_dt,
        "b_cech_mast": b_cech_mast,
        "b_cech_ab": b_cech_ab,
        "b_cech_g": b_cech_g,
        "b_cech_dt_iaaft": b_cech_dt_iaaft,
        "b_cech_dt_jitter": b_cech_dt_jitter,
        "b_schur_delta": b_schur_delta,
        "b_schur_match": b_schur_match,
        "b_schur_circ": b_schur_circ,
        "b_dark_delta": b_dark_delta,
        "b_dark_match": b_dark_match,
        "b_dark_circ": b_dark_circ,
        "b_pac_g_res": b_pac_g_res,
        "b_pac_g_tens": b_pac_g_tens,
        "b_pac_g_match": b_pac_g_match,
        "b_pac_g_circ": b_pac_g_circ,
        "b_pac_gl_res": b_pac_gl_res,
        "b_pac_gl_tens": b_pac_gl_tens,
        "b_pac_gl_match": b_pac_gl_match,
        "b_pac_gl_circ": b_pac_gl_circ,
        "b_pac_b_res": b_pac_b_res,
        "b_pac_b_tens": b_pac_b_tens,
        "b_pac_b_match": b_pac_b_match,
        "b_pac_b_circ": b_pac_b_circ,
        "krein_inertias": krein_inertias,
        "psd_coherence_inertias": psd_coherence_inertias,
        "exact_cech_max_err": exact_cech_max_err,
        "exact_gobs_check": exact_gobs_check,
    }


def main() -> None:
    t_start = time.time()
    croot = cache_root()
    out_dir = Path(__file__).resolve().parent
    manifest_path = out_dir / "stage1b_data_manifest.json"
    require(manifest_path.is_file(), "stage1b_data_manifest.json missing")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    manifest_sha = hashlib.sha256(manifest_path.read_bytes()).hexdigest()

    by_sub: dict[str, list[dict[str, Any]]] = {s: [] for s in SUBJECTS}
    for sl in manifest["eeg_slices"]:
        if sl["sub"] in by_sub:
            by_sub[sl["sub"]].append(sl)
    for s in SUBJECTS:
        require(len(by_sub[s]) == 6, f"Expected 6 slices for {s}, found {len(by_sub[s])}")

    tasks = [(i, s, by_sub[s], str(croot)) for i, s in enumerate(SUBJECTS)]
    with ProcessPoolExecutor(max_workers=min(4, os.cpu_count() or 4)) as ex:
        results = list(ex.map(process_subject, tasks))

    subj_records = {r["sub"]: r["rec"] for r in results}

    # --- Clean Non-MRI Broadband & Gamma Spectrum Summary ---
    spec_keys = list(subj_records[SUBJECTS[0]]["psd_diag"].keys())
    clean_spectrum = {
        k: clean_float(float(np.mean([subj_records[s]["psd_diag"][k] for s in SUBJECTS])))
        for k in spec_keys
    }
    clean_spectrum["no_mri_18p5_37hz_lines_verified"] = bool(
        clean_spectrum["psd_18p5hz_peak_to_flank"] < 2.0 and clean_spectrum["psd_37p0hz_peak_to_flank"] < 2.0
    )
    clean_spectrum["intact_30_70hz_gamma_vs_ds002725_ratio_gain"] = clean_float(
        clean_spectrum["gamma45_to_theta_ratio"] / 1.01e-4
    )
    clean_spectrum["intact_gamma_verified"] = bool(clean_spectrum["gamma45_to_theta_ratio"] > 1e-3)

    # --- Positive Control: LOTO TRF ---
    trf_all = [x for r in results for x in r["trf_r_all"]]
    trf_o = [x for r in results for x in r["trf_r_orig"]]
    trf_c = [x for r in results for x in r["trf_r_chim"]]
    trf_null = sum((r["trf_r_null"] for r in results), np.zeros(N_PERM)) / max(1, len(trf_all))
    obs_trf = float(np.mean(trf_all))
    p_trf_pos = perm_p_greater(obs_trf, trf_null)
    trf_o_sub = np.array([subj_records[s]["trf_r_orig"] for s in SUBJECTS])
    trf_c_sub = np.array([subj_records[s]["trf_r_chim"] for s in SUBJECTS])
    _, p_trf_oc_2s = stats.ttest_rel(trf_o_sub, trf_c_sub)

    # =========================================================================
    # ARM 1 (EXP-Q58a-CLEAN): Continuum Cech 1-Cocycle Gluing ⧇ (Equal 2s/2s)
    # =========================================================================
    b_cech_o = [x for r in results for x in r["b_cech_dt"][0]]
    b_cech_c = [x for r in results for x in r["b_cech_dt"][1]]
    b_cech_all = b_cech_o + b_cech_c
    b_cech_mast_o = [x for r in results for x in r["b_cech_mast"][0]]
    b_cech_ab_o = [x for r in results for x in r["b_cech_ab"][0]]
    b_cech_g_o = [x for r in results for x in r["b_cech_g"][0]]

    null_cech_iaaft_o = sum((r["b_cech_dt_iaaft"][0] for r in results), np.zeros(N_PERM)) / max(1, len(b_cech_o))
    null_cech_jitter_o = sum((r["b_cech_dt_jitter"][0] for r in results), np.zeros(N_PERM)) / max(1, len(b_cech_o))
    null_cech_iaaft_all = (
        sum((r["b_cech_dt_iaaft"][0] + r["b_cech_dt_iaaft"][1] for r in results), np.zeros(N_PERM))
        / max(1, len(b_cech_all))
    )
    null_cech_jitter_all = (
        sum((r["b_cech_dt_jitter"][0] + r["b_cech_dt_jitter"][1] for r in results), np.zeros(N_PERM))
        / max(1, len(b_cech_all))
    )

    obs_dcech_o = float(np.mean(b_cech_o))
    obs_dcech_c = float(np.mean(b_cech_c))
    obs_dcech_all = float(np.mean(b_cech_all))
    p_dcech_iaaft_o = perm_p_less(obs_dcech_o, null_cech_iaaft_o)
    p_dcech_jitter_o = perm_p_less(obs_dcech_o, null_cech_jitter_o)
    p_dcech_iaaft_all = perm_p_less(obs_dcech_all, null_cech_iaaft_all)
    p_dcech_jitter_all = perm_p_less(obs_dcech_all, null_cech_jitter_all)
    _, p_dcech_o_lt_c = stats.ttest_ind(b_cech_o, b_cech_c, alternative="less")

    # Whole-trial matched 2s Original vs Chimeric Cech
    w_cech_o = np.array([x for r in results for x in r["win_cech_dt_orig"]])
    w_cech_c = np.array([x for r in results for x in r["win_cech_dt_chim"]])
    w_cech_mo = np.array([x for r in results for x in r["win_cech_mast_orig"]])
    w_cech_mc = np.array([x for r in results for x in r["win_cech_mast_chim"]])
    w_cech_abo = np.array([x for r in results for x in r["win_cech_ab_orig"]])
    w_cech_abc = np.array([x for r in results for x in r["win_cech_ab_chim"]])
    w_cech_go = np.array([x for r in results for x in r["win_cech_g_orig"]])
    w_cech_gc = np.array([x for r in results for x in r["win_cech_g_chim"]])

    obs_cech_oc_diff = float(np.mean(w_cech_o) - np.mean(w_cech_c))
    null_cech_oc = sum((r["perm_cech_oc"] for r in results), np.zeros(N_PERM)) / float(len(SUBJECTS))
    p_cech_oc_lt_perm = perm_p_less(obs_cech_oc_diff, null_cech_oc)

    sub_cech_o = np.array([subj_records[s]["cech_dt_win2s_orig"] for s in SUBJECTS])
    sub_cech_c = np.array([subj_records[s]["cech_dt_win2s_chim"] for s in SUBJECTS])
    _, p_cech_oc_sub_2s = stats.ttest_rel(sub_cech_o, sub_cech_c)
    sub_cech_o_lt_c = int(np.sum(sub_cech_o < sub_cech_c))
    sub_dcech_neg = int(sum(1 for s in SUBJECTS if subj_records[s]["delta_cech_dt_orig"] < 0.0))

    # Arm-1 Holm gate across the 3 preregistered tests:
    # [delta_orig vs IAAFT, delta_orig vs jitter, orig < chimeric 2s label perm]
    arm1_holm = holm_adjust([p_dcech_iaaft_o, p_dcech_jitter_o, p_cech_oc_lt_perm])
    arm1_res_pass = bool(obs_dcech_o < 0.0 and arm1_holm[0] < 0.05 and arm1_holm[1] < 0.05 and sub_dcech_neg >= 3)
    arm1_oc_pass = bool(obs_cech_oc_diff < 0.0 and arm1_holm[2] < 0.05 and sub_cech_o_lt_c >= 3)
    arm1_pass = bool(arm1_res_pass or arm1_oc_pass)

    arm1 = {
        "arm_id": "EXP-Q58a-CLEAN",
        "codename": "Continuum-CleanEEG-Cech-Gluing",
        "n_subjects": len(SUBJECTS),
        "n_boundaries_orig": len(b_cech_o),
        "n_boundaries_chim": len(b_cech_c),
        "n_win2s_orig": int(len(w_cech_o)),
        "n_win2s_chim": int(len(w_cech_c)),
        "window_policy": "STRICT_EQUAL_2S_VS_2S",
        "exact_q16_acalc_parity_max_err": clean_float(max(r["exact_cech_max_err"] for r in results)),
        "idyom_surprisal_resolution_delta_1_8hz": {
            "orig_delta_mean": clean_float(obs_dcech_o),
            "orig_cohens_d": cohens_d_1samp(np.array(b_cech_o)),
            "orig_null_iaaft_mean": clean_float(float(np.mean(null_cech_iaaft_o))),
            "orig_p_iaaft_lt": clean_float(p_dcech_iaaft_o),
            "orig_null_jitter_mean": clean_float(float(np.mean(null_cech_jitter_o))),
            "orig_p_jitter_lt": clean_float(p_dcech_jitter_o),
            "chim_delta_mean": clean_float(obs_dcech_c),
            "p_orig_lt_chim_delta": clean_float(float(p_dcech_o_lt_c)),
            "pooled_all_delta_mean": clean_float(obs_dcech_all),
            "pooled_p_iaaft_lt": clean_float(p_dcech_iaaft_all),
            "pooled_p_jitter_lt": clean_float(p_dcech_jitter_all),
            "subj_orig_neg": f"{sub_dcech_neg}/{len(SUBJECTS)}",
            "mastoid_ref_orig_delta_mean": clean_float(float(np.mean(b_cech_mast_o))),
            "alpha_beta_8_24hz_orig_delta_mean": clean_float(float(np.mean(b_cech_ab_o))),
            "clean_gamma_30_70hz_orig_delta_mean": clean_float(float(np.mean(b_cech_g_o))),
        },
        "original_vs_chimeric_2s_1_8hz": {
            "orig_mean": clean_float(float(np.mean(w_cech_o))),
            "chim_mean": clean_float(float(np.mean(w_cech_c))),
            "diff_orig_minus_chim": clean_float(obs_cech_oc_diff),
            "cohens_d_win": cohens_d_ind(w_cech_o, w_cech_c),
            "cohens_d_subj_paired": cohens_d_paired(sub_cech_o, sub_cech_c),
            "p_orig_lt_chim_perm": clean_float(p_cech_oc_lt_perm),
            "p_subj_paired_2sided": clean_float(float(p_cech_oc_sub_2s)),
            "subj_orig_lt_chim": f"{sub_cech_o_lt_c}/{len(SUBJECTS)}",
            "mastoid_ref_orig_mean": clean_float(float(np.mean(w_cech_mo))),
            "mastoid_ref_chim_mean": clean_float(float(np.mean(w_cech_mc))),
            "alpha_beta_orig_vs_chim": [clean_float(float(np.mean(w_cech_abo))), clean_float(float(np.mean(w_cech_abc)))],
            "clean_gamma_orig_vs_chim": [clean_float(float(np.mean(w_cech_go))), clean_float(float(np.mean(w_cech_gc)))],
        },
        "p_holm_primary_gate": {
            "labels": ["orig_res_vs_iaaft", "orig_res_vs_jitter", "orig_lt_chim_2s_perm"],
            "raw_p": [clean_float(p_dcech_iaaft_o), clean_float(p_dcech_jitter_o), clean_float(p_cech_oc_lt_perm)],
            "p_holm": [clean_float(x) for x in arm1_holm],
        },
        "verdict": "PROMOTE_TO_STAGE2" if arm1_pass else "KILL_FALSIFIED",
    }

    # =========================================================================
    # ARM 2 (EXP-Q58b-CLEAN): Cave-Expedition G_obs + Clean-Gamma 30-70 Hz PAC
    # =========================================================================
    # Clean-Gamma 1-8 -> 30-70 Hz PAC (strictly equal 2s/2s!)
    pg_res_o = np.array([x for r in results for x in r["b_pac_g_res"][0]])
    pg_tens_o = np.array([x for r in results for x in r["b_pac_g_tens"][0]])
    pg_mat_o = np.array([x for r in results for x in r["b_pac_g_match"][0]])
    pg_res_c = np.array([x for r in results for x in r["b_pac_g_res"][1]])
    pg_tens_c = np.array([x for r in results for x in r["b_pac_g_tens"][1]])
    pg_null_o = sum((r["b_pac_g_circ"][0] for r in results), np.zeros(N_PERM)) / max(1, len(pg_res_o))

    pg_res_all = np.concatenate([pg_res_o, pg_res_c])
    pg_tens_all = np.concatenate([pg_tens_o, pg_tens_c])
    pg_mat_all = np.concatenate([pg_mat_o, np.array([x for r in results for x in r["b_pac_g_match"][1]])])
    pg_null_all = sum((r["b_pac_g_circ"][0] + r["b_pac_g_circ"][1] for r in results), np.zeros(N_PERM)) / max(1, len(pg_res_all))

    p_pg_circ_o = perm_p_greater(float(np.mean(pg_res_o)), pg_null_o)
    _, p_pg_rt_2s = stats.ttest_rel(pg_res_o, pg_tens_o)
    p_pg_gt_tens_o = float(p_pg_rt_2s / 2.0) if np.mean(pg_res_o - pg_tens_o) > 0 else float(1.0 - p_pg_rt_2s / 2.0)
    _, p_pg_rm_2s = stats.ttest_rel(pg_res_o, pg_mat_o)
    p_pg_gt_mat_o = float(p_pg_rm_2s / 2.0) if np.mean(pg_res_o - pg_mat_o) > 0 else float(1.0 - p_pg_rm_2s / 2.0)

    w_pg_o = np.array([x for r in results for x in r["win_pac_g_orig"]])
    w_pg_c = np.array([x for r in results for x in r["win_pac_g_chim"]])
    obs_pg_oc_diff = float(np.mean(w_pg_o) - np.mean(w_pg_c))
    null_pg_oc = sum((r["perm_pac_g_oc"] for r in results), np.zeros(N_PERM)) / float(len(SUBJECTS))
    p_pg_oc_gt_perm = perm_p_greater(obs_pg_oc_diff, null_pg_oc)
    sub_pg_o = np.array([subj_records[s]["pac_g_win2s_orig"] for s in SUBJECTS])
    sub_pg_c = np.array([subj_records[s]["pac_g_win2s_chim"] for s in SUBJECTS])
    _, p_pg_oc_sub_2s = stats.ttest_rel(sub_pg_o, sub_pg_c)
    sub_pg_o_gt_c = int(np.sum(sub_pg_o > sub_pg_c))
    sub_pg_res_gt_tens = int(sum(1 for s in SUBJECTS if subj_records[s]["pac_g_res_orig"] > subj_records[s]["pac_g_tens_orig"]))

    # Diagnostic Low-Gamma (30-55 Hz) & Beta (12-30 Hz) PAC
    pgl_res_o = np.array([x for r in results for x in r["b_pac_gl_res"][0]])
    pgl_tens_o = np.array([x for r in results for x in r["b_pac_gl_tens"][0]])
    pgl_mat_o = np.array([x for r in results for x in r["b_pac_gl_match"][0]])
    pgl_null_o = sum((r["b_pac_gl_circ"][0] for r in results), np.zeros(N_PERM)) / max(1, len(pgl_res_o))
    pb_res_o = np.array([x for r in results for x in r["b_pac_b_res"][0]])
    pb_tens_o = np.array([x for r in results for x in r["b_pac_b_tens"][0]])
    pb_mat_o = np.array([x for r in results for x in r["b_pac_b_match"][0]])
    pb_null_o = sum((r["b_pac_b_circ"][0] for r in results), np.zeros(N_PERM)) / max(1, len(pb_res_o))

    # Schur ⧄ & Dark-Mode ⧅ (strictly equal 2s/2s!)
    sch_d_o = np.array([x for r in results for x in r["b_schur_delta"][0]])
    sch_m_o = np.array([x for r in results for x in r["b_schur_match"][0]])
    sch_null_o = sum((r["b_schur_circ"][0] for r in results), np.zeros(N_PERM)) / max(1, len(sch_d_o))
    p_sch_circ_o = perm_p_greater(float(np.mean(sch_d_o)), sch_null_o)
    _, p_sch_m_2s = stats.ttest_1samp(sch_m_o, 0.0)
    p_sch_mat_gt_o = float(p_sch_m_2s / 2.0) if np.mean(sch_m_o) > 0 else float(1.0 - p_sch_m_2s / 2.0)

    dk_d_o = np.array([x for r in results for x in r["b_dark_delta"][0]])
    dk_m_o = np.array([x for r in results for x in r["b_dark_match"][0]])
    dk_null_o = sum((r["b_dark_circ"][0] for r in results), np.zeros(N_PERM)) / max(1, len(dk_d_o))
    p_dk_circ_o = perm_p_greater(float(np.mean(dk_d_o)), dk_null_o)
    _, p_dk_m_2s = stats.ttest_1samp(dk_m_o, 0.0)
    p_dk_mat_gt_o = float(p_dk_m_2s / 2.0) if np.mean(dk_m_o) > 0 else float(1.0 - p_dk_m_2s / 2.0)

    w_sch_o = np.array([x for r in results for x in r["win_schur_orig"]])
    w_sch_c = np.array([x for r in results for x in r["win_schur_chim"]])
    obs_sch_oc = float(np.mean(w_sch_o) - np.mean(w_sch_c))
    null_sch_oc = sum((r["perm_schur_oc"] for r in results), np.zeros(N_PERM)) / float(len(SUBJECTS))
    p_sch_oc_gt = perm_p_greater(obs_sch_oc, null_sch_oc)

    w_dk_o = np.array([x for r in results for x in r["win_dark_orig"]])
    w_dk_c = np.array([x for r in results for x in r["win_dark_chim"]])
    obs_dk_oc = float(np.mean(w_dk_o) - np.mean(w_dk_c))
    null_dk_oc = sum((r["perm_dark_oc"] for r in results), np.zeros(N_PERM)) / float(len(SUBJECTS))
    p_dk_oc_gt = perm_p_greater(obs_dk_oc, null_dk_oc)

    # Krein inertia ⦺ & Gate-5 Sylvester Law-5 separation
    kr_o = [x for r in results for x in r["krein_inertias"][0]]
    kr_c = [x for r in results for x in r["krein_inertias"][1]]
    kr_all = kr_o + kr_c
    kr_indef_o = float(np.mean([1.0 if (k[0] > 0 and k[2] > 0) else 0.0 for k in kr_o]))
    kr_indef_c = float(np.mean([1.0 if (k[0] > 0 and k[2] > 0) else 0.0 for k in kr_c]))
    kr_indef_all = float(np.mean([1.0 if (k[0] > 0 and k[2] > 0) else 0.0 for k in kr_all]))
    psd_inerts = [x for r in results for x in r["psd_coherence_inertias"]]
    psd_neg_zero_all = all(k[2] == 0 for k in psd_inerts)

    # Arm-2 Holm gate across primary Clean-Gamma PAC + Dark-Mode/Schur tests
    arm2_raw_p = [p_pg_circ_o, p_pg_gt_mat_o, p_pg_oc_gt_perm, p_dk_circ_o, p_dk_mat_gt_o, p_dk_oc_gt]
    arm2_holm = holm_adjust(arm2_raw_p)
    pac_res_pass = bool(arm2_holm[0] < 0.05 and arm2_holm[1] < 0.05 and sub_pg_res_gt_tens >= 3)
    pac_oc_pass = bool(obs_pg_oc_diff > 0.0 and arm2_holm[2] < 0.05 and sub_pg_o_gt_c >= 3)
    dark_res_pass = bool(arm2_holm[3] < 0.05 and arm2_holm[4] < 0.05)
    dark_oc_pass = bool(obs_dk_oc > 0.0 and arm2_holm[5] < 0.05)
    arm2_pass = bool(pac_res_pass or pac_oc_pass or dark_res_pass or dark_oc_pass)

    arm2 = {
        "arm_id": "EXP-Q58b-CLEAN",
        "codename": "Cave-CleanEEG-Gobs-CleanGammaPAC",
        "n_subjects": len(SUBJECTS),
        "n_boundaries_orig": len(pg_res_o),
        "n_boundaries_chim": len(pg_res_c),
        "window_policy": "STRICT_EQUAL_2S_VS_2S",
        "positive_control_loto_trf_idyom": {
            "mean_r_all": clean_float(obs_trf),
            "mean_r_orig": clean_float(float(np.mean(trf_o))),
            "mean_r_chim": clean_float(float(np.mean(trf_c))),
            "null_circ_mean_r": clean_float(float(np.mean(trf_null))),
            "p_circ_gt": clean_float(p_trf_pos),
            "p_orig_vs_chim_subj_2sided": clean_float(float(p_trf_oc_2s)),
            "subj_pos_r": f"{int(sum(1 for s in SUBJECTS if subj_records[s]['trf_r_all'] > 0))}/{len(SUBJECTS)}",
            "subj_orig_gt_chim": f"{int(np.sum(trf_o_sub > trf_c_sub))}/{len(SUBJECTS)}",
        },
        "clean_gamma_pac_1_8_to_30_70hz_resid": {
            "orig_mi_res_2s": clean_float(float(np.mean(pg_res_o))),
            "orig_mi_tens_2s": clean_float(float(np.mean(pg_tens_o))),
            "orig_mi_onset_matched_2s": clean_float(float(np.mean(pg_mat_o))),
            "orig_null_circ_mean": clean_float(float(np.mean(pg_null_o))),
            "orig_d_res_minus_tens": cohens_d_paired(pg_res_o, pg_tens_o),
            "orig_d_res_minus_matched": cohens_d_paired(pg_res_o, pg_mat_o),
            "orig_p_circ_gt": clean_float(p_pg_circ_o),
            "orig_p_gt_tens": clean_float(p_pg_gt_tens_o),
            "orig_p_gt_matched": clean_float(p_pg_gt_mat_o),
            "subj_orig_res_gt_tens": f"{sub_pg_res_gt_tens}/{len(SUBJECTS)}",
            "pooled_all_mi_res_tens_match": [
                clean_float(float(np.mean(pg_res_all))),
                clean_float(float(np.mean(pg_tens_all))),
                clean_float(float(np.mean(pg_mat_all))),
            ],
            "pooled_all_p_circ_gt": clean_float(perm_p_greater(float(np.mean(pg_res_all)), pg_null_all)),
            "win2s_orig_mean": clean_float(float(np.mean(w_pg_o))),
            "win2s_chim_mean": clean_float(float(np.mean(w_pg_c))),
            "win2s_diff_orig_minus_chim": clean_float(obs_pg_oc_diff),
            "win2s_cohens_d_ind": cohens_d_ind(w_pg_o, w_pg_c),
            "win2s_p_orig_gt_chim_perm": clean_float(p_pg_oc_gt_perm),
            "win2s_p_subj_2sided": clean_float(float(p_pg_oc_sub_2s)),
            "subj_orig_gt_chim": f"{sub_pg_o_gt_c}/{len(SUBJECTS)}",
        },
        "diagnostic_pac_low_gamma_30_55hz": {
            "orig_mi_res_tens_match": [
                clean_float(float(np.mean(pgl_res_o))),
                clean_float(float(np.mean(pgl_tens_o))),
                clean_float(float(np.mean(pgl_mat_o))),
            ],
            "orig_p_circ_gt": clean_float(perm_p_greater(float(np.mean(pgl_res_o)), pgl_null_o)),
        },
        "diagnostic_pac_beta_12_30hz": {
            "orig_mi_res_tens_match": [
                clean_float(float(np.mean(pb_res_o))),
                clean_float(float(np.mean(pb_tens_o))),
                clean_float(float(np.mean(pb_mat_o))),
            ],
            "orig_p_circ_gt": clean_float(perm_p_greater(float(np.mean(pb_res_o)), pb_null_o)),
        },
        "schur_pushforward_op01": {
            "orig_delta_res_minus_tens_2s": clean_float(float(np.mean(sch_d_o))),
            "orig_cohens_d": cohens_d_1samp(sch_d_o),
            "orig_p_circ_gt": clean_float(p_sch_circ_o),
            "orig_res_minus_matched_2s": clean_float(float(np.mean(sch_m_o))),
            "orig_p_matched_gt": clean_float(p_sch_mat_gt_o),
            "win2s_orig_mean": clean_float(float(np.mean(w_sch_o))),
            "win2s_chim_mean": clean_float(float(np.mean(w_sch_c))),
            "win2s_p_orig_gt_chim_perm": clean_float(p_sch_oc_gt),
        },
        "dark_mode_shadow_op02": {
            "orig_delta_res_minus_tens_2s": clean_float(float(np.mean(dk_d_o))),
            "orig_cohens_d": cohens_d_1samp(dk_d_o),
            "orig_p_circ_gt": clean_float(p_dk_circ_o),
            "orig_res_minus_matched_2s": clean_float(float(np.mean(dk_m_o))),
            "orig_p_matched_gt": clean_float(p_dk_mat_gt_o),
            "win2s_orig_mean": clean_float(float(np.mean(w_dk_o))),
            "win2s_chim_mean": clean_float(float(np.mean(w_dk_c))),
            "win2s_p_orig_gt_chim_perm": clean_float(p_dk_oc_gt),
            "exact_acalc_checks": [r["exact_gobs_check"] for r in results if r["exact_gobs_check"]],
        },
        "krein_inertia_op06_and_gate5": {
            "n_shifts_orig": len(kr_o),
            "n_shifts_chim": len(kr_c),
            "indefinite_frac_orig": clean_float(kr_indef_o),
            "indefinite_frac_chim": clean_float(kr_indef_c),
            "indefinite_frac_all": clean_float(kr_indef_all),
            "sample_inertias_orig_first5": [list(k) for k in kr_o[:5]],
            "psd_coherence_all_n_neg_eq_0": psd_neg_zero_all,
            "gate5_sylvester_non_congruent_verified": bool(psd_neg_zero_all and kr_indef_all > 0.9),
        },
        "p_holm_primary_gate": {
            "labels": [
                "pac_g_orig_vs_circ",
                "pac_g_orig_vs_matched",
                "pac_g_orig_gt_chim_perm",
                "dark_orig_vs_circ",
                "dark_orig_vs_matched",
                "dark_orig_gt_chim_perm",
            ],
            "raw_p": [clean_float(x) for x in arm2_raw_p],
            "p_holm": [clean_float(x) for x in arm2_holm],
        },
        "verdict": "PROMOTE_TO_STAGE2" if arm2_pass else "KILL_FALSIFIED",
    }

    elapsed = time.time() - t_start
    verdict_obj = {
        "schema": "aletheia.stage1b_clean_eeg_verdict.v1",
        "track_id": "TRACK-S169B",
        "experiment_id": "EXP-Q58-CLEAN",
        "steelman_of": "TRACK-S169 (ds002725 3T-MRI 18.5/37Hz & ~40Hz low-pass hardware confound)",
        "dataset_id": "OpenNeuro:ds006735",
        "dataset_version": "2.0.0",
        "dataset_doi": "10.18112/openneuro.ds006735.v2.0.0",
        "manifest_file": "stage1b_data_manifest.json",
        "manifest_sha256": manifest_sha,
        "manifest_total_mb": manifest["total_mb"],
        "seed": SEED,
        "n_permutations": N_PERM,
        "fs_raw_hz": FS_RAW,
        "fs_analysis_hz": FS_EEG,
        "window_sec": WIN_SEC,
        "cpu_only": True,
        "wall_clock_sec": round(elapsed, 2),
        "clean_eeg_spectrum_audit": clean_spectrum,
        "arms": {
            "EXP-Q58a-CLEAN": arm1,
            "EXP-Q58b-CLEAN": arm2,
        },
        "overall_stage1b_summary": {
            "EXP-Q58a-CLEAN": arm1["verdict"],
            "EXP-Q58b-CLEAN": arm2["verdict"],
        },
        "per_subject": subj_records,
    }

    verdict_path = out_dir / "STAGE1B_VERDICT.json"
    verdict_path.write_text(json.dumps(verdict_obj, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(f"\nSTAGE-1B COMPLETE in {elapsed:.1f}s -> {verdict_path.name}", flush=True)
    print("SPECTRUM:", json.dumps(clean_spectrum), flush=True)
    print("VERDICTS:", json.dumps(verdict_obj["overall_stage1b_summary"]), flush=True)


if __name__ == "__main__":
    main()
