#!/usr/bin/env python3
"""
Track S169 Stage-1 Rapid Kill-Gate Probe (EXP-Q58a / EXP-Q58b / EXP-Q58c).

Executes PREREG-W22-MOZART-NEURO-DERIVATIVE on real public human EEG+ECG+FEELTRACE
recordings from OpenNeuro ds002725 (v1.0.0, CC0, Daly et al. 2019/2020) paired with
the embedded classical piano stimuli (p1..p7.mp3).

CPU-only, deterministic (seed=20261126), zero synthetic proxies, zero bare asserts,
zero unseeded RNG, zero personal path literals.
"""
from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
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
FS_EEG = 125.0
FS_AUDIO = 22050
SUBJECTS = ["sub-01", "sub-02", "sub-03", "sub-04", "sub-05"]

PATCH_CHANNELS: dict[str, tuple[str, ...]] = {
    "Aud": ("t7", "t8", "tp9", "tp10", "cp5", "cp6"),
    "PF": ("fp1", "fp2", "f3", "f4", "f7", "f8", "fz"),
    "Mot": ("fc1", "fc2", "fc5", "fc6", "c3", "c4", "cz"),
    "Par": ("cp1", "cp2", "p3", "p4", "p7", "p8", "pz", "poz", "o1", "o2"),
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

CLASSICAL_FILES: dict[int, str] = {
    1: "p1_chopin-n10-op12-bertoglio.mp3",
    2: "p2_rachmaninoff-n5-op32-prelude-in-g-major.mp3",
    3: "p3_chopin-n3-op10-bertoglio.mp3",
    4: "p4_chopin-n4-op28-Konczal.mp3",
    5: "p5_mendelssohn-variations-serieuses-op54-larrard.mp3",
    6: "p6_beethoven-n4-allegro-molte-e-con-brio-sinadinovic.mp3",
    7: "p7_beethoven-n3-adagio-con-expression-bertoli.mp3",
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"S169_STAGE1_ERROR: {msg}")


def cache_root() -> Path:
    xdg = os.environ.get("XDG_CACHE_HOME")
    base = Path(xdg) if xdg else (Path.home() / ".cache")
    return base / "aletheia-data" / "ds002725"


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


def read_edf(path: Path) -> tuple[list[str], np.ndarray, float]:
    require(path.is_file(), f"Missing EDF: {path.name}")
    with path.open("rb") as f:
        hdr = f.read(256)
        n_rec = int(hdr[236:244].decode("ascii").strip())
        rec_dur = float(hdr[244:252].decode("ascii").strip())
        n_sig = int(hdr[252:256].decode("ascii").strip())
        labels = [f.read(16).decode("ascii").strip() for _ in range(n_sig)]
        f.seek(80 * n_sig, 1)
        f.seek(8 * n_sig, 1)
        pmin = np.array([float(f.read(8).decode("ascii").strip()) for _ in range(n_sig)], dtype=np.float64)
        pmax = np.array([float(f.read(8).decode("ascii").strip()) for _ in range(n_sig)], dtype=np.float64)
        dmin = np.array([int(f.read(8).decode("ascii").strip()) for _ in range(n_sig)], dtype=np.float64)
        dmax = np.array([int(f.read(8).decode("ascii").strip()) for _ in range(n_sig)], dtype=np.float64)
        f.seek(80 * n_sig, 1)
        ns = [int(f.read(8).decode("ascii").strip()) for _ in range(n_sig)]
        f.seek(32 * n_sig, 1)
        raw = np.fromfile(f, dtype="<i2")
    s0 = ns[0]
    require(all(x == s0 for x in ns), f"Non-uniform sampling in {path.name}")
    require(raw.size == n_rec * n_sig * s0, f"Truncated EDF data in {path.name}")
    arr = raw.reshape(n_rec, n_sig, s0).transpose(1, 0, 2).reshape(n_sig, n_rec * s0).astype(np.float64)
    scale = (pmax - pmin) / (dmax - dmin)
    offset = pmin - scale * dmin
    return labels, arr * scale[:, None] + offset[:, None], s0 / rec_dur


def load_events_768(tsv_path: Path, dedup_sec: float = 2.0) -> list[float]:
    lines = tsv_path.read_text(encoding="utf-8").splitlines()
    raw_t: list[float] = []
    for line in lines[1:]:
        parts = line.split("\t")
        if len(parts) >= 3 and parts[2].strip() == "768":
            raw_t.append(float(parts[0]))
    out: list[float] = []
    for t in sorted(raw_t):
        if not out or (t - out[-1]) >= dedup_sec:
            out.append(t)
    return out


# =============================================================================
# Audio Feature Extraction & Structural Phrase Boundary Detection (p1..p7)
# =============================================================================

def decode_mp3(path: Path) -> np.ndarray:
    cmd = [
        "ffmpeg", "-v", "error", "-i", str(path),
        "-ac", "1", "-ar", str(FS_AUDIO), "-f", "f32le", "-",
    ]
    proc = subprocess.run(cmd, capture_output=True, check=True)
    return np.frombuffer(proc.stdout, dtype=np.float32).astype(np.float64)


def extract_audio_features_and_boundaries(mp3_path: Path) -> dict[str, Any]:
    wav = decode_mp3(mp3_path)
    dur_s = len(wav) / float(FS_AUDIO)
    n_fft = 1024
    hop = 220
    freqs, times, zxx = signal.stft(wav, fs=FS_AUDIO, nperseg=n_fft, noverlap=n_fft - hop)
    mag = np.abs(zxx)

    rms = np.sqrt(np.mean(mag * mag, axis=0) + 1e-12)
    log_env = np.log(rms + 1e-6)
    d_env = np.maximum(0.0, np.diff(log_env, prepend=log_env[0]))
    spec_flux = np.sqrt(np.sum(np.maximum(0.0, np.diff(mag, axis=1, prepend=mag[:, :1])) ** 2, axis=0))

    valid = (freqs >= 65.4) & (freqs <= 4186.0)
    f_val = freqs[valid]
    midi = 69.0 + 12.0 * np.log2(f_val / 440.0)
    pc = np.mod(np.round(midi).astype(int), 12)
    chroma = np.zeros((12, mag.shape[1]), dtype=np.float64)
    mag_val = mag[valid]
    for c in range(12):
        mask = pc == c
        if np.any(mask):
            chroma[c] = np.sum(mag_val[mask] ** 2, axis=0)
    chroma = chroma / (np.linalg.norm(chroma, axis=0, keepdims=True) + 1e-9)

    half_fr = max(1, int(round(0.5 / (times[1] - times[0]))))
    chroma_nov = np.zeros(mag.shape[1], dtype=np.float64)
    if mag.shape[1] > 2 * half_fr:
        c_prev = np.roll(chroma, half_fr, axis=1)
        c_next = np.roll(chroma, -half_fr, axis=1)
        chroma_nov = np.linalg.norm(c_next - c_prev, axis=0)
        chroma_nov[:half_fr] = 0.0
        chroma_nov[-half_fr:] = 0.0

    n_125 = int(round(dur_s * FS_EEG))
    t_125 = np.arange(n_125, dtype=np.float64) / FS_EEG
    feats_125 = np.vstack([
        np.interp(t_125, times, log_env),
        np.interp(t_125, times, d_env),
        np.interp(t_125, times, spec_flux),
        np.interp(t_125, times, chroma_nov),
    ])
    feats_125 = (feats_125 - feats_125.mean(axis=1, keepdims=True)) / (feats_125.std(axis=1, keepdims=True) + 1e-9)

    # McFee & Ellis (2014) normalized graph-Laplacian structural segmentation at 2 Hz
    t_2hz = np.arange(0.25, dur_s - 0.25, 0.5)
    n2 = len(t_2hz)
    feat_2hz = np.zeros((15, n2), dtype=np.float64)
    for c in range(12):
        feat_2hz[c] = np.interp(t_2hz, times, chroma[c])
    feat_2hz[12] = np.interp(t_2hz, times, log_env)
    feat_2hz[13] = np.interp(t_2hz, times, spec_flux)
    feat_2hz[14] = np.interp(t_2hz, times, chroma_nov)
    feat_2hz = (feat_2hz - feat_2hz.mean(axis=1, keepdims=True)) / (feat_2hz.std(axis=1, keepdims=True) + 1e-9)

    diff_sq = np.sum((feat_2hz[:, :, None] - feat_2hz[:, None, :]) ** 2, axis=0)
    sigma2 = float(np.median(diff_sq[diff_sq > 0])) + 1e-9
    aff = np.exp(-diff_sq / sigma2)
    np.fill_diagonal(aff, 0.0)
    k_nn = min(12, max(3, n2 // 15))
    knn_mask = np.zeros_like(aff, dtype=bool)
    top_idx = np.argsort(aff, axis=1)[:, -k_nn:]
    knn_mask[np.arange(n2)[:, None], top_idx] = True
    knn_mask = knn_mask | knn_mask.T
    aff_s = aff * knn_mask
    for i in range(n2 - 1):
        aff_s[i, i + 1] = max(aff_s[i, i + 1], 0.5)
        aff_s[i + 1, i] = aff_s[i, i + 1]
    deg = np.sum(aff_s, axis=1) + 1e-12
    inv_sqrt_d = 1.0 / np.sqrt(deg)
    l_sym = np.eye(n2) - (inv_sqrt_d[:, None] * aff_s * inv_sqrt_d[None, :])
    l_sym = 0.5 * (l_sym + l_sym.T)
    _eigvals, eigvecs = np.linalg.eigh(l_sym)
    k_emb = min(6, n2 - 1)
    emb = eigvecs[:, 1 : 1 + k_emb]
    emb = emb / (np.linalg.norm(emb, axis=1, keepdims=True) + 1e-9)

    lap_nov = np.zeros(n2, dtype=np.float64)
    lap_nov[1:-1] = np.linalg.norm(emb[2:] - emb[:-2], axis=1)
    ssm = aff / (np.max(aff) + 1e-12)
    hw = 8
    kern = np.ones((2 * hw, 2 * hw), dtype=np.float64)
    kern[:hw, hw:] = -1.0
    kern[hw:, :hw] = -1.0
    g1d = np.exp(-0.5 * ((np.arange(2 * hw) - (hw - 0.5)) / (hw / 2.0)) ** 2)
    kern *= np.outer(g1d, g1d)
    foote = np.zeros(n2, dtype=np.float64)
    for i in range(hw, n2 - hw):
        foote[i] = float(np.sum(ssm[i - hw : i + hw, i - hw : i + hw] * kern))
    foote = np.maximum(0.0, foote)
    lap_z = (lap_nov - lap_nov.mean()) / (lap_nov.std() + 1e-9)
    foote_z = (foote - foote.mean()) / (foote.std() + 1e-9)
    comb_nov = 0.5 * lap_z + 0.5 * foote_z

    peaks, _ = signal.find_peaks(comb_nov, distance=20, prominence=0.25)
    valid_pks = [int(p) for p in peaks if 6.0 <= t_2hz[p] <= (dur_s - 4.0)]
    valid_pks.sort(key=lambda p: float(comb_nov[p]), reverse=True)
    chosen = sorted(valid_pks[:10])
    boundaries_s = [float(t_2hz[p]) for p in chosen]

    return {
        "dur_s": dur_s,
        "feats_125": feats_125,
        "boundaries_s": boundaries_s,
        "n_boundaries": len(boundaries_s),
    }


# =============================================================================
# Artifact-Hardened EEG Preprocessing (1000 Hz -> 125 Hz)
# =============================================================================

def preprocess_eeg_1000_to_125(
    labels: list[str],
    data: np.ndarray,
    fs: float,
    use_car: bool = True,
) -> tuple[np.ndarray, dict[str, Any]]:
    idx_map = {lab.lower(): i for i, lab in enumerate(labels)}
    ch_names_30 = [c for p in PATCH_NAMES for c in PATCH_CHANNELS[p]]
    ch_idx = [idx_map[c] for c in ch_names_30]
    eeg = data[ch_idx].copy()
    ecg = data[idx_map["ecg"]].copy()

    f_psd, pxx_raw = signal.welch(eeg, fs=fs, nperseg=4096, axis=1)
    pxx_mean = pxx_raw.mean(axis=0)

    def band_mean(lo: float, hi: float) -> float:
        m = (f_psd >= lo) & (f_psd <= hi)
        return float(pxx_mean[m].mean()) if np.any(m) else 0.0

    psd_diag = {
        "psd_1_8hz_uV2_Hz": clean_float(band_mean(1.0, 8.0)),
        "psd_8_24hz_uV2_Hz": clean_float(band_mean(8.0, 24.0)),
        "psd_18p5hz_slice_peak_uV2_Hz": clean_float(float(pxx_mean[np.argmin(np.abs(f_psd - 18.5))])),
        "psd_37p0hz_slice_peak_uV2_Hz": clean_float(float(pxx_mean[np.argmin(np.abs(f_psd - 37.0))])),
        "psd_30_35p5hz_excl37_uV2_Hz": clean_float(band_mean(30.0, 35.5)),
        "psd_45_70hz_floor_uV2_Hz": clean_float(band_mean(45.0, 70.0)),
        "gamma45_to_theta_ratio": clean_float(band_mean(45.0, 70.0) / (band_mean(1.0, 8.0) + 1e-12)),
    }

    if use_car:
        eeg = eeg - eeg.mean(axis=0, keepdims=True)

    sos_hp = signal.butter(3, 0.5, btype="highpass", fs=fs, output="sos")
    eeg = signal.sosfiltfilt(sos_hp, eeg, axis=1)

    for f0, q_val in [(50.0, 25.0), (18.5, 12.0), (37.0, 12.0), (55.5, 15.0)]:
        b_n, a_n = signal.iirnotch(f0, q_val, fs=fs)
        eeg = signal.filtfilt(b_n, a_n, eeg, axis=1)

    eeg_125 = signal.resample_poly(eeg, 1, 8, axis=1)
    ecg_125 = signal.resample_poly(ecg, 1, 8)

    sos_ecg = signal.butter(3, [0.5, 35.0], btype="bandpass", fs=FS_EEG, output="sos")
    ecg_f = signal.sosfiltfilt(sos_ecg, ecg_125)
    ecg_z = (ecg_f - ecg_f.mean()) / (ecg_f.std() + 1e-9)
    ecg_hilb = np.imag(signal.hilbert(ecg_z))
    lags = list(range(-25, 51, 3))
    n_t = eeg_125.shape[1]
    basis = np.zeros((n_t, 2 * len(lags)), dtype=np.float64)
    for k, lag in enumerate(lags):
        basis[:, 2 * k] = np.roll(ecg_z, lag)
        basis[:, 2 * k + 1] = np.roll(ecg_hilb, lag)
    gram = basis.T @ basis + 1e-2 * n_t * np.eye(basis.shape[1])
    w_bcg = np.linalg.solve(gram, basis.T @ eeg_125.T)
    bcg_pred = (basis @ w_bcg).T
    var_before = float(np.mean(np.var(eeg_125, axis=1)))
    eeg_clean = eeg_125 - bcg_pred
    var_after = float(np.mean(np.var(eeg_clean, axis=1)))
    psd_diag["bcg_var_removed_frac"] = clean_float(1.0 - var_after / (var_before + 1e-12))

    patches = np.zeros((4, n_t), dtype=np.float64)
    off = 0
    for p_i, p_name in enumerate(PATCH_NAMES):
        cnt = len(PATCH_CHANNELS[p_name])
        patches[p_i] = eeg_clean[off : off + cnt].mean(axis=0)
        off += cnt
    return patches, psd_diag


# =============================================================================
# EXP-Q58a: Exact Q16.16 & Batch-Vectorized Cech 1-Cocycle Obstruction ⧇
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
    """Vectorized Hodge-1 harmonic obstruction for batch (B, 6) -> (B,)."""
    w = np.maximum(1.0 / 65536.0, weights_b)
    norm_sq = np.sum(w * omega_b * omega_b, axis=1)
    # l_red[b] = K4_B_RED.T @ diag(w[b]) @ K4_B_RED -> (B, 3, 3)
    wb = w[:, :, None] * K4_B_RED[None, :, :]  # (B, 6, 3)
    l_red = np.einsum("ei,bej->bij", K4_B_RED, wb) + 1e-12 * K4_EYE3[None, :, :]
    rhs = np.einsum("bei,be->bi", wb, omega_b)  # (B, 3)
    phi_red = np.linalg.solve(l_red, rhs[:, :, None])[:, :, 0]  # (B, 3)
    grad = np.einsum("ei,bi->be", K4_B_RED, phi_red)
    harm = omega_b - grad
    harm_sq = np.sum(w * harm * harm, axis=1)
    return np.where(norm_sq > 1e-15, harm_sq / np.maximum(norm_sq, 1e-15), 0.0)


def window_cech_cocycle(u_patches: np.ndarray, i0: int, i1: int) -> tuple[np.ndarray, np.ndarray]:
    """From unit-normalized complex analytic patch signals (4, T), return (omega_6, plv_6)."""
    seg = u_patches[:, i0:i1]
    omega = np.empty(6, dtype=np.float64)
    weights = np.empty(6, dtype=np.float64)
    for e_i, (a, b) in enumerate(K4_EDGES):
        csd = np.mean(seg[a] * np.conj(seg[b]))
        omega[e_i] = float(np.angle(csd) / math.pi)
        weights[e_i] = float(np.abs(csd))
    return omega, weights


def prefix_cech_batch(u_patches: np.ndarray, starts: np.ndarray, w_len: int) -> np.ndarray:
    """O(1)-per-window exact batch Cech ⧇ via cumulative pairwise CSD sums!"""
    t_len = u_patches.shape[1]
    cs = np.zeros((6, t_len + 1), dtype=np.complex128)
    for e_i, (a, b) in enumerate(K4_EDGES):
        cs[e_i, 1:] = np.cumsum(u_patches[a] * np.conj(u_patches[b]))
    csd_b = (cs[:, starts + w_len] - cs[:, starts]).T / float(w_len)  # (B, 6)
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
# EXP-Q58b: TRF, Schur Pushforward ⧄, Dark-Mode Shadow ⧅, Krein ⦺, Residual PAC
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
    """Fast vectorized circular-shift PAC over 4 patches and B shifts -> (B,)."""
    w_len = phase_4.shape[1]
    b_cnt = len(shifts)
    idx_base = np.arange(w_len)[None, :]
    rolled_idx = (idx_base - shifts[:, None]) % w_len  # (B, W)
    out = np.zeros(b_cnt, dtype=np.float64)
    log_nb = math.log(n_bins)
    for p_i in range(4):
        b_idx = np.clip(np.floor(((phase_4[p_i] + math.pi) / (2.0 * math.pi)) * n_bins).astype(np.int64), 0, n_bins - 1)
        # One-hot bin indicator M (n_bins, W)
        cnts = np.bincount(b_idx, minlength=n_bins).astype(np.float64)
        inv_cnts = np.where(cnts > 0, 1.0 / np.maximum(cnts, 1.0), 0.0)
        one_hot = np.zeros((n_bins, w_len), dtype=np.float64)
        one_hot[b_idx, np.arange(w_len)] = inv_cnts[b_idx]
        amps_b = amp_4[p_i][rolled_idx]  # (B, W)
        means = amps_b @ one_hot.T  # (B, n_bins)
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
    m_xx = (xc @ xc.T) / n
    m_xx_sym = 0.5 * (m_xx + m_xx.T)
    evals, evecs = np.linalg.eigh(m_xx_sym)
    tot_x = float(np.sum(np.maximum(evals, 0.0))) + 1e-12
    dark_mask = (evals / tot_x) < 0.10
    if not np.any(dark_mask):
        dark_mask[0] = True
    act_mask = ~dark_mask
    if np.any(act_mask):
        v_act = evecs[:, act_mask]
        m_xx_pinv = (v_act * (1.0 / np.maximum(evals[act_mask], 1e-9))[None, :]) @ v_act.T
    else:
        m_xx_pinv = np.zeros_like(m_xx_sym)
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
    """Vectorized Schur fraction & relative dark-mode norm for B shifted Y windows against fixed x_win."""
    w_len = x_win.shape[1]
    n = max(1, w_len - 1)
    xc = x_win - x_win.mean(axis=1, keepdims=True)
    m_xx = 0.5 * ((xc @ xc.T) / n + ((xc @ xc.T) / n).T)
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
    v_dark = evecs[:, dark_mask]  # (4, d_dark)

    idx = starts[:, None] + np.arange(w_len)[None, :]  # (B, W)
    y_b = y_full[:, idx].transpose(1, 0, 2)  # (B, 4, W)
    yc = y_b - y_b.mean(axis=2, keepdims=True)
    tr_yy = np.sum(yc * yc, axis=(1, 2)) / n  # (B,)
    m_yx = np.einsum("biw,jw->bij", yc, xc) / n  # (B, 4, 4)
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
    m_xx = 0.5 * ((xc @ xc.T) / n + ((xc @ xc.T) / n).T)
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


def directed_lag_sym(y_win: np.ndarray, lag: int = 6) -> np.ndarray:
    yc = y_win - y_win.mean(axis=1, keepdims=True)
    y0 = yc[:, :-lag]
    y1 = yc[:, lag:]
    c_lag = (y0 @ y1.T) / max(1, y0.shape[1] - 1)
    return 0.5 * (c_lag + c_lag.T)


# =============================================================================
# EXP-Q58c: Adaptive Pan-Tompkins ECG R-peaks + Track S20c Exact OP2 Phi_asym
# =============================================================================

def detect_rpeaks_adaptive(ecg_1000: np.ndarray, fs: float = 1000.0) -> np.ndarray:
    sos = signal.butter(3, [8.0, 22.0], btype="bandpass", fs=fs, output="sos")
    xf = signal.sosfiltfilt(sos, ecg_1000)
    d = np.diff(xf, prepend=xf[0])
    sq = d * d
    win = max(1, int(0.12 * fs))
    mwa = np.convolve(sq, np.ones(win) / win, mode="same")
    blk = int(10.0 * fs)
    n = len(mwa)
    n_blk = max(1, (n + blk - 1) // blk)
    centers = []
    scales = []
    for b in range(n_blk):
        lo = b * blk
        hi = min(n, (b + 1) * blk)
        centers.append(0.5 * (lo + hi))
        scales.append(float(np.percentile(mwa[lo:hi], 92)) + 1e-12)
    local_scale = np.interp(np.arange(n, dtype=np.float64), centers, scales)
    mwa_norm = mwa / local_scale
    peaks, _ = signal.find_peaks(mwa_norm, distance=int(0.42 * fs), height=0.35, prominence=0.20)
    rad = int(0.06 * fs)
    refined = []
    for pk in peaks:
        lo, hi = max(0, pk - rad), min(n, pk + rad)
        refined.append(lo + int(np.argmax(np.abs(xf[lo:hi]))))
    return np.unique(np.array(refined, dtype=np.int64))


def exact_op2_phi_asym(vals: np.ndarray) -> tuple[Fraction, int, float]:
    n = len(vals)
    if n < 5:
        return Fraction(0, 1), 0, 0.0
    a = vals[:-2]
    b = vals[1:-1]
    c = vals[2:]
    ties = (a == b) | (b == c) | (a == c)
    states = np.full(n - 2, 6, dtype=np.int64)
    st = ~ties
    ab = a < b
    bc = b < c
    ac = a < c
    states[st & ab & bc] = 0
    states[st & ab & (~bc) & ac] = 1
    states[st & ab & (~bc) & (~ac)] = 2
    states[st & (~ab) & ac] = 3
    states[st & (~ab) & (~ac) & bc] = 4
    states[st & (~ab) & (~ac) & (~bc)] = 5

    idx = states[:-1] * 7 + states[1:]
    counts = np.bincount(idx, minlength=49).reshape(7, 7)
    asym_num = 0
    asym_den = 0
    signed_flux = 0
    for i in range(7):
        for j in range(i + 1, 7):
            cij = int(counts[i, j])
            cji = int(counts[j, i])
            diff = cij - cji
            tot = cij + cji
            asym_num += diff * diff
            asym_den += tot * tot
            signed_flux += diff
    phi = Fraction(asym_num, asym_den) if asym_den > 0 else Fraction(0, 1)
    return phi, signed_flux, float(phi)


def phi_asym_fast_batch(mat: np.ndarray) -> np.ndarray:
    out = np.zeros(mat.shape[0], dtype=np.float64)
    for k in range(mat.shape[0]):
        out[k] = exact_op2_phi_asym(mat[k])[2]
    return out


# =============================================================================
# Per-Subject Worker (Deterministic Per-Subject Seed, Parallelized Across 5 CPU Cores)
# =============================================================================

def process_subject(args: tuple[int, str, dict[int, dict[str, Any]], str]) -> dict[str, Any]:
    s_idx, sub, audio_db, cache_str = args
    t_sub = time.time()
    rng = np.random.default_rng(SEED + 1009 * s_idx)
    croot = Path(cache_str)

    sos_dt = signal.butter(3, [1.0, 8.0], btype="bandpass", fs=FS_EEG, output="sos")
    sos_ab = signal.butter(3, [8.0, 24.0], btype="bandpass", fs=FS_EEG, output="sos")
    sos_beta = signal.butter(3, [12.0, 30.0], btype="bandpass", fs=FS_EEG, output="sos")
    sos_gamma = signal.butter(3, [30.0, 60.0], btype="bandpass", fs=FS_EEG, output="sos")
    sos_ecg50 = signal.butter(3, [0.5, 20.0], btype="bandpass", fs=50.0, output="sos")

    p_cls = croot / sub / "eeg" / f"{sub}_task-classicalMusic_eeg.edf"
    p_ev = croot / sub / "eeg" / f"{sub}_task-classicalMusic_events.tsv"
    p_wsh = croot / sub / "eeg" / f"{sub}_task-washout_eeg.edf"

    labels_c, data_c, fs_c = read_edf(p_cls)
    labels_w, data_w, fs_w = read_edf(p_wsh)
    idx_c = {l.lower(): i for i, l in enumerate(labels_c)}
    idx_w = {l.lower(): i for i, l in enumerate(labels_w)}

    patches_c, psd_diag = preprocess_eeg_1000_to_125(labels_c, data_c, fs_c, use_car=True)
    patches_c_fcz, _ = preprocess_eeg_1000_to_125(labels_c, data_c, fs_c, use_car=False)
    patches_w, _ = preprocess_eeg_1000_to_125(labels_w, data_w, fs_w, use_car=True)

    y_dt_full = signal.sosfiltfilt(sos_dt, patches_c, axis=1)
    y_ab_full = signal.sosfiltfilt(sos_ab, patches_c, axis=1)
    y_beta_full = signal.sosfiltfilt(sos_beta, patches_c, axis=1)
    y_gamma_full = signal.sosfiltfilt(sos_gamma, patches_c, axis=1)

    z_dt_c = signal.hilbert(y_dt_full, axis=1)
    u_dt_c = z_dt_c / (np.abs(z_dt_c) + 1e-12)
    z_ab_c = signal.hilbert(y_ab_full, axis=1)
    u_ab_c = z_ab_c / (np.abs(z_ab_c) + 1e-12)
    z_dt_fcz = signal.hilbert(signal.sosfiltfilt(sos_dt, patches_c_fcz, axis=1), axis=1)
    u_dt_fcz = z_dt_fcz / (np.abs(z_dt_fcz) + 1e-12)

    z_dt_w = signal.hilbert(signal.sosfiltfilt(sos_dt, patches_w, axis=1), axis=1)
    u_dt_w = z_dt_w / (np.abs(z_dt_w) + 1e-12)
    z_ab_w = signal.hilbert(signal.sosfiltfilt(sos_ab, patches_w, axis=1), axis=1)
    u_ab_w = z_ab_w / (np.abs(z_ab_w) + 1e-12)

    ft_v = signal.resample_poly(data_c[idx_c["ft_valance"]], 1, 8)
    ft_a = signal.resample_poly(data_c[idx_c["ft_arousal"]], 1, 8)

    ev768 = load_events_768(p_ev)
    classical_trials = []
    ghost_trials = []
    for t0_ev in ev768:
        i0_raw = max(0, int((t0_ev - 2.0) * fs_c))
        i1_raw = min(data_c.shape[1], int((t0_ev + 3.0) * fs_c))
        pid = int(round(float(data_c[idx_c["music"], i0_raw:i1_raw].max()) * 20.0))
        tt = int(round(float(data_c[idx_c["trialtype"], i0_raw:i1_raw].max()) * 20.0))
        if pid > 0 and tt in (1, 2):
            dur_s = audio_db[pid]["dur_s"] if pid in audio_db else 125.0
            classical_trials.append((t0_ev, pid, tt, dur_s))
        elif pid == 0 and tt == 0:
            ghost_trials.append((t0_ev, 125.0))

    def mean_cech_windows(u_arr: np.ndarray, intervals_s: list[tuple[float, float]]) -> float:
        wlen = int(3.0 * FS_EEG)
        starts = []
        for s_sec, e_sec in intervals_s:
            a0 = int(s_sec * FS_EEG)
            a1 = min(u_arr.shape[1], int(e_sec * FS_EEG))
            starts.extend(range(a0, a1 - wlen, wlen))
        if not starts:
            return 0.0
        return float(np.mean(prefix_cech_batch(u_arr, np.array(starts, dtype=np.int64), wlen)))

    cls_intervals = [(t0 + 4.0, t0 + dur - 4.0) for (t0, _pid, _tt, dur) in classical_trials]
    gho_intervals = [(t0 + 4.0, t0 + dur - 4.0) for (t0, dur) in ghost_trials]
    wsh_intervals = [(4.0, (patches_w.shape[1] / FS_EEG) - 4.0)]

    cech_dt_cls = mean_cech_windows(u_dt_c, cls_intervals)
    cech_dt_gho = mean_cech_windows(u_dt_c, gho_intervals)
    cech_dt_wsh = mean_cech_windows(u_dt_w, wsh_intervals)
    cech_ab_cls = mean_cech_windows(u_ab_c, cls_intervals)
    cech_ab_gho = mean_cech_windows(u_ab_c, gho_intervals)
    cech_ab_wsh = mean_cech_windows(u_ab_w, wsh_intervals)

    # --- ECG R-peaks & Track S20c Phi_asym ---
    ecg_c = data_c[idx_c["ecg"]]
    ecg_w = data_w[idx_w["ecg"]]
    r_cls_all = detect_rpeaks_adaptive(ecg_c, fs_c)
    r_wsh_all = detect_rpeaks_adaptive(ecg_w, fs_w)

    def ibi_in_intervals(r_peaks: np.ndarray, intervals_s: list[tuple[float, float]], fs_r: float) -> np.ndarray:
        ibis = []
        for s_sec, e_sec in intervals_s:
            m = (r_peaks >= s_sec * fs_r) & (r_peaks <= e_sec * fs_r)
            sub_p = r_peaks[m]
            if len(sub_p) >= 6:
                d = np.diff(sub_p) / fs_r
                good = d[(d >= 0.42) & (d <= 1.50)]
                if len(good) >= 5:
                    ibis.append(good)
        return np.concatenate(ibis) if ibis else np.array([], dtype=np.float64)

    ibi_cls = ibi_in_intervals(r_cls_all, cls_intervals, fs_c)
    ibi_gho = ibi_in_intervals(r_cls_all, gho_intervals, fs_c)
    ibi_wsh = ibi_in_intervals(r_wsh_all, wsh_intervals, fs_w)

    l_match = min(len(ibi_cls), len(ibi_gho), len(ibi_wsh))
    phi_ibi_cls_q, _, phi_ibi_cls = exact_op2_phi_asym(ibi_cls)
    _, _, phi_ibi_gho = exact_op2_phi_asym(ibi_gho)
    _, _, phi_ibi_wsh = exact_op2_phi_asym(ibi_wsh)

    def mean_matched_phi(arr: np.ndarray, w_len: int) -> float:
        if len(arr) < w_len or w_len < 15:
            return exact_op2_phi_asym(arr)[2]
        step = max(1, w_len // 2)
        return float(np.mean([exact_op2_phi_asym(arr[s : s + w_len])[2] for s in range(0, len(arr) - w_len + 1, step)]))

    phi_ibi_cls_matched = mean_matched_phi(ibi_cls, l_match)
    phi_ibi_gho_matched = mean_matched_phi(ibi_gho, l_match)
    phi_ibi_wsh_matched = mean_matched_phi(ibi_wsh, l_match)

    ibi_sub = ibi_cls[: max(l_match, min(len(ibi_cls), 256))]
    phi_ibi_sub_obs = exact_op2_phi_asym(ibi_sub)[2]
    ibi_surr = iaaft_surrogates_batch(ibi_sub, N_PERM, rng, n_iter=8)
    phi_ibi_iaaft_p = float((1 + np.sum(phi_asym_fast_batch(ibi_surr) >= phi_ibi_sub_obs)) / (N_PERM + 1))

    # ECG waveform 50 Hz Phi_asym (length-matched 40s chunks)
    ecg_c_50 = signal.sosfiltfilt(sos_ecg50, signal.resample_poly(ecg_c, 1, 20))
    ecg_w_50 = signal.sosfiltfilt(sos_ecg50, signal.resample_poly(ecg_w, 1, 20))
    w50 = int(40.0 * 50.0)

    def chunk_phi(sig: np.ndarray, intervals_s: list[tuple[float, float]], fs_s: float, w_samp: int) -> tuple[float, np.ndarray]:
        vals = []
        sample_seg = None
        for s_sec, e_sec in intervals_s:
            a0 = int(s_sec * fs_s)
            a1 = min(len(sig), int(e_sec * fs_s))
            for pos in range(a0, a1 - w_samp + 1, w_samp):
                seg = sig[pos : pos + w_samp]
                if sample_seg is None:
                    sample_seg = seg
                vals.append(exact_op2_phi_asym(seg)[2])
        if sample_seg is None:
            sample_seg = sig[:w_samp]
        return (float(np.mean(vals)) if vals else 0.0), sample_seg

    phi_wave_cls, seg_wave_cls = chunk_phi(ecg_c_50, cls_intervals, 50.0, w50)
    phi_wave_gho, _ = chunk_phi(ecg_c_50, gho_intervals, 50.0, w50)
    phi_wave_wsh, _ = chunk_phi(ecg_w_50, wsh_intervals, 50.0, w50)
    wave_surr = iaaft_surrogates_batch(seg_wave_cls, N_PERM, rng, n_iter=8)
    phi_wave_iaaft_p = float(
        (1 + np.sum(phi_asym_fast_batch(wave_surr) >= exact_op2_phi_asym(seg_wave_cls)[2])) / (N_PERM + 1)
    )

    y_dt_32_c = signal.resample_poly(y_dt_full.mean(axis=0), 1, 4)
    y_dt_32_w = signal.resample_poly(np.real(z_dt_w).mean(axis=0), 1, 4)
    w32 = int(40.0 * 31.25)
    phi_eeg_cls, seg_eeg_cls = chunk_phi(y_dt_32_c, cls_intervals, 31.25, w32)
    phi_eeg_gho, _ = chunk_phi(y_dt_32_c, gho_intervals, 31.25, w32)
    phi_eeg_wsh, _ = chunk_phi(y_dt_32_w, wsh_intervals, 31.25, w32)
    eeg_surr = iaaft_surrogates_batch(seg_eeg_cls, N_PERM, rng, n_iter=8)
    phi_eeg_iaaft_p = float(
        (1 + np.sum(phi_asym_fast_batch(eeg_surr) >= exact_op2_phi_asym(seg_eeg_cls)[2])) / (N_PERM + 1)
    )

    # --- FEELTRACE affective clicks vs ft_ghost ---
    ft_music_deltas: list[float] = []
    ft_ghost_deltas: list[float] = []
    ft_music_jitter = np.zeros(N_PERM, dtype=np.float64)

    def detect_ft_peaks(s_sec: float, dur_s: float) -> list[float]:
        a0 = int(s_sec * FS_EEG)
        a1 = min(len(ft_v), int((s_sec + dur_s) * FS_EEG))
        if a1 - a0 < int(20 * FS_EEG):
            return []
        fv, fa = ft_v[a0:a1], ft_a[a0:a1]
        if fv.std() < 1e-3 and fa.std() < 1e-3:
            return []
        step = int(FS_EEG)
        spd = np.sqrt((fv[step:] - fv[:-step]) ** 2 + (fa[step:] - fa[:-step]) ** 2)
        pks, _ = signal.find_peaks(spd, distance=int(8.0 * FS_EEG), prominence=float(np.std(spd) * 0.8))
        out_t = [s_sec + (p + 0.5 * step) / FS_EEG for p in pks if 6.0 <= (p + 0.5 * step) / FS_EEG <= dur_s - 4.0]
        return out_t[:8]

    w_tens = int(3 * FS_EEG)
    w_res = int(2 * FS_EEG)
    for t0_ev, _pid, tt, dur_s in classical_trials:
        if tt == 1:
            pks = detect_ft_peaks(t0_ev, dur_s)
            for tau in pks:
                c_i = int(tau * FS_EEG)
                ot, wtt = window_cech_cocycle(u_dt_c, c_i - int(4 * FS_EEG), c_i - int(FS_EEG))
                orr, wrr = window_cech_cocycle(u_dt_c, c_i, c_i + w_res)
                ft_music_deltas.append(cech_k4_fast(orr, wrr) - cech_k4_fast(ot, wtt))
                s_lo = int((t0_ev + 5.0) * FS_EEG)
                s_hi = int((t0_ev + dur_s - 3.0) * FS_EEG)
                sh = rng.integers(s_lo, max(s_lo + 1, s_hi), size=N_PERM)
                ft_music_jitter += prefix_cech_batch(u_dt_c, sh, w_res) - prefix_cech_batch(u_dt_c, sh - int(4 * FS_EEG), w_tens)

    for t0_ev, dur_s in ghost_trials:
        for tau in detect_ft_peaks(t0_ev, dur_s):
            c_i = int(tau * FS_EEG)
            ot, wtt = window_cech_cocycle(u_dt_c, c_i - int(4 * FS_EEG), c_i - int(FS_EEG))
            orr, wrr = window_cech_cocycle(u_dt_c, c_i, c_i + w_res)
            ft_ghost_deltas.append(cech_k4_fast(orr, wrr) - cech_k4_fast(ot, wtt))

    # --- Audio-Aligned Classical Trials (p1..p7) ---
    aligned_trials = [(t0, pid, tt, dur) for (t0, pid, tt, dur) in classical_trials if pid in audio_db]
    lags_trf = (0, 12, 25, 37)
    trial_cache = []
    for t0_ev, pid, tt, dur_s in aligned_trials:
        a_info = audio_db[pid]
        x_feat = a_info["feats_125"]
        i0 = int(round(t0_ev * FS_EEG))
        t_len = min(x_feat.shape[1], patches_c.shape[1] - i0)
        if t_len < int(60 * FS_EEG):
            continue
        x_seg = x_feat[:, :t_len]
        trial_cache.append({
            "t0_ev": t0_ev,
            "pid": pid,
            "tt": tt,
            "t_len": t_len,
            "x_seg": x_seg,
            "x_des": build_lag_design(x_seg, lags_trf),
            "y_dt": y_dt_full[:, i0 : i0 + t_len],
            "y_ab": y_ab_full[:, i0 : i0 + t_len],
            "y_beta": y_beta_full[:, i0 : i0 + t_len],
            "y_gamma": y_gamma_full[:, i0 : i0 + t_len],
            "u_dt_fcz": u_dt_fcz[:, i0 : i0 + t_len],
            "boundaries_s": [b for b in a_info["boundaries_s"] if (b + 2.5) * FS_EEG < t_len],
        })

    cech_dt_deltas: list[float] = []
    cech_dt_fcz_deltas: list[float] = []
    cech_ab_deltas: list[float] = []
    cech_dt_iaaft = np.zeros(N_PERM, dtype=np.float64)
    cech_dt_jitter = np.zeros(N_PERM, dtype=np.float64)
    cech_ab_iaaft = np.zeros(N_PERM, dtype=np.float64)
    cech_ab_jitter = np.zeros(N_PERM, dtype=np.float64)

    trf_r_obs: list[float] = []
    trf_r_null = np.zeros(N_PERM, dtype=np.float64)

    schur_deltas: list[float] = []
    schur_match_diffs: list[float] = []
    schur_circ = np.zeros(N_PERM, dtype=np.float64)
    dark_deltas: list[float] = []
    dark_match_diffs: list[float] = []
    dark_circ = np.zeros(N_PERM, dtype=np.float64)

    pac_g_res: list[float] = []
    pac_g_tens: list[float] = []
    pac_g_match: list[float] = []
    pac_g_circ = np.zeros(N_PERM, dtype=np.float64)
    pac_b_res: list[float] = []
    pac_b_tens: list[float] = []
    pac_b_match: list[float] = []
    pac_b_circ = np.zeros(N_PERM, dtype=np.float64)

    krein_inertias: list[tuple[int, int, int]] = []
    psd_coherence_inertias: list[tuple[int, int, int]] = []
    exact_cech_max_err = 0.0
    exact_gobs_check: dict[str, Any] = {}

    ecg_r_corr: list[float] = []
    ecg_r_null = np.zeros(N_PERM, dtype=np.float64)
    ecg_b_ibi: list[float] = []
    ecg_b_ibi_null = np.zeros(N_PERM, dtype=np.float64)

    for ti, tr in enumerate(trial_cache):
        others = [trial_cache[j] for j in range(len(trial_cache)) if j != ti]
        x_tr = np.vstack([o["x_des"] for o in others]) if others else tr["x_des"]
        y_tr = np.vstack([o["y_dt"].T for o in others]) if others else tr["y_dt"].T
        p_dim = x_tr.shape[1]
        lam = 10.0 * float(np.trace(x_tr.T @ x_tr)) / p_dim
        xtx_inv = np.linalg.inv(x_tr.T @ x_tr + lam * np.eye(p_dim))
        w_trf = xtx_inv @ (x_tr.T @ y_tr)
        y_hat = (tr["x_des"] @ w_trf).T
        y_resid_dt = tr["y_dt"] - y_hat

        # Vectorized circular-shift TRF correlation null via FFT cross-correlation!
        t_len = tr["t_len"]
        yd_z = (tr["y_dt"] - tr["y_dt"].mean(axis=1, keepdims=True)) / (tr["y_dt"].std(axis=1, keepdims=True) + 1e-12)
        yh_z = (y_hat - y_hat.mean(axis=1, keepdims=True)) / (y_hat.std(axis=1, keepdims=True) + 1e-12)
        trf_r_obs.append(float(np.mean(np.sum(yd_z * yh_z, axis=1) / t_len)))
        cc_full = np.fft.irfft(np.fft.rfft(yd_z, axis=1) * np.conj(np.fft.rfft(yh_z, axis=1)), n=t_len, axis=1) / t_len
        cc_mean = np.mean(cc_full, axis=0)
        sh_trf = rng.integers(int(5 * FS_EEG), t_len - int(5 * FS_EEG), size=N_PERM)
        trf_r_null += cc_mean[sh_trf]

        if others:
            y_g_tr = np.vstack([o["y_gamma"].T for o in others])
            y_b_tr = np.vstack([o["y_beta"].T for o in others])
            y_resid_gamma = tr["y_gamma"] - (tr["x_des"] @ (xtx_inv @ (x_tr.T @ y_g_tr))).T
            y_resid_beta = tr["y_beta"] - (tr["x_des"] @ (xtx_inv @ (x_tr.T @ y_b_tr))).T
        else:
            y_resid_gamma = tr["y_gamma"]
            y_resid_beta = tr["y_beta"]

        z_dt_tr = signal.hilbert(tr["y_dt"], axis=1)
        u_dt_tr = z_dt_tr / (np.abs(z_dt_tr) + 1e-12)
        z_ab_tr = signal.hilbert(tr["y_ab"], axis=1)
        u_ab_tr = z_ab_tr / (np.abs(z_ab_tr) + 1e-12)
        phase_dt_resid = np.angle(signal.hilbert(y_resid_dt, axis=1))
        amp_g_resid = np.abs(signal.hilbert(y_resid_gamma, axis=1))
        amp_b_resid = np.abs(signal.hilbert(y_resid_beta, axis=1))

        # Precompute IAAFT surrogates at 31.25 Hz (for 1-8 Hz) and 62.5 Hz (for 8-24 Hz)
        y_dt_ds4 = tr["y_dt"][:, ::4]
        y_ab_ds2 = tr["y_ab"][:, ::2]
        surr_dt_u = np.empty((4, N_PERM, y_dt_ds4.shape[1]), dtype=np.complex128)
        surr_ab_u = np.empty((4, N_PERM, y_ab_ds2.shape[1]), dtype=np.complex128)
        for p_i in range(4):
            z_s = signal.hilbert(iaaft_surrogates_batch(y_dt_ds4[p_i], N_PERM, rng, n_iter=6), axis=1)
            surr_dt_u[p_i] = z_s / (np.abs(z_s) + 1e-12)
            z_s2 = signal.hilbert(iaaft_surrogates_batch(y_ab_ds2[p_i], N_PERM, rng, n_iter=6), axis=1)
            surr_ab_u[p_i] = z_s2 / (np.abs(z_s2) + 1e-12)

        # Precompute prefix sums for jitter Cech null on u_dt_tr and u_ab_tr
        cs_dt = np.zeros((6, t_len + 1), dtype=np.complex128)
        cs_ab = np.zeros((6, t_len + 1), dtype=np.complex128)
        for e_i, (pa, pb) in enumerate(K4_EDGES):
            cs_dt[e_i, 1:] = np.cumsum(u_dt_tr[pa] * np.conj(u_dt_tr[pb]))
            cs_ab[e_i, 1:] = np.cumsum(u_ab_tr[pa] * np.conj(u_ab_tr[pb]))

        env_125 = tr["x_seg"][0]
        bounds_s = tr["boundaries_s"]

        # Cardiac-acoustic coupling via FFT circular correlation
        t0_ev = tr["t0_ev"]
        m_rp = (r_cls_all >= t0_ev * fs_c) & (r_cls_all <= (t0_ev + t_len / FS_EEG) * fs_c)
        rp_tr = (r_cls_all[m_rp] / fs_c) - t0_ev
        if len(rp_tr) >= 20:
            ibis_tr = np.diff(rp_tr)
            t_mid = 0.5 * (rp_tr[:-1] + rp_tr[1:])
            ok = (ibis_tr >= 0.42) & (ibis_tr <= 1.50)
            if np.sum(ok) >= 15:
                t_4hz = np.arange(2.0, (t_len / FS_EEG) - 2.0, 0.25)
                ibi_4hz = np.interp(t_4hz, t_mid[ok], ibis_tr[ok])
                env_4hz = np.interp(t_4hz, np.arange(t_len) / FS_EEG, env_125)
                iz = (ibi_4hz - ibi_4hz.mean()) / (ibi_4hz.std() + 1e-12)
                ez = (env_4hz - env_4hz.mean()) / (env_4hz.std() + 1e-12)
                n4 = len(iz)
                ecg_r_corr.append(float(np.dot(iz, ez) / n4))
                cc4 = np.fft.irfft(np.fft.rfft(iz) * np.conj(np.fft.rfft(ez)), n=n4) / n4
                sh4 = rng.integers(20, max(21, n4 - 20), size=N_PERM)
                ecg_r_null += cc4[sh4]
                cs_ibi = np.concatenate([[0.0], np.cumsum(ibi_4hz)])
                for tau in bounds_s:
                    j_c = int(round((tau - 2.0) * 4.0))
                    if j_c - 16 >= 0 and j_c + 8 <= n4:
                        mean_t = (cs_ibi[j_c - 4] - cs_ibi[j_c - 16]) / 12.0
                        mean_r = (cs_ibi[j_c + 8] - cs_ibi[j_c]) / 8.0
                        ecg_b_ibi.append(float(mean_r - mean_t))
                        j_sh = rng.integers(16, max(17, n4 - 8), size=N_PERM)
                        mt_s = (cs_ibi[j_sh - 4] - cs_ibi[j_sh - 16]) / 12.0
                        mr_s = (cs_ibi[j_sh + 8] - cs_ibi[j_sh]) / 8.0
                        ecg_b_ibi_null += mr_s - mt_s

        min_i = int(4.5 * FS_EEG)
        max_i = t_len - int(2.5 * FS_EEG)
        span = max(1, max_i - min_i)

        for b_idx, tau_s in enumerate(bounds_s):
            c_idx = int(round(tau_s * FS_EEG))
            t0_i, t1_i = c_idx - int(4 * FS_EEG), c_idx - int(FS_EEG)
            r0_i, r1_i = c_idx, c_idx + w_res
            if t0_i < 0 or r1_i > t_len:
                continue

            # (A) EXP-Q58a
            om_t_dt, wt_t_dt = window_cech_cocycle(u_dt_tr, t0_i, t1_i)
            om_r_dt, wt_r_dt = window_cech_cocycle(u_dt_tr, r0_i, r1_i)
            cech_dt_deltas.append(cech_k4_fast(om_r_dt, wt_r_dt) - cech_k4_fast(om_t_dt, wt_t_dt))

            if b_idx == 0:
                exact_q = float(exact_cech_k4_acalc(om_r_dt, wt_r_dt))
                om_qf = np.array([float(q16(float(x))) for x in om_r_dt])
                wt_qf = np.array([float(max(Fraction(1, 65536), q16(float(w)))) for w in wt_r_dt])
                exact_cech_max_err = max(exact_cech_max_err, abs(exact_q - cech_k4_fast(om_qf, wt_qf)))

            om_tf, wt_tf = window_cech_cocycle(tr["u_dt_fcz"], t0_i, t1_i)
            om_rf, wt_rf = window_cech_cocycle(tr["u_dt_fcz"], r0_i, r1_i)
            cech_dt_fcz_deltas.append(cech_k4_fast(om_rf, wt_rf) - cech_k4_fast(om_tf, wt_tf))

            om_t_ab, wt_t_ab = window_cech_cocycle(u_ab_tr, t0_i, t1_i)
            om_r_ab, wt_r_ab = window_cech_cocycle(u_ab_tr, r0_i, r1_i)
            cech_ab_deltas.append(cech_k4_fast(om_r_ab, wt_r_ab) - cech_k4_fast(om_t_ab, wt_t_ab))

            # Vectorized IAAFT batch Cech
            t0_4, t1_4, r0_4, r1_4 = t0_i // 4, t1_i // 4, r0_i // 4, r1_i // 4
            t0_2, t1_2, r0_2, r1_2 = t0_i // 2, t1_i // 2, r0_i // 2, r1_i // 2
            csd_t_dt = np.empty((N_PERM, 6), dtype=np.complex128)
            csd_r_dt = np.empty((N_PERM, 6), dtype=np.complex128)
            csd_t_ab = np.empty((N_PERM, 6), dtype=np.complex128)
            csd_r_ab = np.empty((N_PERM, 6), dtype=np.complex128)
            for e_i, (pa, pb) in enumerate(K4_EDGES):
                csd_t_dt[:, e_i] = np.mean(surr_dt_u[pa, :, t0_4:t1_4] * np.conj(surr_dt_u[pb, :, t0_4:t1_4]), axis=1)
                csd_r_dt[:, e_i] = np.mean(surr_dt_u[pa, :, r0_4:r1_4] * np.conj(surr_dt_u[pb, :, r0_4:r1_4]), axis=1)
                csd_t_ab[:, e_i] = np.mean(surr_ab_u[pa, :, t0_2:t1_2] * np.conj(surr_ab_u[pb, :, t0_2:t1_2]), axis=1)
                csd_r_ab[:, e_i] = np.mean(surr_ab_u[pa, :, r0_2:r1_2] * np.conj(surr_ab_u[pb, :, r0_2:r1_2]), axis=1)
            cech_dt_iaaft += (
                cech_k4_batch(np.angle(csd_r_dt) / math.pi, np.abs(csd_r_dt))
                - cech_k4_batch(np.angle(csd_t_dt) / math.pi, np.abs(csd_t_dt))
            )
            cech_ab_iaaft += (
                cech_k4_batch(np.angle(csd_r_ab) / math.pi, np.abs(csd_r_ab))
                - cech_k4_batch(np.angle(csd_t_ab) / math.pi, np.abs(csd_t_ab))
            )

            # Vectorized O(1) jitter batch Cech via prefix sums
            jit_off = rng.integers(int(5.0 * FS_EEG), max(int(5.0 * FS_EEG) + 1, span - int(5.0 * FS_EEG)), size=N_PERM)
            jc = min_i + ((c_idx - min_i + jit_off) % span)
            jt0 = jc - int(4 * FS_EEG)
            csd_jt1 = (cs_dt[:, jt0 + w_tens] - cs_dt[:, jt0]).T / float(w_tens)
            csd_jr1 = (cs_dt[:, jc + w_res] - cs_dt[:, jc]).T / float(w_res)
            cech_dt_jitter += (
                cech_k4_batch(np.angle(csd_jr1) / math.pi, np.abs(csd_jr1))
                - cech_k4_batch(np.angle(csd_jt1) / math.pi, np.abs(csd_jt1))
            )
            csd_jt2 = (cs_ab[:, jt0 + w_tens] - cs_ab[:, jt0]).T / float(w_tens)
            csd_jr2 = (cs_ab[:, jc + w_res] - cs_ab[:, jc]).T / float(w_res)
            cech_ab_jitter += (
                cech_k4_batch(np.angle(csd_jr2) / math.pi, np.abs(csd_jr2))
                - cech_k4_batch(np.angle(csd_jt2) / math.pi, np.abs(csd_jt2))
            )

            # (B) EXP-Q58b
            res_energy = float(np.mean(env_125[r0_i:r1_i]))
            cand_c = []
            for pos in range(min_i, max_i, int(2 * FS_EEG)):
                if all(abs(pos / FS_EEG - bs) >= 5.0 for bs in bounds_s):
                    cand_c.append((abs(float(np.mean(env_125[pos : pos + w_res])) - res_energy), pos))
            m_pos = min(cand_c, key=lambda z: z[0])[1] if cand_c else (min_i + ((c_idx - min_i + int(7 * FS_EEG)) % span))
            mr0, mr1 = m_pos, m_pos + w_res

            g_tens = schur_and_dark_mode_window(tr["y_dt"][:, t0_i:t1_i], tr["x_seg"][:, t0_i:t1_i])
            g_res = schur_and_dark_mode_window(tr["y_dt"][:, r0_i:r1_i], tr["x_seg"][:, r0_i:r1_i])
            g_mat = schur_and_dark_mode_window(tr["y_dt"][:, mr0:mr1], tr["x_seg"][:, mr0:mr1])
            schur_deltas.append(g_res["schur_frac"] - g_tens["schur_frac"])
            schur_match_diffs.append(g_res["schur_frac"] - g_mat["schur_frac"])
            dark_deltas.append(g_res["dark_norm_rel"] - g_tens["dark_norm_rel"])
            dark_match_diffs.append(g_res["dark_norm_rel"] - g_mat["dark_norm_rel"])

            if ti == 0 and b_idx == 0:
                exact_gobs_check = exact_gobs_acalc_check(tr["y_dt"][:, r0_i:r1_i], tr["x_seg"][:, r0_i:r1_i])

            # Krein signed-coupling inertia + Gate-5 PSD non-congruence check
            d_shift = directed_lag_sym(y_resid_dt[:, r0_i:r1_i]) - directed_lag_sym(y_resid_dt[:, t0_i:t1_i])
            d_shift_q = tuple(tuple(q16(float(d_shift[a, b])) for b in range(4)) for a in range(4))
            krein_inertias.append(acalc.op_krein_inertia(d_shift_q).as_tuple())
            if b_idx == 0:
                cov_r = np.cov(y_resid_dt[:, r0_i:r1_i])
                cov_r = 0.5 * (cov_r + cov_r.T) + 1e-3 * np.eye(4)
                cov_q = tuple(tuple(q16(float(cov_r[a, b])) for b in range(4)) for a in range(4))
                psd_coherence_inertias.append(acalc.op_krein_inertia(cov_q).as_tuple())

            # Vectorized circular-shift Schur/Dark-Mode null
            sh_y = rng.integers(int(5 * FS_EEG), t_len - int(5 * FS_EEG), size=N_PERM)
            st_t = (t0_i + sh_y) % (t_len - w_tens)
            st_r = (r0_i + sh_y) % (t_len - w_res)
            sf_t, dr_t = schur_dark_circ_batch(tr["y_dt"], tr["x_seg"][:, t0_i:t1_i], st_t)
            sf_r, dr_r = schur_dark_circ_batch(tr["y_dt"], tr["x_seg"][:, r0_i:r1_i], st_r)
            schur_circ += sf_r - sf_t
            dark_circ += dr_r - dr_t

            # TRF-Residual PAC (primary 30-60 Hz gamma + diagnostic 12-30 Hz beta)
            pac_g_res.append(float(np.mean([tort_pac_mi(phase_dt_resid[p, r0_i:r1_i], amp_g_resid[p, r0_i:r1_i]) for p in range(4)])))
            pac_g_tens.append(float(np.mean([tort_pac_mi(phase_dt_resid[p, t0_i:t1_i], amp_g_resid[p, t0_i:t1_i]) for p in range(4)])))
            pac_g_match.append(float(np.mean([tort_pac_mi(phase_dt_resid[p, mr0:mr1], amp_g_resid[p, mr0:mr1]) for p in range(4)])))
            pac_b_res.append(float(np.mean([tort_pac_mi(phase_dt_resid[p, r0_i:r1_i], amp_b_resid[p, r0_i:r1_i]) for p in range(4)])))
            pac_b_tens.append(float(np.mean([tort_pac_mi(phase_dt_resid[p, t0_i:t1_i], amp_b_resid[p, t0_i:t1_i]) for p in range(4)])))
            pac_b_match.append(float(np.mean([tort_pac_mi(phase_dt_resid[p, mr0:mr1], amp_b_resid[p, mr0:mr1]) for p in range(4)])))

            sh_p = rng.integers(int(0.4 * w_res), int(0.9 * w_res), size=N_PERM)
            pac_g_circ += tort_pac_circ_batch(phase_dt_resid[:, r0_i:r1_i], amp_g_resid[:, r0_i:r1_i], sh_p)
            pac_b_circ += tort_pac_circ_batch(phase_dt_resid[:, r0_i:r1_i], amp_b_resid[:, r0_i:r1_i], sh_p)

    rec = {
        "n_classical_trials": len(classical_trials),
        "n_audio_aligned_trials": len(trial_cache),
        "n_ghost_trials": len(ghost_trials),
        "n_boundaries": len(cech_dt_deltas),
        "elapsed_sec": round(time.time() - t_sub, 2),
        "psd_diag": psd_diag,
        "cech_dt_classical": clean_float(cech_dt_cls),
        "cech_dt_ghost": clean_float(cech_dt_gho),
        "cech_dt_washout": clean_float(cech_dt_wsh),
        "cech_ab_classical": clean_float(cech_ab_cls),
        "cech_ab_ghost": clean_float(cech_ab_gho),
        "cech_ab_washout": clean_float(cech_ab_wsh),
        "delta_cech_dt_mean": clean_float(float(np.mean(cech_dt_deltas))) if cech_dt_deltas else 0.0,
        "delta_cech_ab_mean": clean_float(float(np.mean(cech_ab_deltas))) if cech_ab_deltas else 0.0,
        "trf_r_mean": clean_float(float(np.mean(trf_r_obs))) if trf_r_obs else 0.0,
        "delta_schur_frac_mean": clean_float(float(np.mean(schur_deltas))) if schur_deltas else 0.0,
        "delta_dark_rel_mean": clean_float(float(np.mean(dark_deltas))) if dark_deltas else 0.0,
        "delta_pac_gamma_mean": clean_float(float(np.mean(np.array(pac_g_res) - np.array(pac_g_tens)))) if pac_g_res else 0.0,
        "delta_pac_beta_mean": clean_float(float(np.mean(np.array(pac_b_res) - np.array(pac_b_tens)))) if pac_b_res else 0.0,
        "ecg": {
            "n_ibi_classical": int(len(ibi_cls)),
            "n_ibi_ghost": int(len(ibi_gho)),
            "n_ibi_washout": int(len(ibi_wsh)),
            "L_matched": int(l_match),
            "hr_classical_bpm": clean_float(60.0 / float(np.median(ibi_cls))) if len(ibi_cls) else 0.0,
            "hr_ghost_bpm": clean_float(60.0 / float(np.median(ibi_gho))) if len(ibi_gho) else 0.0,
            "hr_washout_bpm": clean_float(60.0 / float(np.median(ibi_wsh))) if len(ibi_wsh) else 0.0,
            "rmssd_classical_ms": clean_float(1000.0 * float(np.sqrt(np.mean(np.diff(ibi_cls) ** 2)))) if len(ibi_cls) > 2 else 0.0,
            "rmssd_washout_ms": clean_float(1000.0 * float(np.sqrt(np.mean(np.diff(ibi_wsh) ** 2)))) if len(ibi_wsh) > 2 else 0.0,
            "phi_ibi_classical_q": f"{phi_ibi_cls_q.numerator}/{phi_ibi_cls_q.denominator}",
            "phi_ibi_classical_full": clean_float(phi_ibi_cls),
            "phi_ibi_ghost_full": clean_float(phi_ibi_gho),
            "phi_ibi_washout_full": clean_float(phi_ibi_wsh),
            "phi_ibi_classical_matched": clean_float(phi_ibi_cls_matched),
            "phi_ibi_ghost_matched": clean_float(phi_ibi_gho_matched),
            "phi_ibi_washout_matched": clean_float(phi_ibi_wsh_matched),
            "phi_ibi_iaaft_p": clean_float(phi_ibi_iaaft_p),
            "phi_wave50_classical": clean_float(phi_wave_cls),
            "phi_wave50_ghost": clean_float(phi_wave_gho),
            "phi_wave50_washout": clean_float(phi_wave_wsh),
            "phi_wave50_iaaft_p": clean_float(phi_wave_iaaft_p),
            "phi_eeg32_classical": clean_float(phi_eeg_cls),
            "phi_eeg32_ghost": clean_float(phi_eeg_gho),
            "phi_eeg32_washout": clean_float(phi_eeg_wsh),
            "phi_eeg32_iaaft_p": clean_float(phi_eeg_iaaft_p),
        },
    }
    print(
        f"{sub} done in {rec['elapsed_sec']:.1f}s | bounds={rec['n_boundaries']} "
        f"dCech_dt={rec['delta_cech_dt_mean']:+.4f} TRF_r={rec['trf_r_mean']:+.4f} "
        f"dPAC_g={rec['delta_pac_gamma_mean']:+.5f} "
        f"Phi_IBI(cls/wsh)={phi_ibi_cls_matched:.3f}/{phi_ibi_wsh_matched:.3f} "
        f"Phi_wave(cls/wsh)={phi_wave_cls:.3f}/{phi_wave_wsh:.3f}",
        flush=True,
    )
    return {
        "sub": sub,
        "rec": rec,
        "cech_dt_deltas": cech_dt_deltas,
        "cech_dt_fcz_deltas": cech_dt_fcz_deltas,
        "cech_ab_deltas": cech_ab_deltas,
        "cech_dt_iaaft": cech_dt_iaaft,
        "cech_dt_jitter": cech_dt_jitter,
        "cech_ab_iaaft": cech_ab_iaaft,
        "cech_ab_jitter": cech_ab_jitter,
        "ft_music_deltas": ft_music_deltas,
        "ft_ghost_deltas": ft_ghost_deltas,
        "ft_music_jitter": ft_music_jitter,
        "trf_r_obs": trf_r_obs,
        "trf_r_null": trf_r_null,
        "schur_deltas": schur_deltas,
        "schur_match_diffs": schur_match_diffs,
        "schur_circ": schur_circ,
        "dark_deltas": dark_deltas,
        "dark_match_diffs": dark_match_diffs,
        "dark_circ": dark_circ,
        "pac_g_res": pac_g_res,
        "pac_g_tens": pac_g_tens,
        "pac_g_match": pac_g_match,
        "pac_g_circ": pac_g_circ,
        "pac_b_res": pac_b_res,
        "pac_b_tens": pac_b_tens,
        "pac_b_match": pac_b_match,
        "pac_b_circ": pac_b_circ,
        "krein_inertias": krein_inertias,
        "psd_coherence_inertias": psd_coherence_inertias,
        "exact_cech_max_err": exact_cech_max_err,
        "exact_gobs_check": exact_gobs_check,
        "ecg_r_corr": ecg_r_corr,
        "ecg_r_null": ecg_r_null,
        "ecg_b_ibi": ecg_b_ibi,
        "ecg_b_ibi_null": ecg_b_ibi_null,
    }


def main() -> None:
    t_start = time.time()
    croot = cache_root()
    out_dir = Path(__file__).resolve().parent
    manifest_path = out_dir / "stage1_data_manifest.json"
    require(manifest_path.is_file(), "stage1_data_manifest.json missing")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    manifest_sha = hashlib.sha256(manifest_path.read_bytes()).hexdigest()

    audio_db: dict[int, dict[str, Any]] = {}
    for pid, fname in sorted(CLASSICAL_FILES.items()):
        audio_db[pid] = extract_audio_features_and_boundaries(croot / "stimuli" / "classical" / fname)
    print(
        "AUDIO READY:",
        {pid: (round(v["dur_s"], 1), v["n_boundaries"]) for pid, v in audio_db.items()},
        flush=True,
    )

    tasks = [(i, sub, audio_db, str(croot)) for i, sub in enumerate(SUBJECTS)]
    with ProcessPoolExecutor(max_workers=min(5, os.cpu_count() or 4)) as ex:
        results = list(ex.map(process_subject, tasks))

    subj_records = {r["sub"]: r["rec"] for r in results}
    all_cech_dt = [x for r in results for x in r["cech_dt_deltas"]]
    all_cech_dt_fcz = [x for r in results for x in r["cech_dt_fcz_deltas"]]
    all_cech_ab = [x for r in results for x in r["cech_ab_deltas"]]
    n_bound_total = len(all_cech_dt)
    cech_dt_iaaft = sum((r["cech_dt_iaaft"] for r in results), np.zeros(N_PERM))
    cech_dt_jitter = sum((r["cech_dt_jitter"] for r in results), np.zeros(N_PERM))
    cech_ab_iaaft = sum((r["cech_ab_iaaft"] for r in results), np.zeros(N_PERM))
    cech_ab_jitter = sum((r["cech_ab_jitter"] for r in results), np.zeros(N_PERM))

    ft_music_deltas = [x for r in results for x in r["ft_music_deltas"]]
    ft_ghost_deltas = [x for r in results for x in r["ft_ghost_deltas"]]
    ft_music_jitter = sum((r["ft_music_jitter"] for r in results), np.zeros(N_PERM))

    trf_r_obs = [x for r in results for x in r["trf_r_obs"]]
    trf_r_null = sum((r["trf_r_null"] for r in results), np.zeros(N_PERM))

    schur_deltas = [x for r in results for x in r["schur_deltas"]]
    schur_match_diffs = [x for r in results for x in r["schur_match_diffs"]]
    schur_circ = sum((r["schur_circ"] for r in results), np.zeros(N_PERM))
    dark_deltas = [x for r in results for x in r["dark_deltas"]]
    dark_match_diffs = [x for r in results for x in r["dark_match_diffs"]]
    dark_circ = sum((r["dark_circ"] for r in results), np.zeros(N_PERM))

    pac_g_res = [x for r in results for x in r["pac_g_res"]]
    pac_g_tens = [x for r in results for x in r["pac_g_tens"]]
    pac_g_match = [x for r in results for x in r["pac_g_match"]]
    pac_g_circ = sum((r["pac_g_circ"] for r in results), np.zeros(N_PERM))
    pac_b_res = [x for r in results for x in r["pac_b_res"]]
    pac_b_tens = [x for r in results for x in r["pac_b_tens"]]
    pac_b_match = [x for r in results for x in r["pac_b_match"]]
    pac_b_circ = sum((r["pac_b_circ"] for r in results), np.zeros(N_PERM))

    krein_inertias = [x for r in results for x in r["krein_inertias"]]
    psd_coherence_inertias = [x for r in results for x in r["psd_coherence_inertias"]]
    exact_cech_max_err = max(r["exact_cech_max_err"] for r in results)
    exact_gobs_checks = [r["exact_gobs_check"] for r in results if r["exact_gobs_check"]]

    ecg_r_corr = [x for r in results for x in r["ecg_r_corr"]]
    ecg_r_null = sum((r["ecg_r_null"] for r in results), np.zeros(N_PERM))
    ecg_b_ibi = [x for r in results for x in r["ecg_b_ibi"]]
    ecg_b_ibi_null = sum((r["ecg_b_ibi_null"] for r in results), np.zeros(N_PERM))

    # Sub-01 genMusic01..03 control condition (C3)
    sos_dt = signal.butter(3, [1.0, 8.0], btype="bandpass", fs=FS_EEG, output="sos")
    sos_ecg50 = signal.butter(3, [0.5, 20.0], btype="bandpass", fs=50.0, output="sos")
    gen_cech_vals: list[float] = []
    gen_phi_wave_vals: list[float] = []
    for gtask in ["genMusic01", "genMusic02", "genMusic03"]:
        pg = croot / "sub-01" / "eeg" / f"sub-01_task-{gtask}_eeg.edf"
        lg, dg, fsg = read_edf(pg)
        idx_g = {l.lower(): i for i, l in enumerate(lg)}
        patches_g, _ = preprocess_eeg_1000_to_125(lg, dg, fsg, use_car=True)
        zg_dt = signal.hilbert(signal.sosfiltfilt(sos_dt, patches_g, axis=1), axis=1)
        ug_dt = zg_dt / (np.abs(zg_dt) + 1e-12)
        wlen = int(3.0 * FS_EEG)
        starts = np.arange(int(10 * FS_EEG), ug_dt.shape[1] - int(10 * FS_EEG) - wlen, wlen, dtype=np.int64)
        gen_cech_vals.extend(prefix_cech_batch(ug_dt, starts, wlen).tolist())
        eg50 = signal.sosfiltfilt(sos_ecg50, signal.resample_poly(dg[idx_g["ecg"]], 1, 20))
        for pos in range(int(10 * 50), len(eg50) - int(50 * 50), int(40 * 50)):
            gen_phi_wave_vals.append(exact_op2_phi_asym(eg50[pos : pos + int(40 * 50)])[2])
    sub01_gen_control = {
        "cech_dt_genMusic_mean": clean_float(float(np.mean(gen_cech_vals))),
        "cech_dt_classical_sub01": subj_records["sub-01"]["cech_dt_classical"],
        "phi_wave50_genMusic_mean": clean_float(float(np.mean(gen_phi_wave_vals))),
        "phi_wave50_classical_sub01": subj_records["sub-01"]["ecg"]["phi_wave50_classical"],
    }

    def perm_p_less(obs: float, null_arr: np.ndarray) -> float:
        return float((1 + np.sum(null_arr <= obs)) / (len(null_arr) + 1))

    def perm_p_greater(obs: float, null_arr: np.ndarray) -> float:
        return float((1 + np.sum(null_arr >= obs)) / (len(null_arr) + 1))

    def cohens_d_paired(a: np.ndarray, b: np.ndarray) -> float:
        diff = a - b
        sd = float(np.std(diff, ddof=1)) if len(diff) > 1 else 0.0
        return clean_float(float(np.mean(diff)) / sd) if sd > 1e-12 else 0.0

    def cohens_d_1samp(x: np.ndarray) -> float:
        sd = float(np.std(x, ddof=1)) if len(x) > 1 else 0.0
        return clean_float(float(np.mean(x)) / sd) if sd > 1e-12 else 0.0

    # --- ARM 1: EXP-Q58a ---
    obs_cech_dt = float(np.mean(all_cech_dt))
    null_cech_dt_iaaft = cech_dt_iaaft / max(1, n_bound_total)
    null_cech_dt_jitter = cech_dt_jitter / max(1, n_bound_total)
    p_cech_dt_iaaft = perm_p_less(obs_cech_dt, null_cech_dt_iaaft)
    p_cech_dt_jitter = perm_p_less(obs_cech_dt, null_cech_dt_jitter)

    obs_cech_ab = float(np.mean(all_cech_ab))
    null_cech_ab_iaaft = cech_ab_iaaft / max(1, n_bound_total)
    null_cech_ab_jitter = cech_ab_jitter / max(1, n_bound_total)
    p_cech_ab_iaaft = perm_p_less(obs_cech_ab, null_cech_ab_iaaft)
    p_cech_ab_jitter = perm_p_less(obs_cech_ab, null_cech_ab_jitter)

    c_dt_cls = np.array([subj_records[s]["cech_dt_classical"] for s in SUBJECTS])
    c_dt_wsh = np.array([subj_records[s]["cech_dt_washout"] for s in SUBJECTS])
    c_dt_gho = np.array([subj_records[s]["cech_dt_ghost"] for s in SUBJECTS])
    _, p_cw_2s = stats.ttest_rel(c_dt_cls, c_dt_wsh)
    _, p_cg_2s = stats.ttest_rel(c_dt_cls, c_dt_gho)
    p_cw_less = float(p_cw_2s / 2.0) if np.mean(c_dt_cls - c_dt_wsh) < 0 else float(1.0 - p_cw_2s / 2.0)
    p_cg_less = float(p_cg_2s / 2.0) if np.mean(c_dt_cls - c_dt_gho) < 0 else float(1.0 - p_cg_2s / 2.0)

    obs_ft_m = float(np.mean(ft_music_deltas)) if ft_music_deltas else 0.0
    obs_ft_g = float(np.mean(ft_ghost_deltas)) if ft_ghost_deltas else 0.0
    p_ft_jitter = perm_p_less(obs_ft_m, ft_music_jitter / max(1, len(ft_music_deltas))) if ft_music_deltas else 1.0
    _, p_ft_vs_ghost = stats.mannwhitneyu(ft_music_deltas, ft_ghost_deltas, alternative="less") if (ft_music_deltas and ft_ghost_deltas) else (0.0, 1.0)

    q58a_holm = holm_adjust([p_cech_dt_iaaft, p_cech_dt_jitter, p_cw_less])
    q58a_subj_neg = int(sum(1 for s in SUBJECTS if subj_records[s]["delta_cech_dt_mean"] < 0.0))
    q58a_pass = bool(obs_cech_dt < 0.0 and all(p < 0.05 for p in q58a_holm[:2]) and q58a_subj_neg >= 4)

    arm_q58a = {
        "arm_id": "EXP-Q58a",
        "codename": "Continuum-Music-Cech-Collapse",
        "n_subjects": len(SUBJECTS),
        "n_boundaries": n_bound_total,
        "exact_q16_acalc_parity_max_err": clean_float(exact_cech_max_err),
        "primary_delta_cech_1_8hz": {
            "mean": clean_float(obs_cech_dt),
            "cohens_d_boundaries": cohens_d_1samp(np.array(all_cech_dt)),
            "null_iaaft_mean": clean_float(float(np.mean(null_cech_dt_iaaft))),
            "p_iaaft": clean_float(p_cech_dt_iaaft),
            "null_jitter_mean": clean_float(float(np.mean(null_cech_dt_jitter))),
            "p_jitter": clean_float(p_cech_dt_jitter),
            "p_holm_iaaft_jitter_washout": [clean_float(x) for x in q58a_holm],
            "subject_consistency_neg": f"{q58a_subj_neg}/{len(SUBJECTS)}",
            "fcz_montage_check_mean": clean_float(float(np.mean(all_cech_dt_fcz))),
        },
        "secondary_delta_cech_8_24hz": {
            "mean": clean_float(obs_cech_ab),
            "cohens_d_boundaries": cohens_d_1samp(np.array(all_cech_ab)),
            "p_iaaft": clean_float(p_cech_ab_iaaft),
            "p_jitter": clean_float(p_cech_ab_jitter),
        },
        "condition_cech_1_8hz": {
            "classical_mean": clean_float(float(np.mean(c_dt_cls))),
            "washout_mean": clean_float(float(np.mean(c_dt_wsh))),
            "ft_ghost_mean": clean_float(float(np.mean(c_dt_gho))),
            "d_classical_minus_washout": cohens_d_paired(c_dt_cls, c_dt_wsh),
            "p_classical_lt_washout": clean_float(p_cw_less),
            "p_classical_vs_washout_2sided": clean_float(float(p_cw_2s)),
            "d_classical_minus_ghost": cohens_d_paired(c_dt_cls, c_dt_gho),
            "p_classical_lt_ghost": clean_float(p_cg_less),
            "p_classical_vs_ghost_2sided": clean_float(float(p_cg_2s)),
            "subj_classical_lt_washout": f"{int(np.sum(c_dt_cls < c_dt_wsh))}/{len(SUBJECTS)}",
            "subj_classical_lt_ghost": f"{int(np.sum(c_dt_cls < c_dt_gho))}/{len(SUBJECTS)}",
            "sub01_genMusic_control": sub01_gen_control,
        },
        "feeltrace_click_cech_1_8hz": {
            "n_music_clicks": len(ft_music_deltas),
            "n_ghost_clicks": len(ft_ghost_deltas),
            "music_click_delta_mean": clean_float(obs_ft_m),
            "ghost_click_delta_mean": clean_float(obs_ft_g),
            "p_music_click_vs_jitter": clean_float(p_ft_jitter),
            "p_music_click_lt_ghost": clean_float(float(p_ft_vs_ghost)),
        },
        "verdict": "PROMOTE_TO_STAGE2" if q58a_pass else "KILL_FALSIFIED",
    }

    # --- ARM 2: EXP-Q58b ---
    obs_trf_r = float(np.mean(trf_r_obs))
    null_trf_r = trf_r_null / max(1, len(trf_r_obs))
    p_trf_pos = perm_p_greater(obs_trf_r, null_trf_r)

    obs_schur = float(np.mean(schur_deltas))
    obs_schur_match = float(np.mean(schur_match_diffs))
    null_schur = schur_circ / max(1, n_bound_total)
    p_schur_circ = perm_p_greater(obs_schur, null_schur)
    _, p_schur_match_2s = stats.ttest_1samp(schur_match_diffs, 0.0)
    p_schur_match_gt = float(p_schur_match_2s / 2.0) if obs_schur_match > 0 else float(1.0 - p_schur_match_2s / 2.0)

    obs_dark = float(np.mean(dark_deltas))
    obs_dark_match = float(np.mean(dark_match_diffs))
    null_dark = dark_circ / max(1, n_bound_total)
    p_dark_circ = perm_p_greater(obs_dark, null_dark)
    _, p_dark_match_2s = stats.ttest_1samp(dark_match_diffs, 0.0)
    p_dark_match_gt = float(p_dark_match_2s / 2.0) if obs_dark_match > 0 else float(1.0 - p_dark_match_2s / 2.0)

    obs_pac_g_res = float(np.mean(pac_g_res))
    obs_pac_g_tens = float(np.mean(pac_g_tens))
    obs_pac_g_match = float(np.mean(pac_g_match))
    null_pac_g = pac_g_circ / max(1, n_bound_total)
    p_pac_g_circ = perm_p_greater(obs_pac_g_res, null_pac_g)
    pac_g_vs_m = np.array(pac_g_res) - np.array(pac_g_match)
    _, p_pac_g_m_2s = stats.ttest_1samp(pac_g_vs_m, 0.0)
    p_pac_g_match_gt = float(p_pac_g_m_2s / 2.0) if np.mean(pac_g_vs_m) > 0 else float(1.0 - p_pac_g_m_2s / 2.0)

    obs_pac_b_res = float(np.mean(pac_b_res))
    obs_pac_b_tens = float(np.mean(pac_b_tens))
    obs_pac_b_match = float(np.mean(pac_b_match))
    null_pac_b = pac_b_circ / max(1, n_bound_total)
    p_pac_b_circ = perm_p_greater(obs_pac_b_res, null_pac_b)
    pac_b_vs_m = np.array(pac_b_res) - np.array(pac_b_match)
    _, p_pac_b_m_2s = stats.ttest_1samp(pac_b_vs_m, 0.0)
    p_pac_b_match_gt = float(p_pac_b_m_2s / 2.0) if np.mean(pac_b_vs_m) > 0 else float(1.0 - p_pac_b_m_2s / 2.0)

    krein_indef_frac = float(np.mean([1.0 if (k[0] > 0 and k[2] > 0) else 0.0 for k in krein_inertias]))
    psd_neg_zero_all = all(k[2] == 0 for k in psd_coherence_inertias)

    q58b_holm = holm_adjust([p_pac_g_circ, p_pac_g_match_gt, p_dark_circ, p_dark_match_gt])
    q58b_pass = bool(all(p < 0.05 for p in q58b_holm))

    arm_q58b = {
        "arm_id": "EXP-Q58b",
        "codename": "Cave-Music-Derivative-Gobs",
        "n_subjects": len(SUBJECTS),
        "n_boundaries": n_bound_total,
        "positive_control_loto_trf": {
            "mean_r": clean_float(obs_trf_r),
            "null_circ_mean_r": clean_float(float(np.mean(null_trf_r))),
            "p_circ_gt": clean_float(p_trf_pos),
            "subj_pos_r": f"{int(sum(1 for s in SUBJECTS if subj_records[s]['trf_r_mean'] > 0))}/{len(SUBJECTS)}",
        },
        "schur_pushforward_op01": {
            "delta_schur_frac_res_minus_tens": clean_float(obs_schur),
            "cohens_d": cohens_d_1samp(np.array(schur_deltas)),
            "p_circ_gt": clean_float(p_schur_circ),
            "res_minus_acoustic_matched": clean_float(obs_schur_match),
            "p_matched_gt": clean_float(p_schur_match_gt),
            "subj_pos": f"{int(sum(1 for s in SUBJECTS if subj_records[s]['delta_schur_frac_mean'] > 0))}/{len(SUBJECTS)}",
        },
        "dark_mode_shadow_op02": {
            "delta_dark_rel_res_minus_tens": clean_float(obs_dark),
            "cohens_d": cohens_d_1samp(np.array(dark_deltas)),
            "p_circ_gt": clean_float(p_dark_circ),
            "res_minus_acoustic_matched": clean_float(obs_dark_match),
            "p_matched_gt": clean_float(p_dark_match_gt),
            "subj_pos": f"{int(sum(1 for s in SUBJECTS if subj_records[s]['delta_dark_rel_mean'] > 0))}/{len(SUBJECTS)}",
            "exact_acalc_checks": exact_gobs_checks,
        },
        "krein_inertia_op06_and_gate5": {
            "n_boundary_shifts": len(krein_inertias),
            "indefinite_n_pos_and_n_neg_frac": clean_float(krein_indef_frac),
            "sample_inertias_first5": [list(k) for k in krein_inertias[:5]],
            "psd_coherence_all_n_neg_eq_0": psd_neg_zero_all,
            "gate5_sylvester_non_congruent_verified": bool(psd_neg_zero_all and krein_indef_frac > 0.9),
        },
        "primary_pac_1_8_to_30_60hz_resid": {
            "mi_res_mean": clean_float(obs_pac_g_res),
            "mi_tens_mean": clean_float(obs_pac_g_tens),
            "mi_acoustic_matched_mean": clean_float(obs_pac_g_match),
            "null_circ_mean": clean_float(float(np.mean(null_pac_g))),
            "p_circ_gt": clean_float(p_pac_g_circ),
            "p_vs_acoustic_matched_gt": clean_float(p_pac_g_match_gt),
            "d_res_minus_matched": cohens_d_1samp(pac_g_vs_m),
            "hardware_40hz_rolloff_mean_gamma45_to_theta_ratio": clean_float(
                float(np.mean([subj_records[s]["psd_diag"]["gamma45_to_theta_ratio"] for s in SUBJECTS]))
            ),
        },
        "diagnostic_pac_1_8_to_12_30hz_beta_resid": {
            "mi_res_mean": clean_float(obs_pac_b_res),
            "mi_tens_mean": clean_float(obs_pac_b_tens),
            "mi_acoustic_matched_mean": clean_float(obs_pac_b_match),
            "null_circ_mean": clean_float(float(np.mean(null_pac_b))),
            "p_circ_gt": clean_float(p_pac_b_circ),
            "p_vs_acoustic_matched_gt": clean_float(p_pac_b_match_gt),
            "d_res_minus_matched": cohens_d_1samp(pac_b_vs_m),
        },
        "p_holm_primary_gate": [clean_float(x) for x in q58b_holm],
        "verdict": "PROMOTE_TO_STAGE2" if q58b_pass else "KILL_FALSIFIED",
    }

    # --- ARM 3: EXP-Q58c ---
    phi_ibi_cls_arr = np.array([subj_records[s]["ecg"]["phi_ibi_classical_matched"] for s in SUBJECTS])
    phi_ibi_wsh_arr = np.array([subj_records[s]["ecg"]["phi_ibi_washout_matched"] for s in SUBJECTS])
    phi_ibi_gho_arr = np.array([subj_records[s]["ecg"]["phi_ibi_ghost_matched"] for s in SUBJECTS])
    phi_ibi_iaaft_ps = [subj_records[s]["ecg"]["phi_ibi_iaaft_p"] for s in SUBJECTS]

    phi_wav_cls_arr = np.array([subj_records[s]["ecg"]["phi_wave50_classical"] for s in SUBJECTS])
    phi_wav_wsh_arr = np.array([subj_records[s]["ecg"]["phi_wave50_washout"] for s in SUBJECTS])
    phi_wav_gho_arr = np.array([subj_records[s]["ecg"]["phi_wave50_ghost"] for s in SUBJECTS])
    phi_wav_iaaft_ps = [subj_records[s]["ecg"]["phi_wave50_iaaft_p"] for s in SUBJECTS]

    phi_eeg_cls_arr = np.array([subj_records[s]["ecg"]["phi_eeg32_classical"] for s in SUBJECTS])
    phi_eeg_wsh_arr = np.array([subj_records[s]["ecg"]["phi_eeg32_washout"] for s in SUBJECTS])

    _, p_ibi_cw = stats.ttest_rel(phi_ibi_cls_arr, phi_ibi_wsh_arr)
    _, p_ibi_cg = stats.ttest_rel(phi_ibi_cls_arr, phi_ibi_gho_arr)
    _, p_wav_cw = stats.ttest_rel(phi_wav_cls_arr, phi_wav_wsh_arr)
    _, p_wav_cg = stats.ttest_rel(phi_wav_cls_arr, phi_wav_gho_arr)
    _, p_eeg_cw = stats.ttest_rel(phi_eeg_cls_arr, phi_eeg_wsh_arr)

    _, p_fisher_ibi_iaaft = stats.combine_pvalues(phi_ibi_iaaft_ps, method="fisher")
    _, p_fisher_wav_iaaft = stats.combine_pvalues(phi_wav_iaaft_ps, method="fisher")

    obs_ca_r = float(np.mean(ecg_r_corr)) if ecg_r_corr else 0.0
    null_ca_r = ecg_r_null / max(1, len(ecg_r_corr))
    p_ca_2s = float((1 + np.sum(np.abs(null_ca_r) >= abs(obs_ca_r))) / (N_PERM + 1))

    obs_b_ibi = float(np.mean(ecg_b_ibi)) if ecg_b_ibi else 0.0
    null_b_ibi = ecg_b_ibi_null / max(1, len(ecg_b_ibi))
    p_b_ibi_2s = float((1 + np.sum(np.abs(null_b_ibi) >= abs(obs_b_ibi))) / (N_PERM + 1))

    q58c_music_holm = holm_adjust([float(p_ibi_cw), float(p_wav_cw), p_ca_2s, p_b_ibi_2s])
    q58c_music_specific_pass = any(p < 0.05 for p in q58c_music_holm)
    q58c_baseline_irrev_pass = bool(float(p_fisher_wav_iaaft) < 0.01 and all(p < 0.05 for p in phi_wav_iaaft_ps))

    arm_q58c = {
        "arm_id": "EXP-Q58c",
        "codename": "IbnSina-ECG-Pulse-PhiAsym",
        "n_subjects": len(SUBJECTS),
        "ecg_rr_tachogram_phi_asym": {
            "classical_matched_mean": clean_float(float(np.mean(phi_ibi_cls_arr))),
            "washout_matched_mean": clean_float(float(np.mean(phi_ibi_wsh_arr))),
            "ft_ghost_matched_mean": clean_float(float(np.mean(phi_ibi_gho_arr))),
            "d_classical_minus_washout": cohens_d_paired(phi_ibi_cls_arr, phi_ibi_wsh_arr),
            "p_classical_vs_washout_2sided": clean_float(float(p_ibi_cw)),
            "d_classical_minus_ghost": cohens_d_paired(phi_ibi_cls_arr, phi_ibi_gho_arr),
            "p_classical_vs_ghost_2sided": clean_float(float(p_ibi_cg)),
            "subj_classical_gt_washout": f"{int(np.sum(phi_ibi_cls_arr > phi_ibi_wsh_arr))}/{len(SUBJECTS)}",
            "iaaft_fisher_p": clean_float(float(p_fisher_ibi_iaaft)),
            "iaaft_subj_p_lt_005": f"{int(sum(1 for p in phi_ibi_iaaft_ps if p < 0.05))}/{len(SUBJECTS)}",
        },
        "ecg_pulse_waveform_50hz_phi_asym": {
            "classical_mean": clean_float(float(np.mean(phi_wav_cls_arr))),
            "washout_mean": clean_float(float(np.mean(phi_wav_wsh_arr))),
            "ft_ghost_mean": clean_float(float(np.mean(phi_wav_gho_arr))),
            "d_classical_minus_washout": cohens_d_paired(phi_wav_cls_arr, phi_wav_wsh_arr),
            "p_classical_vs_washout_2sided": clean_float(float(p_wav_cw)),
            "d_classical_minus_ghost": cohens_d_paired(phi_wav_cls_arr, phi_wav_gho_arr),
            "p_classical_vs_ghost_2sided": clean_float(float(p_wav_cg)),
            "subj_classical_gt_washout": f"{int(np.sum(phi_wav_cls_arr > phi_wav_wsh_arr))}/{len(SUBJECTS)}",
            "iaaft_fisher_p": clean_float(float(p_fisher_wav_iaaft)),
            "iaaft_subj_p_lt_005": f"{int(sum(1 for p in phi_wav_iaaft_ps if p < 0.05))}/{len(SUBJECTS)}",
            "baseline_cardiac_pulse_irreversibility_verified": q58c_baseline_irrev_pass,
        },
        "cardiac_acoustic_coupling": {
            "n_trials": len(ecg_r_corr),
            "mean_r_ibi_vs_log_env": clean_float(obs_ca_r),
            "null_circ_mean_r": clean_float(float(np.mean(null_ca_r))),
            "p_circ_2sided": clean_float(p_ca_2s),
            "n_boundaries": len(ecg_b_ibi),
            "boundary_delta_ibi_sec": clean_float(obs_b_ibi),
            "p_boundary_ibi_vs_jitter_2sided": clean_float(p_b_ibi_2s),
        },
        "cortical_eeg_phi_asym_context": {
            "classical_mean": clean_float(float(np.mean(phi_eeg_cls_arr))),
            "washout_mean": clean_float(float(np.mean(phi_eeg_wsh_arr))),
            "p_classical_vs_washout_2sided": clean_float(float(p_eeg_cw)),
        },
        "p_holm_music_specific_tests": [clean_float(x) for x in q58c_music_holm],
        "verdict": "PROMOTE_TO_STAGE2" if q58c_music_specific_pass else "KILL_FALSIFIED",
    }

    elapsed = time.time() - t_start
    verdict_obj = {
        "schema": "aletheia.stage1_kill_gate_verdict.v1",
        "track_id": "TRACK-S169",
        "prereg_id": "PREREG-W22-MOZART-NEURO-DERIVATIVE",
        "dataset_id": "OpenNeuro:ds002725",
        "dataset_version": "1.0.0",
        "dataset_doi": "10.18112/openneuro.ds002725.v1.0.0",
        "manifest_file": "stage1_data_manifest.json",
        "manifest_sha256": manifest_sha,
        "manifest_file_count": manifest["file_count"],
        "manifest_total_mb": manifest["total_mb"],
        "seed": SEED,
        "n_permutations": N_PERM,
        "cpu_only": True,
        "wall_clock_sec": round(elapsed, 2),
        "arms": {
            "EXP-Q58a": arm_q58a,
            "EXP-Q58b": arm_q58b,
            "EXP-Q58c": arm_q58c,
        },
        "overall_stage1_summary": {
            "EXP-Q58a": arm_q58a["verdict"],
            "EXP-Q58b": arm_q58b["verdict"],
            "EXP-Q58c": arm_q58c["verdict"],
        },
        "per_subject": subj_records,
    }

    verdict_path = out_dir / "STAGE1_VERDICT.json"
    verdict_path.write_text(
        json.dumps(verdict_obj, indent=2, allow_nan=False) + "\n",
        encoding="utf-8",
    )
    print(f"\nSTAGE-1 COMPLETE in {elapsed:.1f}s -> {verdict_path.name}", flush=True)
    print("VERDICTS:", json.dumps(verdict_obj["overall_stage1_summary"]), flush=True)


if __name__ == "__main__":
    main()
