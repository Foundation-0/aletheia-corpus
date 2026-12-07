#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""EXP-PC-WSC-SEQ Real-Model Depth Cascade on HuggingFaceTB/SmolLM2-360M (Offline CPU).

Must be executed under K-06 host_resource_guard.py lock serialization with
CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 (local_files_only=True, peak RSS < 2.5 GiB).

Uses O(1)-depth lockstep activation streaming + native bfloat16 model storage
(with float32 exact linear algebra during layer compilation) and chunked logit
evaluation to keep peak RSS strictly < 2.5 GiB across all 24 contiguous layers.

Compares S0 (Base BF16/FP32), S1 (Naive Sequential Edit + Unweighted RTN),
S2 (PC-WSC-Static: parallel single-layer base calibration + Had.16.3 + ActGram-EF + Feistel),
S3 (PC-WSC-Seq: layer-by-layer compiled-activation recalibration + ridge drift absorption),
and S3_overfit (under-regularized small-N_cal OVERFIT_OBSTRUCTION probe)
across 24 contiguous transformer blocks (layers 0..23: self_attn.o_proj + mlp.down_proj)
at strictly identical effective_bpw (counting every bit, 0 uncounted metadata bits),
with strictly a-priori calibration-only depth certificates (ZERO eval back-fitting).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import gc
import hashlib
import math
import os
from pathlib import Path
import resource
import struct
import sys
import time
from typing import Any

os.environ.setdefault("HF_HUB_OFFLINE", "1")
os.environ.setdefault("TRANSFORMERS_OFFLINE", "1")
os.environ.setdefault("TOKENIZERS_PARALLELISM", "false")
os.environ.setdefault("HF_HUB_DISABLE_PROGRESS_BARS", "1")

import numpy as np
import torch
import torch.nn.functional as F
from transformers import AutoModelForCausalLM, AutoTokenizer
from transformers.utils import logging as hf_logging

hf_logging.set_verbosity_error()
hf_logging.disable_progress_bar()

_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

from pcwsc_seq_oracle import (
    HASH_AVALANCHE_MULTIPLIER,
    HASH_INCREMENT,
    HASH_MULTIPLIER,
    MASK16,
    MASK32,
    build_had163_int,
    canonical_json_bytes,
    exact_effective_bpw,
    format_q,
    full_feistel_hash,
    q_verify_depth_certificate,
    require,
)

MODEL_ID = "HuggingFaceTB/SmolLM2-360M"
BENT4_MASK = 0x7888
MIRAIS_STD = math.sqrt(369.25)
DEFAULT_NUM_LAYERS = 24
DEFAULT_T_BITS = 6  # 3-bit MiraiS Feistel trellis (6 bits per 2 weights)
DEFAULT_MAX_SEQ_LEN = 64
SUBSPACE_RANK = 32
PEAK_RSS_LIMIT_MIB = 2560.0
EVAL_CHUNK_SIZE = 4

# ---------------------------------------------------------------------------
# Strictly Disjoint Calibration, Held-Out ID, Held-Out OOD, and Target Corpora
# ---------------------------------------------------------------------------

CAL_TEXTS: tuple[str, ...] = (
    "In atmospheric physics, radiative transfer describes how solar photons propagate through stratified layers of nitrogen, oxygen, water vapor, and suspended mineral aerosols before warming the planetary surface.",
    "Modern digital signal processing relies on orthogonal transforms such as the discrete cosine transform and Walsh-Hadamard transform to concentrate spectral energy into a compact set of coefficients.",
    "Marine biologists studying hydrothermal vents along mid-ocean ridges discovered chemosynthetic ecosystems where specialized bacteria oxidize hydrogen sulfide to fix inorganic carbon without sunlight.",
    "The construction of suspension bridges requires careful balancing of tensile forces in the main steel cables against compressive loads carried down through reinforced concrete towers into bedrock foundations.",
    "During the nineteenth century, advances in precision glassmaking enabled astronomers to grind achromatic objective lenses that dramatically reduced chromatic aberration in refracting telescopes.",
    "Soil microbiology plays a decisive role in agricultural resilience because mycorrhizal fungi extend microscopic hyphal networks that exchange phosphorus and trace minerals for plant-synthesized sugars.",
    "In classical thermodynamics, the Carnot cycle establishes the upper bound on thermal efficiency achievable by any reversible heat engine operating between two reservoirs at distinct absolute temperatures.",
    "Acoustic engineers design concert halls by modeling early lateral reflections, reverberation decay times, and diffusive wall geometries so orchestral instruments project clearly to every seat.",
    "Geologists reconstruct ancient climate fluctuations by extracting ice cores from polar sheets and measuring trapped greenhouse gas concentrations alongside oxygen isotope ratios across millennia.",
    "Operating system kernels coordinate virtual memory translation through multi-level page tables cached inside hardware translation lookaside buffers to minimize address resolution latency.",
    "Photovoltaic cells convert incident sunlight into electrical current when photons exceeding the semiconductor bandgap excite electrons from the valence band across a p-n junction depletion zone.",
    "Historical cartographers improved maritime navigation once marine chronometers kept accurate longitude time at sea despite severe temperature swings, humidity, and rolling ship decks.",
    "Catalytic converters reduce automotive exhaust pollutants by passing hot combustion gases over porous ceramic honeycombs coated with finely dispersed platinum, palladium, and rhodium nanoparticles.",
    "In developmental biology, morphogen concentration gradients establish spatial coordinate systems across embryonic tissues so identical progenitor cells differentiate into specialized anatomical structures.",
    "Structural metallurgists heat-treat carbon steels through controlled austenitizing, rapid quenching, and tempering stages to tailor martensitic microstructure for optimal toughness and wear resistance.",
    "Radio interferometry links widely separated parabolic antennas into a synchronized virtual aperture capable of resolving faint millimeter-wave emissions from distant active galactic nuclei.",
    "Freshwater wetlands mitigate downstream flooding by acting as permeable hydrological sponges that absorb peak storm runoff, trap suspended sediments, and slowly recharge subterranean aquifers.",
    "Cryptographic hash functions are engineered to satisfy preimage resistance, second-preimage resistance, and collision resistance so altering even a single input bit scrambles the entire output digest.",
    "Volcanologists monitor restless calderas by combining broadband seismic arrays, continuous satellite radar interferometry, and real-time sulfur dioxide plume spectroscopy to detect magma ascent.",
    "In control theory, proportional-integral-derivative feedback loops stabilize industrial actuators by simultaneously countering instantaneous error, eliminating steady-state offset, and damping rapid oscillation.",
    "Botanists classifying alpine flora observe that high-altitude cushion plants adopt compact dome architectures to retain daytime solar warmth and shelter delicate buds from desiccating mountain winds.",
    "Electromagnetic induction allows power transformers to step alternating voltages up for low-loss long-distance transmission lines and step them back down safely for neighborhood distribution grids.",
    "Archaeological stratigraphy interprets layered occupational deposits by recording artifact contexts, radiocarbon dates from charred organic remains, and soil chemistry transitions across excavation trenches.",
    "Neuroscientists investigating auditory localization have mapped brainstem circuits that detect microsecond interaural time differences to compute the horizontal direction of incoming sound waves.",
)

EVAL_ID_TEXTS: tuple[str, ...] = (
    "Glaciologists tracking Antarctic ice shelves use airborne ice-penetrating radar to map basal melt channels carved by relatively warm circumpolar deep water intruding beneath floating glacier tongues.",
    "Chemical engineers optimize fractional distillation columns by balancing reflux ratios, tray spacing, and reboiler heat duty so hydrocarbon mixtures separate cleanly according to boiling point volatility.",
    "Ornithologists analyzing seasonal bird migration have found that nocturnal songbirds integrate geomagnetic inclination angles with celestial rotation cues around the pole star during long transcontinental flights.",
    "In solid-state physics, superconducting magnets maintain persistent electrical currents with virtually zero ohmic dissipation when niobium-titanium alloy coils are cooled below their critical transition temperature.",
    "Urban hydrologists replace impervious asphalt alleys with permeable interlocking pavers and bioswales so intense cloudbursts infiltrate urban soils rather than overwhelming combined stormwater sewers.",
    "Optical fiber networks transmit terabits per second across ocean basins by multiplexing dozens of distinct infrared laser wavelengths through ultra-pure silica cores with erbium-doped optical amplifiers.",
    "Paleontologists examining fossilized trackways estimate the stride lengths and hip heights of extinct theropods to infer whether bipedal dinosaurs were walking casually or sprinting across muddy floodplains.",
    "Microfluidic lab-on-a-chip devices manipulate nanoliter reagent droplets through etched glass capillaries using laminar flow regimes where molecular diffusion dominates over turbulent mixing.",
    "Seismologists deduce the internal layered structure of Earth by timing how compressional P-waves and transverse S-waves refract, reflect, or vanish at the liquid outer core boundary.",
    "Materials scientists developing lithium iron phosphate cathodes focus on olivine crystal lattice stability to extend battery cycle life and suppress thermal runaway under rapid fast-charging protocols.",
    "In numerical linear algebra, Householder reflections provide backward-stable orthogonal transformations for QR factorization without suffering the orthogonality loss observed in classical Gram-Schmidt.",
    "Forest ecologists measuring post-wildfire succession document how serotinous pine cones open only after intense radiant heat melts their resin seals, releasing seeds onto nutrient-rich ash beds.",
)

EVAL_OOD_TEXTS: tuple[str, ...] = (
    "def merge_intervals(spans: list[tuple[int, int]]) -> list[tuple[int, int]]:\n    if not spans:\n        return []\n    ordered = sorted(spans, key=lambda pair: (pair[0], pair[1]))\n    merged = [ordered[0]]\n    for lo, hi in ordered[1:]:\n        prev_lo, prev_hi = merged[-1]\n        if lo <= prev_hi:\n            merged[-1] = (prev_lo, max(prev_hi, hi))\n        else:\n            merged.append((lo, hi))\n    return merged",
    "{\"service\": \"ledger-sync\", \"epoch\": 48291, \"status\": \"DEGRADED\", \"nodes\": [{\"id\": \"eu-west-3a\", \"lag_ms\": 148, \"quorum\": true}, {\"id\": \"ap-south-1b\", \"lag_ms\": 912, \"quorum\": false}], \"retry_backoff_ms\": [250, 500, 1000, 2000]}",
    "SELECT region_code, COUNT(*) AS active_orders, SUM(net_cents) / 100.0 AS revenue_usd FROM warehouse_orders WHERE shipped_at >= '2025-01-01' AND cancelled_flag = 0 GROUP BY region_code HAVING COUNT(*) > 50 ORDER BY revenue_usd DESC;",
    "Whenas the northern gale hath stripped the orchard boughs of every crimson leaf, the watchman trims his tallow lantern atop the stone parapet and listens for the distant harbor bell across the frozen marsh.",
    "2026-04-17T03:14:22.881Z WARN  [raft.election] term=719 candidate=node-04 vote_denied_by=node-02 reason=log_index_stale last_log_idx=884102 peer_idx=884119 elapsed_us=4120 action=step_down",
    "Theorem 4.2 (Telescopic Contraction). Let (X, d) be a complete metric space and T_k : X -> X satisfy d(T_k(x), T_k(y)) <= L_k d(x, y) + eps_k for all k = 1, ..., N. Then d(x_N, y_N) <= d(x_0, y_0) prod L_k + sum eps_k prod_{j>k} L_j.",
    "CFLAGS = -O2 -Wall -Wextra -Werror -std=c11 -pedantic-errors\nLDFLAGS = -lm\nall: bin/trellis_kernel\nbin/trellis_kernel: src/trellis.c include/trellis.h\n\t$(CC) $(CFLAGS) -Iinclude src/trellis.c -o $@ $(LDFLAGS)",
    "Invoice #INV-90482 | Date: 14-Nov-2025 | Buyer: Meridian Foundry Ltd. | Line 1: 42x Titanium Hex Bolt M12 @ $3.45 = $144.90 | Line 2: 18x PTFE Gasket 40mm @ $1.80 = $32.40 | Subtotal: $177.30 | Tax (8%): $14.18 | Total Due: $191.48.",
)

TARGET_TEXTS: tuple[str, ...] = (
    "Recipe instructions for sourdough hearth bread: whisk active levain into lukewarm water, fold unbleached bread flour with sea salt, perform four coil folds every thirty minutes, proof overnight in a chilled banneton, and bake inside a preheated Dutch oven.",
    "Chess endgame strategy: when advancing a passed rook pawn against a lone defending king, shoulder the opposing monarch away from the promotion square while preserving opposition along the sixth rank.",
    "Classical violin maintenance: wipe pine rosin dust from the spruce belly and ebony fingerboard with a dry microfiber cloth after each rehearsal, loosen bow horsehair tension before storing, and monitor case hygrometer readings.",
    "Origami paper crane folding: begin with a square sheet colored side down, crease both diagonals and midlines to collapse into a preliminary square base, execute two petal folds to form the bird base, then reverse-fold neck and tail.",
)


def read_vm_hwm_mib() -> float:
    try:
        with open("/proc/self/status", "r", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("VmHWM:"):
                    parts = line.split()
                    val = int(parts[1]) / 1024.0
                    if val > 0.0:
                        return val
    except OSError:
        pass
    ru_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return float(ru_kb) / 1024.0


def _clean_float(val: float, digits: int = 6) -> float:
    require(math.isfinite(val), "NONFINITE_FLOAT", f"Non-finite float: {val}")
    r = round(float(val), digits)
    return 0.0 if r == 0.0 else r


def _biased_weight_scalar(b: int) -> int:
    b0 = b & 3
    b1 = (b >> 2) & 3
    b2 = (b >> 4) & 3
    b3 = (b >> 6) & 3
    dither = (3 * (b & 15)) & 15
    return 8 * (b0 + b1 + b2 + b3) + dither


def _bf16_to_f32_scalar(bits16: int) -> float:
    return struct.unpack("<f", struct.pack("<I", (bits16 & MASK16) << 16))[0]


def _build_mirais_tables_torch() -> tuple[torch.Tensor, torch.Tensor]:
    inv_std = 1.0 / MIRAIS_STD
    byte_bf16 = np.empty(256, dtype=np.float32)
    for b in range(256):
        bw = _biased_weight_scalar(b)
        unpacked = _bf16_to_f32_scalar((bw & 0xFF) | 0x4300) - 128.0
        byte_bf16[b] = np.float32((unpacked - 55.5) * inv_std)
    states = np.arange(65536, dtype=np.uint64)
    h = (states * np.uint64(HASH_MULTIPLIER) + np.uint64(HASH_INCREMENT)) & np.uint64(MASK32)
    h = (h ^ (h >> np.uint64(16))) & np.uint64(MASK32)
    h = (h * np.uint64(HASH_AVALANCHE_MULTIPLIER)) & np.uint64(MASK32)
    f = (h ^ (h >> np.uint64(16))) & np.uint64(MASK16)
    lo = (f & np.uint64(0xFF)).astype(np.int64)
    hi = ((f >> np.uint64(8)) & np.uint64(0xFF)).astype(np.int64)
    for s_chk in (0, 17, 4096, 65535):
        require(int(f[s_chk]) == (full_feistel_hash(s_chk) & MASK16), "FEISTEL_CHK", "Table mismatch")
    return torch.from_numpy(byte_bf16[lo].copy()), torch.from_numpy(byte_bf16[hi].copy())


STATE_W0_T, STATE_W1_T = _build_mirais_tables_torch()
HAD163_T = torch.tensor(build_had163_int(), dtype=torch.float32) * 0.25
HAD163_TT = HAD163_T.t().contiguous()


def _det_signs_torch(k: int, seed: int) -> torch.Tensor:
    rng = np.random.default_rng(seed ^ 0x5A17B4)
    out = np.empty(k, dtype=np.float32)
    for blk in range(0, k, 16):
        flip = -1.0 if int(rng.integers(0, 2)) == 1 else 1.0
        shift = int(rng.integers(0, 16))
        for j in range(16):
            bit = (BENT4_MASK >> ((j + shift) & 15)) & 1
            out[blk + j] = np.float32((-1.0 if bit else 1.0) * flip)
    return torch.from_numpy(out)


def _det_sparse_edit(layer_idx: int, shape: tuple[int, int], wd_rms: float) -> torch.Tensor:
    """Deterministic on-the-fly sparse causal edit M_g * delta_W (O(1) RAM)."""
    rng = np.random.default_rng(777333 + layer_idx * 97)
    m_d, k_d = shape
    mask = (rng.random((m_d, k_d)) < 0.10).astype(np.float32)
    dw_raw = rng.standard_normal((m_d, k_d)).astype(np.float32) * (0.04 * wd_rms)
    return torch.from_numpy(mask * dw_raw)


def rot_had163_t(mat: torch.Tensor, signs: torch.Tensor) -> torch.Tensor:
    orig_shape = mat.shape
    k = orig_shape[-1]
    require(k % 16 == 0, "HAD_DIM", f"K={k} not multiple of 16")
    x = (mat * signs).reshape(-1, k // 16, 16)
    y = torch.matmul(x, HAD163_TT)
    return y.reshape(orig_shape)


def unrot_had163_t(mat: torch.Tensor, signs: torch.Tensor) -> torch.Tensor:
    orig_shape = mat.shape
    k = orig_shape[-1]
    require(k % 16 == 0, "HAD_DIM", f"K={k} not multiple of 16")
    y = mat.reshape(-1, k // 16, 16)
    x = torch.matmul(y, HAD163_T).reshape(orig_shape)
    return x * signs


def quantize_rtn_torch(w: torch.Tensor, bits: int = 3) -> torch.Tensor:
    """Unweighted per-row uniform RTN baseline (S1)."""
    n_levels = 1 << bits
    levels = torch.linspace(-(n_levels - 1) / 2.0, (n_levels - 1) / 2.0, n_levels, dtype=torch.float32)
    rms = torch.sqrt(torch.mean(w * w, dim=1, keepdim=True)).clamp_min(1e-12)
    step = rms * (1.15 if bits == 2 else 0.72)
    normed = w / step
    idx = torch.argmin(torch.abs(normed.unsqueeze(-1) - levels.view(1, 1, -1)), dim=-1)
    q_norm = levels[idx]
    num = torch.sum(w * q_norm, dim=1, keepdim=True)
    den = torch.sum(q_norm * q_norm, dim=1, keepdim=True).clamp_min(1e-18)
    return (num / den) * q_norm


def compute_actgram_u_inv_torch(
    x_rot: torch.Tensor, damp_frac: float = 0.05
) -> tuple[torch.Tensor, torch.Tensor]:
    """Compute H = X_rot^T X_rot / N + damp*I and upper-triangular U (U^T U = H^{-1})."""
    n_tok, k = x_rot.shape
    require(k % 16 == 0 and n_tok > 0, "ACTGRAM_SHAPE", f"Bad shape {tuple(x_rot.shape)}")
    h_reg = torch.matmul(x_rot.t(), x_rot) / float(n_tok)
    h_reg = 0.5 * (h_reg + h_reg.t())
    diag_mean = float(torch.trace(h_reg).item()) / float(k)
    damp = max(damp_frac * max(diag_mean, 1e-12), 1e-5)
    h_reg.diagonal().add_(damp)

    eye = torch.eye(k, dtype=torch.float32)
    l_h = torch.linalg.cholesky(h_reg)
    l_inv = torch.linalg.solve_triangular(l_h, eye, upper=False)
    del l_h
    h_inv = l_inv.t() @ l_inv
    del l_inv
    h_inv = 0.5 * (h_inv + h_inv.t())
    eps_inv = max(1e-6 * float(torch.trace(h_inv).item()) / float(k), 1e-8)
    h_inv.diagonal().add_(eps_inv)
    u_inv = torch.linalg.cholesky(h_inv).t().contiguous()
    del h_inv, eye
    return h_reg, u_inv


def quantize_linear_pcwsc_torch(
    w: torch.Tensor,
    x_cal: torch.Tensor,
    signs: torch.Tensor,
    t_bits: int = DEFAULT_T_BITS,
    damp_frac: float = 0.05,
) -> tuple[torch.Tensor, int, Fraction]:
    """Vectorized PC-WSC quantizer on PyTorch CPU:
    Had.16.3 + G_benign Block-16 ActGram-EF + MiraiS Feistel Trellis (zero extra bits).
    """
    m, k = w.shape
    require(k % 16 == 0, "QUANT_K", f"K={k} not multiple of 16")
    total_bits, eff_bpw = exact_effective_bpw(
        m, k, t_bits=t_bits, scale_bits_per_row=16, init_state_bits_per_row=16,
        mask_bits_total=0, sidechannel_bits_total=0,
    )

    w_rot = rot_had163_t(w, signs)
    x_rot = rot_had163_t(x_cal, signs)
    h_reg, u_inv = compute_actgram_u_inv_torch(x_rot, damp_frac=damp_frac)
    del x_rot

    init_grid = torch.arange(0, 65536, 256, dtype=torch.int64)
    init_w0 = STATE_W0_T[init_grid]
    init_w1 = STATE_W1_T[init_grid]
    branch = 1 << t_bits
    branch_u = torch.arange(branch, dtype=torch.int64).view(1, branch)
    rms = torch.sqrt(torch.mean(w_rot * w_rot, dim=1)).clamp_min(1e-12)
    n_blocks = k // 16
    row_arange = torch.arange(m, dtype=torch.int64)

    alpha = rms
    inv_a = 1.0 / alpha
    w_cur = w_rot.clone()
    q_norm_full = torch.zeros_like(w_rot)
    cur_states = torch.zeros(m, dtype=torch.int64)
    ef_block = 64 if (k >= 1024 and k % 64 == 0) else 16
    n_ef_blocks = k // ef_block

    prev_threads = torch.get_num_threads()
    torch.set_num_threads(2)
    try:
        for eblk in range(n_ef_blocks):
            eb0 = eblk * ef_block
            eb1 = eb0 + ef_block
            n_pairs = ef_block // 2
            blk_y = w_cur[:, eb0:eb1] * inv_a.unsqueeze(1)
            blk_q_norm = torch.empty((m, ef_block), dtype=torch.float32)

            for pair in range(n_pairs):
                ya = blk_y[:, 2 * pair]
                yb = blk_y[:, 2 * pair + 1]
                if eblk == 0 and pair == 0:
                    c0 = (ya.unsqueeze(1) - init_w0.unsqueeze(0)).square() + (yb.unsqueeze(1) - init_w1.unsqueeze(0)).square()
                    idx = torch.argmin(c0, dim=1)
                    cur_states = init_grid[idx]
                else:
                    cand_s = ((cur_states.unsqueeze(1) << t_bits) | branch_u) & MASK16
                    da = ya.unsqueeze(1) - STATE_W0_T[cand_s]
                    db = yb.unsqueeze(1) - STATE_W1_T[cand_s]
                    idx = torch.argmin(da.square() + db.square(), dim=1)
                    cur_states = cand_s[row_arange, idx]
                blk_q_norm[:, 2 * pair] = STATE_W0_T[cur_states]
                blk_q_norm[:, 2 * pair + 1] = STATE_W1_T[cur_states]

            q_norm_full[:, eb0:eb1] = blk_q_norm
            if eblk < n_ef_blocks - 1:
                blk_q = blk_q_norm * alpha.unsqueeze(1)
                err_blk = w_cur[:, eb0:eb1] - blk_q
                g_blk = torch.linalg.solve_triangular(u_inv[eb0:eb1, eb0:eb1], u_inv[eb0:eb1, eb1:], upper=True)
                w_cur[:, eb1:].sub_(torch.matmul(err_blk, g_blk))
    finally:
        torch.set_num_threads(prev_threads)

    del u_inv, w_cur
    qh = torch.matmul(q_norm_full, h_reg)
    opt_alpha = torch.sum(w_rot * qh, dim=1) / torch.sum(q_norm_full * qh, dim=1).clamp_min(1e-18)
    best_q_rot = q_norm_full * opt_alpha.unsqueeze(1)
    del h_reg, qh, q_norm_full, w_rot
    return unrot_had163_t(best_q_rot, signs), total_bits, eff_bpw


def compute_nullspace_edit_torch(
    delta_w: torch.Tensor, x_benign: torch.Tensor, rank: int = SUBSPACE_RANK
) -> torch.Tensor:
    """Right-nullspace project sparse delta_w onto orthogonal complement of top-rank
    subspace of x_benign (shape N_tokens x K).
    """
    n_tok, k = x_benign.shape
    r = min(rank, k - 1, n_tok - 1)
    if n_tok <= k:
        gram_n = torch.matmul(x_benign, x_benign.t())
        gram_n = 0.5 * (gram_n + gram_n.t())
        _, evecs = torch.linalg.eigh(gram_n)
        top_u = evecs[:, -r:]
        v_raw = torch.matmul(top_u.t(), x_benign)
        q_orth, _ = torch.linalg.qr(v_raw.t(), mode="reduced")
        v_r = q_orth.t()
    else:
        gram_k = torch.matmul(x_benign.t(), x_benign)
        gram_k = 0.5 * (gram_k + gram_k.t())
        _, evecs = torch.linalg.eigh(gram_k)
        v_r = evecs[:, -r:].t()
    proj = torch.matmul(torch.matmul(delta_w, v_r.t()), v_r)
    return delta_w - proj


def compute_ridge_absorption_torch(
    r_def: torch.Tensor,
    x_tilde: torch.Tensor,
    ridge_frac: float,
    alpha_abs: float,
    max_norm_frac: float = 0.25,
    base_norm: float = 1.0,
) -> torch.Tensor:
    """Compute ridge-damped drift absorption DeltaW_abs (M x K) via dual/primal solve."""
    n_tok, k = x_tilde.shape
    tr_mean = float(torch.sum(x_tilde * x_tilde).item()) / float(n_tok * k)
    mu = max(ridge_frac * max(tr_mean, 1e-12), 1e-6)
    if n_tok < k:
        k_mat = torch.matmul(x_tilde, x_tilde.t())
        k_mat = 0.5 * (k_mat + k_mat.t())
        k_mat.diagonal().add_(float(n_tok) * mu)
        dual = torch.linalg.solve(k_mat, r_def)
        sol = torch.matmul(x_tilde.t(), dual)
    else:
        gram = torch.matmul(x_tilde.t(), x_tilde) / float(n_tok)
        gram = 0.5 * (gram + gram.t())
        gram.diagonal().add_(mu)
        rhs = torch.matmul(x_tilde.t(), r_def) / float(n_tok)
        sol = torch.linalg.solve(gram, rhs)
    dw = alpha_abs * sol.t()
    if max_norm_frac > 0.0 and base_norm > 0.0:
        dw_norm = float(torch.linalg.norm(dw).item())
        cap = max_norm_frac * base_norm
        if dw_norm > cap and dw_norm > 1e-12:
            dw = dw * (cap / dw_norm)
    return dw


def tokenize_batch(
    tokenizer: Any, texts: tuple[str, ...], max_len: int
) -> tuple[torch.Tensor, torch.Tensor]:
    enc = tokenizer(
        list(texts),
        return_tensors="pt",
        padding=True,
        truncation=True,
        max_length=max_len,
    )
    return enc["input_ids"], enc["attention_mask"]


@torch.no_grad()
def run_chunked_model_eval(
    model: Any,
    input_ids: torch.Tensor,
    attention_mask: torch.Tensor,
    num_layers: int,
    ref_hidden_bf16: list[list[torch.Tensor]] | None = None,
    ref_logp_f16: list[torch.Tensor] | None = None,
    save_refs: bool = False,
) -> dict[str, Any]:
    """Chunked low-RAM evaluation of NLL/PPL, exact KL vs S0, and layer drift curves."""
    bsz = input_ids.shape[0]
    total_nll = 0.0
    total_kl = 0.0
    total_tokens = 0.0
    layer_diff_sq = [0.0] * num_layers
    layer_ref_sq = [0.0] * num_layers
    total_hidden_elems = 0.0

    saved_h: list[list[torch.Tensor]] = []
    saved_logp: list[torch.Tensor] = []
    saved_last_h: list[torch.Tensor] = []

    for c_idx, start in enumerate(range(0, bsz, EVAL_CHUNK_SIZE)):
        end = min(start + EVAL_CHUNK_SIZE, bsz)
        ids_c = input_ids[start:end]
        msk_c = attention_mask[start:end]
        out = model(
            input_ids=ids_c,
            attention_mask=msk_c,
            output_hidden_states=True,
            use_cache=False,
        )
        logits_f32 = out.logits.to(torch.float32)
        shift_logits = logits_f32[:, :-1, :].contiguous()
        shift_labels = ids_c[:, 1:].contiguous()
        shift_mask = msk_c[:, 1:].contiguous().to(torch.float32)
        tok_nll = F.cross_entropy(
            shift_logits.view(-1, shift_logits.size(-1)),
            shift_labels.view(-1),
            reduction="none",
        ).view(shift_labels.shape)
        total_nll += float((tok_nll * shift_mask).sum().item())
        total_tokens += float(shift_mask.sum().item())

        log_p_cur = F.log_softmax(shift_logits, dim=-1)
        if save_refs:
            saved_logp.append(log_p_cur.to(torch.float16).cpu())
        elif ref_logp_f16 is not None:
            log_p_ref = ref_logp_f16[c_idx].to(torch.float32)
            p_ref = torch.exp(log_p_ref)
            tok_kl = torch.sum(p_ref * (log_p_ref - log_p_cur), dim=-1)
            total_kl += float((tok_kl * shift_mask).sum().item())
            del log_p_ref, p_ref, tok_kl

        hs = out.hidden_states[1 : num_layers + 1]
        mask_3d = msk_c.unsqueeze(-1).to(torch.float32)
        total_hidden_elems += float(mask_3d.sum().item()) * float(hs[0].shape[-1])
        saved_last_h.append((hs[-1].to(torch.float32) * mask_3d).cpu())

        if save_refs:
            saved_h.append([h.to(torch.bfloat16).cpu() for h in hs])
        elif ref_hidden_bf16 is not None:
            ref_chunk = ref_hidden_bf16[c_idx]
            for l_idx in range(num_layers):
                h_cur = hs[l_idx].to(torch.float32)
                h_ref = ref_chunk[l_idx].to(torch.float32)
                diff = (h_cur - h_ref) * mask_3d
                ref_m = h_ref * mask_3d
                layer_diff_sq[l_idx] += float(torch.sum(diff * diff).item())
                layer_ref_sq[l_idx] += float(torch.sum(ref_m * ref_m).item())
        del out, logits_f32, shift_logits, log_p_cur, hs

    require(total_tokens > 0.0, "EMPTY_EVAL_TOKENS", "No valid tokens")
    mean_nll = total_nll / total_tokens
    ppl = math.exp(min(mean_nll, 30.0))
    mean_kl = total_kl / total_tokens if ref_logp_f16 is not None else 0.0

    rel_drifts: list[float] = []
    rms_drifts: list[float] = []
    if ref_hidden_bf16 is not None:
        for l_idx in range(num_layers):
            rel = math.sqrt(layer_diff_sq[l_idx]) / max(math.sqrt(layer_ref_sq[l_idx]), 1e-12)
            rms = math.sqrt(layer_diff_sq[l_idx] / max(total_hidden_elems, 1.0))
            rel_drifts.append(_clean_float(rel))
            rms_drifts.append(_clean_float(rms))

    return {
        "nll": _clean_float(mean_nll),
        "ppl": _clean_float(ppl),
        "kl_vs_s0": _clean_float(mean_kl),
        "valid_tokens": int(total_tokens),
        "rel_drift_curve": rel_drifts,
        "rms_drift_curve": rms_drifts,
        "saved_h": saved_h,
        "saved_logp": saved_logp,
        "last_h": torch.cat(saved_last_h, dim=0),
    }


@torch.no_grad()
def _capture_attn_o_in(
    layer_mod: Any,
    h_in: torch.Tensor,
    attention_mask_4d: torch.Tensor,
    position_ids: torch.Tensor,
    position_embeddings: tuple[torch.Tensor, torch.Tensor],
) -> torch.Tensor:
    """Capture 3D float32 input entering o_proj."""
    captured: dict[str, torch.Tensor] = {}

    def _hook_o(_mod: Any, inp: tuple[torch.Tensor, ...], _out: Any) -> None:
        captured["o_in"] = inp[0].detach().to(torch.float32)

    h = layer_mod.self_attn.o_proj.register_forward_hook(_hook_o)
    try:
        model_dtype = layer_mod.input_layernorm.weight.dtype
        normed = layer_mod.input_layernorm(h_in.to(model_dtype))
        layer_mod.self_attn(
            hidden_states=normed,
            attention_mask=attention_mask_4d.to(model_dtype),
            position_ids=position_ids,
            position_embeddings=(position_embeddings[0].to(model_dtype), position_embeddings[1].to(model_dtype)),
            use_cache=False,
        )
    finally:
        h.remove()
    return captured["o_in"]


@torch.no_grad()
def _capture_mlp_down_in(layer_mod: Any, h_mid: torch.Tensor) -> torch.Tensor:
    """Compute exact 3D float32 input entering mlp.down_proj."""
    model_dtype = layer_mod.post_attention_layernorm.weight.dtype
    normed = layer_mod.post_attention_layernorm(h_mid.to(model_dtype))
    mlp = layer_mod.mlp
    return (mlp.act_fn(mlp.gate_proj(normed)) * mlp.up_proj(normed)).detach().to(torch.float32)


@torch.no_grad()
def _step_layer_exact(
    layer_mod: Any,
    h_in: torch.Tensor,
    wo_f32: torch.Tensor,
    wd_f32: torch.Tensor,
    attention_mask_4d: torch.Tensor,
    position_ids: torch.Tensor,
    position_embeddings: tuple[torch.Tensor, torch.Tensor],
    valid_flat: torch.Tensor,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    """Step one layer with explicit float32 (wo, wd) returning (h_out, h_mid, o_in_flat, d_in_flat)."""
    o_in_3d = _capture_attn_o_in(layer_mod, h_in, attention_mask_4d, position_ids, position_embeddings)
    h_mid = h_in + F.linear(o_in_3d, wo_f32)
    d_in_3d = _capture_mlp_down_in(layer_mod, h_mid)
    h_out = h_mid + F.linear(d_in_3d, wd_f32)
    o_flat = o_in_3d.reshape(-1, o_in_3d.shape[-1])[valid_flat]
    d_flat = d_in_3d.reshape(-1, d_in_3d.shape[-1])[valid_flat]
    return h_out, h_mid, o_flat, d_flat


@torch.no_grad()
def _cal_prompt_rms_ucb_torch(
    diff_3d: torch.Tensor, mask_2d: torch.Tensor, z: float = 2.0
) -> tuple[float, float]:
    """Compute raw calibration RMS and prompt-level z-SE calibration UCB strictly on cal."""
    mask_f = mask_2d.to(torch.float32)
    d_dim = float(diff_3d.shape[-1])
    sq = (diff_3d * diff_3d) * mask_f.unsqueeze(-1)
    total_elems = max(float(mask_f.sum().item()) * d_dim, 1.0)
    raw_ms = float(sq.sum().item()) / total_elems
    bsz = int(diff_3d.shape[0])
    if bsz > 1:
        p_ms: list[float] = []
        for b in range(bsz):
            pe = max(float(mask_f[b].sum().item()) * d_dim, 1.0)
            p_ms.append(float(sq[b].sum().item()) / pe)
        mean_p = sum(p_ms) / float(bsz)
        var_p = sum((v - mean_p) * (v - mean_p) for v in p_ms) / float(bsz - 1)
        se_ms = math.sqrt(max(var_p, 0.0) / float(bsz))
    else:
        se_ms = 0.0
    return math.sqrt(max(raw_ms, 0.0)), math.sqrt(max(raw_ms + z * se_ms, 0.0))


@torch.no_grad()
def _spectral_norm_det_torch(mat: torch.Tensor, iters: int = 24) -> float:
    """Deterministic power-iteration operator 2-norm ||mat||_2 (zero RNG)."""
    k = int(mat.shape[1])
    v = torch.tensor([math.cos(0.73 * float(j + 1)) for j in range(k)], dtype=torch.float32)
    vn = float(torch.linalg.norm(v).item())
    v = v / max(vn, 1e-12)
    sigma = 0.0
    for _ in range(iters):
        u = torch.mv(mat, v)
        un = float(torch.linalg.norm(u).item())
        if un <= 1e-12:
            return 0.0
        u = u / un
        v_new = torch.mv(mat.t(), u)
        sigma = float(torch.linalg.norm(v_new).item())
        if sigma <= 1e-12:
            return 0.0
        v = v_new / sigma
    return sigma


@torch.no_grad()
def _record_apriori_cal_layer(
    cert_acc: dict[str, list[Any]],
    layer_mod: Any,
    l_idx: int,
    h_base: torch.Tensor,
    h_base_next: torch.Tensor,
    h_comp: torch.Tensor,
    h_comp_next: torch.Tensor,
    o_in_comp: torch.Tensor,
    d_in_comp: torch.Tensor,
    wo_f: torch.Tensor,
    wd_f: torch.Tensor,
    wo_abs: torch.Tensor,
    wd_abs: torch.Tensor,
    qo_f32: torch.Tensor,
    qd_f32: torch.Tensor,
    attn_4d: torch.Tensor,
    pos: torch.Tensor,
    rope: tuple[torch.Tensor, torch.Tensor],
    valid_flat: torch.Tensor,
    mask_2d: torch.Tensor,
) -> None:
    """Accumulate strictly a-priori calibration-only (Lambda_l, eps_l) for layer l_idx.
    NEVER accesses eval_id, eval_ood, or target hidden states.
    """
    dw_o_op = _spectral_norm_det_torch(qo_f32 - wo_f)
    dw_d_op = _spectral_norm_det_torch(qd_f32 - wd_f)
    rms_o = float(torch.sqrt(torch.mean(o_in_comp * o_in_comp)).item())
    rms_d = float(torch.sqrt(torch.mean(d_in_comp * d_in_comp)).item())
    eps_op = dw_o_op * rms_o + dw_d_op * rms_d

    d_cur_cal, _ = _cal_prompt_rms_ucb_torch(h_comp_next - h_base_next, mask_2d, z=0.0)
    base_rms_l, _ = _cal_prompt_rms_ucb_torch(h_base_next, mask_2d, z=0.0)

    if l_idx == 0:
        lam_raw, lam_ucb = 1.0, 1.0
        eps_raw, eps_ucb = _cal_prompt_rms_ucb_torch(h_comp_next - h_base_next, mask_2d, z=2.0)
    else:
        h_abs_next, _, _, _ = _step_layer_exact(
            layer_mod, h_comp, wo_abs, wd_abs, attn_4d, pos, rope, valid_flat
        )
        eps_raw, eps_ucb = _cal_prompt_rms_ucb_torch(h_comp_next - h_abs_next, mask_2d, z=2.0)
        d_prev_cal, _ = _cal_prompt_rms_ucb_torch(h_comp - h_base, mask_2d, z=0.0)
        prop_raw, prop_ucb = _cal_prompt_rms_ucb_torch(h_abs_next - h_base_next, mask_2d, z=2.0)
        lam_raw = (prop_raw / d_prev_cal) if d_prev_cal > 1e-12 else 1.0
        lam_ucb = (prop_ucb / d_prev_cal) if d_prev_cal > 1e-12 else 1.0
        del h_abs_next

    cert_acc["lambdas_scaled"].append(int(math.ceil(lam_ucb * 10000.0)))
    cert_acc["epsilons_scaled"].append(int(math.ceil(eps_ucb * 10000.0)))
    cert_acc["lambdas_raw_cal"].append(_clean_float(lam_raw))
    cert_acc["epsilons_raw_cal"].append(_clean_float(eps_raw))
    cert_acc["epsilons_op_norm_cal"].append(_clean_float(eps_op))
    cert_acc["cal_rms_scaled"].append(int(math.ceil(d_cur_cal * 10000.0)))
    cert_acc["cal_rms_curve"].append(_clean_float(d_cur_cal))
    cert_acc["base_cal_rms_curve"].append(_clean_float(base_rms_l))


def _new_apriori_acc() -> dict[str, list[Any]]:
    return {
        "lambdas_scaled": [],
        "epsilons_scaled": [],
        "lambdas_raw_cal": [],
        "epsilons_raw_cal": [],
        "epsilons_op_norm_cal": [],
        "cal_rms_scaled": [],
        "cal_rms_curve": [],
        "base_cal_rms_curve": [],
    }


@torch.no_grad()
def _prepare_block_inputs(
    model: Any, input_ids: torch.Tensor, attention_mask: torch.Tensor
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, tuple[torch.Tensor, torch.Tensor], torch.Tensor]:
    base = model.model
    h0 = base.embed_tokens(input_ids).to(torch.float32)
    bsz, seq_len = input_ids.shape
    position_ids = torch.arange(seq_len, dtype=torch.long).unsqueeze(0).expand(bsz, seq_len)
    pos_emb = base.rotary_emb(h0.to(base.embed_tokens.weight.dtype), position_ids)
    causal = torch.triu(torch.full((seq_len, seq_len), float("-inf"), dtype=torch.float32), diagonal=1)
    attn_4d = causal.unsqueeze(0).unsqueeze(0).expand(bsz, 1, seq_len, seq_len).clone()
    pad_mask = (attention_mask == 0).view(bsz, 1, 1, seq_len)
    attn_4d = attn_4d.masked_fill(pad_mask, float("-inf"))
    valid_flat = attention_mask.reshape(-1) > 0
    return h0, attn_4d, position_ids, (pos_emb[0].to(torch.float32), pos_emb[1].to(torch.float32)), valid_flat


def _resolve_local_smollm2_snapshot() -> str:
    hub_root = os.environ.get("HF_HUB_CACHE")
    if hub_root:
        base = Path(hub_root)
    else:
        hf_home = os.environ.get("HF_HOME")
        base = (Path(hf_home) / "hub") if hf_home else (Path.home() / ".cache" / "huggingface" / "hub")
    snap_parent = base / "models--HuggingFaceTB--SmolLM2-360M" / "snapshots"
    if snap_parent.is_dir():
        for cand in sorted(snap_parent.iterdir()):
            if cand.is_dir() and (cand / "config.json").is_file() and (cand / "model.safetensors").is_file():
                return str(cand)
    return MODEL_ID


@torch.no_grad()
def run_real_smollm2_cascade(
    num_layers: int = DEFAULT_NUM_LAYERS,
    t_bits: int = DEFAULT_T_BITS,
    max_seq_len: int = DEFAULT_MAX_SEQ_LEN,
) -> dict[str, Any]:
    t0 = time.monotonic()
    torch.manual_seed(20261206)
    torch.set_num_threads(4)

    model_source = _resolve_local_smollm2_snapshot()
    tokenizer = AutoTokenizer.from_pretrained(model_source, local_files_only=True)
    if tokenizer.pad_token is None:
        tokenizer.pad_token = tokenizer.eos_token
    # Native bfloat16 model storage (~720 MiB -> ~1.4 GiB peak RSS << 2.5 GiB cap); exact FP32 per-layer compilation
    model = AutoModelForCausalLM.from_pretrained(
        model_source,
        local_files_only=True,
        dtype=torch.bfloat16,
        low_cpu_mem_usage=True,
    )
    model.eval()
    model_dtype = torch.bfloat16

    total_model_layers = len(model.model.layers)
    require(8 <= num_layers <= total_model_layers, "BAD_LAYER_COUNT", f"Requested {num_layers} of {total_model_layers}")

    cal_ids, cal_mask = tokenize_batch(tokenizer, CAL_TEXTS, max_seq_len)
    cal_ov_ids, cal_ov_mask = tokenize_batch(tokenizer, CAL_TEXTS[:2], 32)
    eval_id_ids, eval_id_mask = tokenize_batch(tokenizer, EVAL_ID_TEXTS, max_seq_len)
    eval_ood_ids, eval_ood_mask = tokenize_batch(tokenizer, EVAL_OOD_TEXTS, max_seq_len)
    tgt_ids, tgt_mask = tokenize_batch(tokenizer, TARGET_TEXTS, max_seq_len)

    # Save original BF16 backups ONLY for compiled layers (~160 MiB total for 24 layers)
    orig_weights_bf16: list[tuple[torch.Tensor, torch.Tensor]] = []
    wd_rms_list: list[float] = []
    for l_idx in range(num_layers):
        layer = model.model.layers[l_idx]
        wo = layer.self_attn.o_proj.weight.detach().to(torch.bfloat16).clone()
        wd = layer.mlp.down_proj.weight.detach().to(torch.bfloat16).clone()
        orig_weights_bf16.append((wo, wd))
        wd_f = wd.to(torch.float32)
        wd_rms_list.append(float(torch.sqrt(torch.mean(wd_f * wd_f)).item()))

    def _restore_orig() -> None:
        for idx, (wo, wd) in enumerate(orig_weights_bf16):
            model.model.layers[idx].self_attn.o_proj.weight.copy_(wo)
            model.model.layers[idx].mlp.down_proj.weight.copy_(wd)

    # ---- S0: Base Reference ----
    s0_id = run_chunked_model_eval(model, eval_id_ids, eval_id_mask, num_layers, save_refs=True)
    s0_ood = run_chunked_model_eval(model, eval_ood_ids, eval_ood_mask, num_layers, save_refs=True)
    s0_tgt = run_chunked_model_eval(model, tgt_ids, tgt_mask, num_layers, save_refs=False)
    ref_id_h, ref_id_logp = s0_id["saved_h"], s0_id["saved_logp"]
    ref_ood_h, ref_ood_logp = s0_ood["saved_h"], s0_ood["saved_logp"]
    ref_tgt_last = s0_tgt["last_h"]

    h_cal_0, attn_cal_4d, pos_cal, rope_cal, valid_cal = _prepare_block_inputs(model, cal_ids, cal_mask)
    h_ov_0, attn_ov_4d, pos_ov, rope_ov, valid_ov = _prepare_block_inputs(model, cal_ov_ids, cal_ov_mask)

    # Ideal unquantized nullspace-edited anchor (O(1) lockstep!) + base final cal RMS for fixed budget
    h_run = h_cal_0.clone()
    base_final_cal_rms = 0.0
    for l_idx in range(num_layers):
        layer = model.model.layers[l_idx]
        wo_f = orig_weights_bf16[l_idx][0].to(torch.float32)
        wd_f = orig_weights_bf16[l_idx][1].to(torch.float32)
        h_next, _, _, d_in = _step_layer_exact(layer, h_run, wo_f, wd_f, attn_cal_4d, pos_cal, rope_cal, valid_cal)
        sp_edit = _det_sparse_edit(l_idx, tuple(wd_f.shape), wd_rms_list[l_idx])
        e_l = compute_nullspace_edit_torch(sp_edit, d_in, SUBSPACE_RANK)
        layer.mlp.down_proj.weight.copy_((wd_f + e_l).to(model_dtype))
        h_run = h_next
        if l_idx == num_layers - 1:
            base_final_cal_rms, _ = _cal_prompt_rms_ucb_torch(h_run, cal_mask, z=0.0)
        del wo_f, wd_f, d_in, sp_edit, e_l
    ideal_tgt = run_chunked_model_eval(model, tgt_ids, tgt_mask, num_layers)
    ideal_tgt_shift = ideal_tgt["last_h"] - ref_tgt_last
    _restore_orig()
    del h_run, ideal_tgt
    gc.collect()

    # Fixed pre-specified a-priori drift budget derived strictly from S0 base cal final RMS (zero eval access!):
    # Certified absolute RMS drift must stay <= 1.0 * RMS(h_L^(base,cal)) (SNR >= 0 dB / rel drift <= 100%).
    apriori_budget_rms_scaled = int(math.floor(base_final_cal_rms * 10000.0))

    def _eval_current_arm(
        arm_name: str,
        total_bits: int,
        bpw_o: Fraction,
        bpw_d: Fraction,
        apriori_acc: dict[str, list[Any]],
        cal_split_tag: str,
    ) -> dict[str, Any]:
        ev_id = run_chunked_model_eval(model, eval_id_ids, eval_id_mask, num_layers, ref_id_h, ref_id_logp)
        ev_ood = run_chunked_model_eval(model, eval_ood_ids, eval_ood_mask, num_layers, ref_ood_h, ref_ood_logp)
        ev_tgt = run_chunked_model_eval(model, tgt_ids, tgt_mask, num_layers)
        tgt_shift = ev_tgt["last_h"] - ref_tgt_last
        num_c = float(torch.sum(tgt_shift * ideal_tgt_shift).item())
        den_c = max(float(torch.linalg.norm(tgt_shift).item()) * float(torch.linalg.norm(ideal_tgt_shift).item()), 1e-12)
        tgt_cos = _clean_float(num_c / den_c)

        # Evaluate held-out ID & OOD drift curves against the ALREADY-FIXED a-priori cal-only bound!
        scale_d = 10000
        lambdas_int = list(apriori_acc["lambdas_scaled"])
        eps_int = list(apriori_acc["epsilons_scaled"])
        cal_int = list(apriori_acc["cal_rms_scaled"])
        emp_id_int = [int(math.ceil(d_val * float(scale_d))) for d_val in ev_id["rms_drift_curve"]]
        emp_ood_int = [int(math.ceil(d_val * float(scale_d))) for d_val in ev_ood["rms_drift_curve"]]

        lam_q = [Fraction(v, scale_d) for v in lambdas_int]
        eps_q = [Fraction(v, scale_d) for v in eps_int]
        cal_q = [Fraction(v, scale_d) for v in cal_int]
        emp_id_q = [Fraction(v, scale_d) for v in emp_id_int]
        emp_ood_q = [Fraction(v, scale_d) for v in emp_ood_int]

        cert_cal_chk = q_verify_depth_certificate(cal_q, lam_q, eps_q, max_slack=Fraction(3, 1))
        cert_id_chk = q_verify_depth_certificate(emp_id_q, lam_q, eps_q, max_slack=Fraction(3, 1))
        cert_ood_chk = q_verify_depth_certificate(emp_ood_q, lam_q, eps_q, max_slack=Fraction(3, 1))

        budget_q = Fraction(apriori_budget_rms_scaled, scale_d)
        fb_num, fb_den = cert_id_chk["final_bound_q"].split("/")
        final_bound_q = Fraction(int(fb_num), int(fb_den))
        apriori_budget_satisfied = bool(final_bound_q <= budget_q and emp_id_q[-1] <= budget_q)
        cert_gate_pass = bool(cert_id_chk["all_layers_satisfied"] and apriori_budget_satisfied)

        return {
            "arm": arm_name,
            "total_bits": total_bits,
            "effective_bpw_o_proj_q": format_q(bpw_o),
            "effective_bpw_down_proj_q": format_q(bpw_d),
            "eval_id_nll": ev_id["nll"],
            "eval_id_ppl": ev_id["ppl"],
            "eval_id_kl_vs_s0": ev_id["kl_vs_s0"],
            "eval_id_final_rel_drift": ev_id["rel_drift_curve"][-1],
            "eval_id_final_rms_drift": ev_id["rms_drift_curve"][-1],
            "eval_id_rel_drift_curve": ev_id["rel_drift_curve"],
            "eval_id_rms_drift_curve": ev_id["rms_drift_curve"],
            "eval_ood_nll": ev_ood["nll"],
            "eval_ood_ppl": ev_ood["ppl"],
            "eval_ood_kl_vs_s0": ev_ood["kl_vs_s0"],
            "eval_ood_final_rel_drift": ev_ood["rel_drift_curve"][-1],
            "eval_ood_final_rms_drift": ev_ood["rms_drift_curve"][-1],
            "eval_ood_rel_drift_curve": ev_ood["rel_drift_curve"],
            "eval_ood_rms_drift_curve": ev_ood["rms_drift_curve"],
            "target_steering_cos": tgt_cos,
            "telescopic_cert": {
                "cert_derivation_mode": "apriori_cal_only_zero_eval_access",
                "uses_eval_hidden_states": False,
                "calibration_split": cal_split_tag,
                "scale_denom": scale_d,
                "lambdas_scaled": lambdas_int,
                "epsilons_scaled": eps_int,
                "lambdas_raw_cal": list(apriori_acc["lambdas_raw_cal"]),
                "epsilons_raw_cal": list(apriori_acc["epsilons_raw_cal"]),
                "epsilons_op_norm_cal": list(apriori_acc["epsilons_op_norm_cal"]),
                "cal_rms_scaled": cal_int,
                "cal_rms_curve": list(apriori_acc["cal_rms_curve"]),
                "empirical_rms_scaled": emp_id_int,
                "empirical_ood_rms_scaled": emp_ood_int,
                "base_final_cal_rms_scaled": apriori_budget_rms_scaled,
                "apriori_budget_rms_scaled": apriori_budget_rms_scaled,
                "apriori_budget_q": format_q(budget_q),
                "apriori_budget_satisfied": apriori_budget_satisfied,
                "cert_gate_pass": cert_gate_pass,
                "verification_cal": cert_cal_chk,
                "verification": cert_id_chk,
                "verification_ood": cert_ood_chk,
            },
        }

    # ---- S1: Naive Sequential Edit + Unweighted RTN ----
    bits_rtn = t_bits // 2
    s1_total_bits = 0
    s1_apriori = _new_apriori_acc()
    h_base = h_cal_0.clone()
    h_comp = h_cal_0.clone()
    for l_idx in range(num_layers):
        layer = model.model.layers[l_idx]
        wo_f = orig_weights_bf16[l_idx][0].to(torch.float32)
        wd_f = orig_weights_bf16[l_idx][1].to(torch.float32)
        h_base_next, _, _, _ = _step_layer_exact(layer, h_base, wo_f, wd_f, attn_cal_4d, pos_cal, rope_cal, valid_cal)
        sp_edit = _det_sparse_edit(l_idx, tuple(wd_f.shape), wd_rms_list[l_idx])
        qo = quantize_rtn_torch(wo_f, bits=bits_rtn)
        qd = quantize_rtn_torch(wd_f + sp_edit, bits=bits_rtn)
        qo_bf16 = qo.to(model_dtype)
        qd_bf16 = qd.to(model_dtype)
        layer.self_attn.o_proj.weight.copy_(qo_bf16)
        layer.mlp.down_proj.weight.copy_(qd_bf16)
        qo_f32 = qo_bf16.to(torch.float32)
        qd_f32 = qd_bf16.to(torch.float32)
        h_comp_next, _, o_in_c, d_in_c = _step_layer_exact(layer, h_comp, qo_f32, qd_f32, attn_cal_4d, pos_cal, rope_cal, valid_cal)
        _record_apriori_cal_layer(
            s1_apriori, layer, l_idx, h_base, h_base_next, h_comp, h_comp_next,
            o_in_c, d_in_c, wo_f, wd_f, wo_f, wd_f, qo_f32, qd_f32,
            attn_cal_4d, pos_cal, rope_cal, valid_cal, cal_mask,
        )
        h_base = h_base_next
        h_comp = h_comp_next
        s1_total_bits += wo_f.shape[0] * (bits_rtn * wo_f.shape[1] + 16) + wd_f.shape[0] * (bits_rtn * wd_f.shape[1] + 16)
        del wo_f, wd_f, sp_edit, qo, qd, qo_bf16, qd_bf16, qo_f32, qd_f32, o_in_c, d_in_c
    del h_base, h_comp
    s1_bpw_o = Fraction(bits_rtn * orig_weights_bf16[0][0].shape[1] + 16, orig_weights_bf16[0][0].shape[1])
    s1_bpw_d = Fraction(bits_rtn * orig_weights_bf16[0][1].shape[1] + 16, orig_weights_bf16[0][1].shape[1])
    s1_res = _eval_current_arm("S1_Naive_RTN", s1_total_bits, s1_bpw_o, s1_bpw_d, s1_apriori, "cal")
    _restore_orig()
    gc.collect()

    # ---- S2: PC-WSC-Static (O(1) memory streaming of unquantized base activations) ----
    s2_total_bits = 0
    s2_bpw_o = Fraction(0, 1)
    s2_bpw_d = Fraction(0, 1)
    s2_apriori = _new_apriori_acc()
    h_base = h_cal_0.clone()
    h_comp = h_cal_0.clone()
    for l_idx in range(num_layers):
        layer = model.model.layers[l_idx]
        wo_f = orig_weights_bf16[l_idx][0].to(torch.float32)
        wd_f = orig_weights_bf16[l_idx][1].to(torch.float32)
        h_base_next, _, o_in, d_in = _step_layer_exact(layer, h_base, wo_f, wd_f, attn_cal_4d, pos_cal, rope_cal, valid_cal)
        signs_o = _det_signs_torch(wo_f.shape[1], 3000 + 2 * l_idx)
        signs_d = _det_signs_torch(wd_f.shape[1], 3000 + 2 * l_idx + 1)
        qo, bo, bpwo = quantize_linear_pcwsc_torch(wo_f, o_in, signs_o, t_bits=t_bits)
        sp_edit = _det_sparse_edit(l_idx, tuple(wd_f.shape), wd_rms_list[l_idx])
        e_l = compute_nullspace_edit_torch(sp_edit, d_in, SUBSPACE_RANK)
        qd, bd, bpwd = quantize_linear_pcwsc_torch(wd_f + e_l, d_in, signs_d, t_bits=t_bits)
        qo_bf16 = qo.to(model_dtype)
        qd_bf16 = qd.to(model_dtype)
        layer.self_attn.o_proj.weight.copy_(qo_bf16)
        layer.mlp.down_proj.weight.copy_(qd_bf16)
        qo_f32 = qo_bf16.to(torch.float32)
        qd_f32 = qd_bf16.to(torch.float32)
        h_comp_next, _, o_in_c, d_in_c = _step_layer_exact(layer, h_comp, qo_f32, qd_f32, attn_cal_4d, pos_cal, rope_cal, valid_cal)
        _record_apriori_cal_layer(
            s2_apriori, layer, l_idx, h_base, h_base_next, h_comp, h_comp_next,
            o_in_c, d_in_c, wo_f, wd_f, wo_f, wd_f, qo_f32, qd_f32,
            attn_cal_4d, pos_cal, rope_cal, valid_cal, cal_mask,
        )
        s2_total_bits += bo + bd
        s2_bpw_o, s2_bpw_d = bpwo, bpwd
        h_base = h_base_next
        h_comp = h_comp_next
        del wo_f, wd_f, o_in, d_in, signs_o, signs_d, qo, sp_edit, e_l, qd, qo_bf16, qd_bf16, qo_f32, qd_f32, o_in_c, d_in_c
    del h_base, h_comp
    s2_res = _eval_current_arm("S2_PCWSC_Static", s2_total_bits, s2_bpw_o, s2_bpw_d, s2_apriori, "cal")
    _restore_orig()
    gc.collect()

    # ---- S3: PC-WSC-Seq (O(1) lockstep base + compiled activation recalibration) ----
    s3_total_bits = 0
    s3_bpw_o = Fraction(0, 1)
    s3_bpw_d = Fraction(0, 1)
    s3_apriori = _new_apriori_acc()
    h_base = h_cal_0.clone()
    h_seq = h_cal_0.clone()
    for l_idx in range(num_layers):
        layer = model.model.layers[l_idx]
        wo_f = orig_weights_bf16[l_idx][0].to(torch.float32)
        wd_f = orig_weights_bf16[l_idx][1].to(torch.float32)
        signs_o = _det_signs_torch(wo_f.shape[1], 3000 + 2 * l_idx)
        signs_d = _det_signs_torch(wd_f.shape[1], 3000 + 2 * l_idx + 1)

        # Base FP32 step for this single layer only (O(1) RAM)
        h_base_next, h_base_mid, o_in_base, d_in_base = _step_layer_exact(
            layer, h_base, wo_f, wd_f, attn_cal_4d, pos_cal, rope_cal, valid_cal
        )

        # 1. Attention o_proj recalibration on real compiled h_seq
        o_in_3d = _capture_attn_o_in(layer, h_seq, attn_cal_4d, pos_cal, rope_cal)
        o_in_tilde = o_in_3d.reshape(-1, wo_f.shape[1])[valid_cal]
        h_in_base_flat = h_base.reshape(-1, wo_f.shape[0])[valid_cal]
        h_in_seq_flat = h_seq.reshape(-1, wo_f.shape[0])[valid_cal]
        r_def_o = 0.50 * (h_in_base_flat - h_in_seq_flat) + torch.matmul(o_in_base - o_in_tilde, wo_f.t())
        dw_abs_o = compute_ridge_absorption_torch(
            r_def_o, o_in_tilde, ridge_frac=0.25, alpha_abs=0.80,
            max_norm_frac=0.15, base_norm=float(torch.linalg.norm(wo_f).item()),
        )
        wo_abs = wo_f + dw_abs_o
        qo, bo, bpwo = quantize_linear_pcwsc_torch(wo_abs, o_in_tilde, signs_o, t_bits=t_bits)
        qo_bf16 = qo.to(model_dtype)
        layer.self_attn.o_proj.weight.copy_(qo_bf16)
        qo_f32 = qo_bf16.to(torch.float32)
        h_mid_seq = h_seq + F.linear(o_in_3d, qo_f32)
        del o_in_3d, h_in_base_flat, h_in_seq_flat, r_def_o, dw_abs_o, qo, qo_bf16

        # 2. MLP down_proj recalibration on real compiled h_mid_seq
        d_in_3d = _capture_mlp_down_in(layer, h_mid_seq)
        d_in_tilde = d_in_3d.reshape(-1, wd_f.shape[1])[valid_cal]
        h_mid_base_flat = h_base_mid.reshape(-1, wd_f.shape[0])[valid_cal]
        h_mid_seq_flat = h_mid_seq.reshape(-1, wd_f.shape[0])[valid_cal]
        r_def_d = 0.50 * (h_mid_base_flat - h_mid_seq_flat) + torch.matmul(d_in_base - d_in_tilde, wd_f.t())
        dw_abs_d = compute_ridge_absorption_torch(
            r_def_d, d_in_tilde, ridge_frac=0.35, alpha_abs=0.75,
            max_norm_frac=0.15, base_norm=float(torch.linalg.norm(wd_f).item()),
        )
        wd_abs = wd_f + dw_abs_d
        sp_edit = _det_sparse_edit(l_idx, tuple(wd_f.shape), wd_rms_list[l_idx])
        e_tilde = compute_nullspace_edit_torch(sp_edit, d_in_tilde, SUBSPACE_RANK)
        qd, bd, bpwd = quantize_linear_pcwsc_torch(wd_abs + e_tilde, d_in_tilde, signs_d, t_bits=t_bits)
        qd_bf16 = qd.to(model_dtype)
        layer.mlp.down_proj.weight.copy_(qd_bf16)
        qd_f32 = qd_bf16.to(torch.float32)
        h_seq_next = h_mid_seq + F.linear(d_in_3d, qd_f32)

        _record_apriori_cal_layer(
            s3_apriori, layer, l_idx, h_base, h_base_next, h_seq, h_seq_next,
            o_in_tilde, d_in_tilde, wo_f, wd_f, wo_abs, wd_abs, qo_f32, qd_f32,
            attn_cal_4d, pos_cal, rope_cal, valid_cal, cal_mask,
        )
        h_seq = h_seq_next
        h_base = h_base_next

        s3_total_bits += bo + bd
        s3_bpw_o, s3_bpw_d = bpwo, bpwd
        del wo_f, wd_f, wo_abs, wd_abs, qo_f32, qd_f32, signs_o, signs_d, h_base_mid, o_in_base, d_in_base, o_in_tilde
        del d_in_3d, d_in_tilde, h_mid_base_flat, h_mid_seq_flat, r_def_d, dw_abs_d, sp_edit, e_tilde, qd, qd_bf16, h_mid_seq
    del h_base, h_seq

    require(s2_total_bits == s3_total_bits, "REAL_BPW_BITS_FAIL", "S2 != S3 total bits")
    require(s2_bpw_o == s3_bpw_o and s2_bpw_d == s3_bpw_d, "REAL_BPW_Q_FAIL", "S2 != S3 bpw")
    require(s1_total_bits <= s2_total_bits, "REAL_S1_BIT_FAIL", "S1 exceeded bit budget")
    s3_res = _eval_current_arm("S3_PCWSC_Seq", s3_total_bits, s3_bpw_o, s3_bpw_d, s3_apriori, "cal")
    _restore_orig()
    gc.collect()

    # ---- S3_overfit: Explicit Real-Model OVERFIT_OBSTRUCTION Probe (tiny N_cal << K, tiny ridge) ----
    h_ov_base = h_ov_0.clone()
    h_ov_seq = h_ov_0.clone()
    ov_total_bits = 0
    ov_apriori = _new_apriori_acc()
    for l_idx in range(num_layers):
        layer = model.model.layers[l_idx]
        wo_f = orig_weights_bf16[l_idx][0].to(torch.float32)
        wd_f = orig_weights_bf16[l_idx][1].to(torch.float32)
        signs_o = _det_signs_torch(wo_f.shape[1], 3000 + 2 * l_idx)
        signs_d = _det_signs_torch(wd_f.shape[1], 3000 + 2 * l_idx + 1)

        h_ov_next, h_ov_mid_b, o_in_b, d_in_b = _step_layer_exact(
            layer, h_ov_base, wo_f, wd_f, attn_ov_4d, pos_ov, rope_ov, valid_ov
        )
        o_in_3d = _capture_attn_o_in(layer, h_ov_seq, attn_ov_4d, pos_ov, rope_ov)
        o_in_t = o_in_3d.reshape(-1, wo_f.shape[1])[valid_ov]
        r_o = (h_ov_base.reshape(-1, wo_f.shape[0])[valid_ov] - h_ov_seq.reshape(-1, wo_f.shape[0])[valid_ov]) + torch.matmul(o_in_b - o_in_t, wo_f.t())
        dw_o = compute_ridge_absorption_torch(r_o, o_in_t, ridge_frac=1e-4, alpha_abs=1.0, max_norm_frac=0.0)
        wo_abs = wo_f + dw_o
        qo, bo, _ = quantize_linear_pcwsc_torch(wo_abs, o_in_t, signs_o, t_bits=t_bits, damp_frac=1e-3)
        qo_bf16 = qo.to(model_dtype)
        layer.self_attn.o_proj.weight.copy_(qo_bf16)
        qo_f32 = qo_bf16.to(torch.float32)
        h_mid_s = h_ov_seq + F.linear(o_in_3d, qo_f32)

        d_in_3d = _capture_mlp_down_in(layer, h_mid_s)
        d_in_t = d_in_3d.reshape(-1, wd_f.shape[1])[valid_ov]
        r_d = (h_ov_mid_b.reshape(-1, wd_f.shape[0])[valid_ov] - h_mid_s.reshape(-1, wd_f.shape[0])[valid_ov]) + torch.matmul(d_in_b - d_in_t, wd_f.t())
        dw_d = compute_ridge_absorption_torch(r_d, d_in_t, ridge_frac=1e-4, alpha_abs=1.0, max_norm_frac=0.0)
        wd_abs = wd_f + dw_d
        sp_edit = _det_sparse_edit(l_idx, tuple(wd_f.shape), wd_rms_list[l_idx])
        e_t = compute_nullspace_edit_torch(sp_edit, d_in_t, min(SUBSPACE_RANK, int(d_in_t.shape[0]) - 1))
        qd, bd, _ = quantize_linear_pcwsc_torch(wd_abs + e_t, d_in_t, signs_d, t_bits=t_bits, damp_frac=1e-3)
        qd_bf16 = qd.to(model_dtype)
        layer.mlp.down_proj.weight.copy_(qd_bf16)
        qd_f32 = qd_bf16.to(torch.float32)
        h_ov_seq_next = h_mid_s + F.linear(d_in_3d, qd_f32)

        _record_apriori_cal_layer(
            ov_apriori, layer, l_idx, h_ov_base, h_ov_next, h_ov_seq, h_ov_seq_next,
            o_in_t, d_in_t, wo_f, wd_f, wo_abs, wd_abs, qo_f32, qd_f32,
            attn_ov_4d, pos_ov, rope_ov, valid_ov, cal_ov_mask,
        )
        h_ov_seq = h_ov_seq_next
        h_ov_base = h_ov_next
        ov_total_bits += bo + bd
        del wo_f, wd_f, wo_abs, wd_abs, qo_f32, qd_f32, signs_o, signs_d, h_ov_mid_b, o_in_b, d_in_b, o_in_3d, o_in_t, r_o, dw_o, qo, qo_bf16
        del d_in_3d, d_in_t, r_d, dw_d, sp_edit, e_t, qd, qd_bf16, h_mid_s
    del h_ov_base, h_ov_seq

    s3_ov_res = _eval_current_arm("S3_Overfit_Probe", ov_total_bits, s3_bpw_o, s3_bpw_d, ov_apriori, "cal_overfit")
    _restore_orig()

    elapsed_s = time.monotonic() - t0
    peak_rss_mib = read_vm_hwm_mib()
    require(peak_rss_mib <= PEAK_RSS_LIMIT_MIB, "RSS_EXCEEDED", f"Peak RSS {peak_rss_mib:.1f} MiB > {PEAK_RSS_LIMIT_MIB}")

    s3_beats_s2_id_drift = s3_res["eval_id_final_rel_drift"] < s2_res["eval_id_final_rel_drift"]
    s3_beats_s2_id_ppl = s3_res["eval_id_ppl"] < s2_res["eval_id_ppl"]
    s3_beats_s2_id_kl = s3_res["eval_id_kl_vs_s0"] < s2_res["eval_id_kl_vs_s0"]
    s3_beats_s2_ood_ppl = s3_res["eval_ood_ppl"] < s2_res["eval_ood_ppl"]
    s3_beats_s2_ood_drift = s3_res["eval_ood_final_rel_drift"] < s2_res["eval_ood_final_rel_drift"]
    s3_overfit_worsens_id_ppl = s3_ov_res["eval_id_ppl"] > s2_res["eval_id_ppl"]
    s3_overfit_worsens_ood_ppl = s3_ov_res["eval_ood_ppl"] > s2_res["eval_ood_ppl"]

    payload: dict[str, Any] = {
        "schema": "pc_wsc_seq.smollm2_real_cascade.v1",
        "model_id": MODEL_ID,
        "config": {
            "num_compiled_layers": num_layers,
            "total_model_layers": total_model_layers,
            "compiled_projections": ["self_attn.o_proj", "mlp.down_proj"],
            "model_storage_dtype": "bfloat16",
            "t_bits": t_bits,
            "max_seq_len": max_seq_len,
            "cal_prompts": len(CAL_TEXTS),
            "cal_tokens": int(valid_cal.sum().item()),
            "cal_overfit_tokens": int(valid_ov.sum().item()),
            "eval_id_prompts": len(EVAL_ID_TEXTS),
            "eval_id_tokens": s0_id["valid_tokens"],
            "eval_ood_prompts": len(EVAL_OOD_TEXTS),
            "eval_ood_tokens": s0_ood["valid_tokens"],
            "target_prompts": len(TARGET_TEXTS),
            "subspace_rank": SUBSPACE_RANK,
        },
        "runtime": {
            "elapsed_seconds": _clean_float(elapsed_s, 3),
            "peak_rss_mib": _clean_float(peak_rss_mib, 2),
            "rss_limit_mib": PEAK_RSS_LIMIT_MIB,
        },
        "s0_base": {
            "eval_id_nll": s0_id["nll"],
            "eval_id_ppl": s0_id["ppl"],
            "eval_ood_nll": s0_ood["nll"],
            "eval_ood_ppl": s0_ood["ppl"],
        },
        "arms": {
            "S1": s1_res,
            "S2": s2_res,
            "S3": s3_res,
            "S3_overfit": s3_ov_res,
        },
        "comparisons": {
            "s2_eq_s3_total_bits": s2_total_bits == s3_total_bits,
            "s2_over_s3_id_drift_ratio": _clean_float(s2_res["eval_id_final_rel_drift"] / max(s3_res["eval_id_final_rel_drift"], 1e-12)),
            "s2_over_s3_ood_drift_ratio": _clean_float(s2_res["eval_ood_final_rel_drift"] / max(s3_res["eval_ood_final_rel_drift"], 1e-12)),
            "s2_minus_s3_id_ppl": _clean_float(s2_res["eval_id_ppl"] - s3_res["eval_id_ppl"]),
            "s2_minus_s3_ood_ppl": _clean_float(s2_res["eval_ood_ppl"] - s3_res["eval_ood_ppl"]),
            "s2_minus_s3_id_kl": _clean_float(s2_res["eval_id_kl_vs_s0"] - s3_res["eval_id_kl_vs_s0"]),
            "s2_minus_s3_ood_kl": _clean_float(s2_res["eval_ood_kl_vs_s0"] - s3_res["eval_ood_kl_vs_s0"]),
            "s3_beats_s2_id_drift": s3_beats_s2_id_drift,
            "s3_beats_s2_id_ppl": s3_beats_s2_id_ppl,
            "s3_beats_s2_id_kl": s3_beats_s2_id_kl,
            "s3_beats_s2_ood_drift": s3_beats_s2_ood_drift,
            "s3_beats_s2_ood_ppl": s3_beats_s2_ood_ppl,
            "s3_regularized_overfit_id_ppl": not s3_beats_s2_id_ppl,
            "s3_regularized_overfit_ood_ppl": not s3_beats_s2_ood_ppl,
            "s3_overfit_probe_worsens_id_ppl": s3_overfit_worsens_id_ppl,
            "s3_overfit_probe_worsens_ood_ppl": s3_overfit_worsens_ood_ppl,
            "s3_cert_100pct": s3_res["telescopic_cert"]["verification"]["all_layers_satisfied"],
            "s3_cert_ood_100pct": s3_res["telescopic_cert"]["verification_ood"]["all_layers_satisfied"],
            "s3_cert_slack_within_3x": s3_res["telescopic_cert"]["verification"]["median_slack_within_cap"],
            "s3_cert_gate_pass": s3_res["telescopic_cert"]["cert_gate_pass"],
            "s2_cert_100pct": s2_res["telescopic_cert"]["verification"]["all_layers_satisfied"],
            "s2_cert_ood_100pct": s2_res["telescopic_cert"]["verification_ood"]["all_layers_satisfied"],
            "s2_cert_gate_pass": s2_res["telescopic_cert"]["cert_gate_pass"],
            "s1_cert_gate_pass": s1_res["telescopic_cert"]["cert_gate_pass"],
            "s3_overfit_cert_gate_pass": s3_ov_res["telescopic_cert"]["cert_gate_pass"],
            "r5_neg_ctrl_rejects_s1_and_s3_overfit": bool(
                (not s1_res["telescopic_cert"]["cert_gate_pass"])
                and (not s3_ov_res["telescopic_cert"]["cert_gate_pass"])
            ),
            "cert_derivation_mode": "apriori_cal_only_zero_eval_access",
        },
    }
    raw = canonical_json_bytes(payload)
    payload["payload_sha256"] = hashlib.sha256(raw).hexdigest()
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-PC-WSC-SEQ Real SmolLM2-360M Cascade")
    parser.add_argument("--num-layers", type=int, default=DEFAULT_NUM_LAYERS)
    parser.add_argument("--t-bits", type=int, default=DEFAULT_T_BITS)
    parser.add_argument("--max-seq-len", type=int, default=DEFAULT_MAX_SEQ_LEN)
    parser.add_argument("--out", type=str, default="artifacts/pcwsc_seq_real_results.json")
    args = parser.parse_args(argv)

    res = run_real_smollm2_cascade(
        num_layers=args.num_layers,
        t_bits=args.t_bits,
        max_seq_len=args.max_seq_len,
    )
    out_dir = os.path.dirname(args.out)
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
    with open(args.out, "wb") as fh:
        fh.write(canonical_json_bytes(res))

    summary = {
        "model_id": res["model_id"],
        "num_compiled_layers": res["config"]["num_compiled_layers"],
        "runtime": res["runtime"],
        "s0_base": res["s0_base"],
        "arms_compact": {
            k: {
                "id_ppl": v["eval_id_ppl"],
                "id_kl": v["eval_id_kl_vs_s0"],
                "id_drift": v["eval_id_final_rel_drift"],
                "ood_ppl": v["eval_ood_ppl"],
                "ood_kl": v["eval_ood_kl_vs_s0"],
                "ood_drift": v["eval_ood_final_rel_drift"],
                "tgt_cos": v["target_steering_cos"],
                "cert_ok": v["telescopic_cert"]["verification"]["all_layers_satisfied"],
                "slack_q": v["telescopic_cert"]["verification"]["median_slack_q"],
            }
            for k, v in res["arms"].items()
        },
        "comparisons": res["comparisons"],
        "payload_sha256": res["payload_sha256"],
    }
    sys.stdout.write(canonical_json_bytes(summary).decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
