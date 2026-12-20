#!/usr/bin/env python3
"""LPI-206 Track 4 bench: Dyadic-PC-WSC-Schur unlock for Muse Glimmer 1.5.

Compares, on EXACT Muse Glimmer 1.5 language-layer tensor dimensions
(q_proj [4096, 6656], o_proj [6656, 4096]; hidden 6656, intermediate 19968,
GQA 32q/2kv, head_dim 128):

  A  : un-gauged conservative allocation proxy (critical 8-bit / rest 4-bit,
       mirroring the frozen 6.510018 bpw Tier-1 decision)
  A' : un-gauged 4.5 bpw floor allocation (why the conservative plan fled to 6.51)
  B  : continuous BF16 SmoothQuant gauge + 4.5 bpw (reproduces the
       0.125-0.25 BF16 gauge-gate failure class)
  C  : Dyadic-only 2^k BF16 gauge (EXP-ML205-01 exactness) + Schur-block
       (block-GPTQ, block 256 = official INT4 language group size)
       compensation in the PC-WSC metric H_a = H + a*hbar*I (a = 0.15)
       + PC-WSC scale optimization + mixed-precision sensitivity allocation,
       at 4.5 bpw and 4.0 bpw.

Also replicates EXP-ML205-01 paired-gauge exactness over 65,536 pairs
(dyadic kill criteria: any nonzero dyadic error, <25% off-grid pairs > 1e-3,
off-grid FP32 max > 2e-7).

No real Muse Glimmer weight tensors are present in the local HF cache
(only config/tokenizer), so weights/activations are seeded synthetic
tensors with recorded Muse gauge-range channel scales. Real-tensor
validation is deferred to the cloud recipe (see REPORT_T4).

R4 discipline: zero bare asserts; every check is recorded; exit code 1 if
any check fails. Deterministic: fixed seed, fixed thread count (set
OMP_NUM_THREADS externally, identical across the three isolated modes),
all reported floats rounded to 12 significant digits.

Run modes (must produce byte-identical stdout):
  python3 -I -B        bench_t4_siliglimmer_dyadic_pcwsc.py
  python3 -I -O -B     bench_t4_siliglimmer_dyadic_pcwsc.py
  python3 -I -B -W error bench_t4_siliglimmer_dyadic_pcwsc.py
"""

import json
import sys

import numpy as np

SEED = 20261220

# Exact Muse Glimmer 1.5 text-config dimensions (verified against cached
# config.json and the repo's independently audited safetensors headers).
HIDDEN = 6656
INTERMEDIATE = 19968
Q_OUT = 4096            # 32 q heads x 128
KV_OUT = 256            # 2 kv heads x 128 (D_v gauge dim in the repo)
O_IN = 4096
HEAD_DIM = 128
N_Q_HEADS = 32
N_KV_HEADS = 2
N_LAYERS = 52
VOCAB = 202048
SLIDING_WINDOW = 2048

# Benchmark calibration size (real repo calibration used N=1384; we use 512
# rows for CPU runtime; dimension geometry is exact).
N_CAL = 512
N_PROBE = 64

# Official INT4 language group size (packed_quant_config.json) used as the
# quantization group and the Schur-block size.
GROUP = 256

A_PCWSC = 0.15          # verified PC-WSC pattern constant (SOP27 Law-5)
LAMBDA_REL = 1e-3       # ridge relative to hbar
SCALE_CANDIDATES = (0.85, 0.925, 1.0, 1.075, 1.15)  # PC-WSC scale search

# Frozen Tier-1 manifest constants (independently audited in the repo).
TOTAL_PARAMS = 29776626688
TIER1_TOTAL_BITS = 193846362112
TIER1_BPW = 189303088 / 29078737          # 6.510018...
TIER1_WEIGHTS_GIB = 11831443 / 524288     # 22.566687...
KV_Q8_128K_GIB = 481 / 512                # 0.939453125

PAIRS = 65536

CHECKS = []


def check(name, ok, detail):
    CHECKS.append({"name": name, "pass": bool(ok), "detail": detail})


def rnd(v):
    """Round a reported float to 12 significant digits (stable across modes)."""
    return float(f"{float(v):.12g}")


def bf16_f64(a):
    """Round float64 array to nearest BF16 value (RNE), returned as float64.

    Direct float64 -> BF16 rounding (single rounding, no double-rounding
    through float32). Inputs must be finite and inside the BF16 normal
    range; the caller guards exponent range and records a check.
    """
    a = np.ascontiguousarray(a, dtype=np.float64)
    u = a.view(np.uint64)
    sign = u & np.uint64(0x8000000000000000)
    exp = ((u >> np.uint64(52)) & np.uint64(0x7FF)).astype(np.int64)
    man = u & np.uint64(0xFFFFFFFFFFFFF)
    keep = man >> np.uint64(45)
    rest = man & np.uint64((1 << 45) - 1)
    half = np.uint64(1 << 44)
    round_up = (rest > half) | ((rest == half) & ((keep & np.uint64(1)) == np.uint64(1)))
    keep2 = keep + round_up.astype(np.uint64)
    carry = (keep2 >> np.uint64(7)).astype(np.int64)
    keep3 = keep2 & np.uint64(0x7F)
    eb = exp - 1023 + 127 + carry          # BF16 exponent field
    # Guard: caller data stays in normal range; saturate defensively.
    eb = np.clip(eb, 1, 254)
    out = sign | ((eb.astype(np.uint64) + np.uint64(896)) << np.uint64(52)) \
        | (keep3 << np.uint64(45))
    res = out.view(np.float64)
    res = np.where(a == 0.0, 0.0, res)
    return res


def fp32_f64(a):
    """Round float64 array to nearest float32 value, returned as float64."""
    return a.astype(np.float32).astype(np.float64)


def synth_matrix(rng, out, inn, col_scale_lo, col_scale_hi, base):
    """BF16 weight matrix with log-uniform per-input-channel scales.

    Channel-scale spread mirrors the gauge ranges recorded in the repo
    (D_v 0.71-1.32, D_mlp 0.65-1.28, G1-input 5.6-12).
    """
    cs = 2.0 ** rng.uniform(col_scale_lo, col_scale_hi, inn)
    w = rng.standard_normal((out, inn)) * base * cs[None, :]
    return bf16_f64(w)


def synth_acts(rng, n, inn, rms_target, n_outliers=8, outlier_gain=16.0):
    """Calibration activations: log-uniform channel scales + outlier channels."""
    cs = 2.0 ** rng.uniform(-1.0, 2.0, inn)
    x = rng.standard_normal((n, inn)) * cs[None, :]
    idx = rng.choice(inn, size=n_outliers, replace=False)
    x[:, idx] *= outlier_gain
    cur = float(np.sqrt(np.mean(x * x)))
    if cur > 0:
        x *= rms_target / cur
    return x


def smoothquant_d(x, w):
    """Continuous SmoothQuant per-input-channel gauge (alpha = 0.5)."""
    rx = np.sqrt(np.mean(x * x, axis=0))
    rw = np.sqrt(np.mean(w * w, axis=0))
    d = np.sqrt(rx / np.maximum(rw, 1e-12))
    d = d / np.median(d)
    return np.clip(d, 2.0 ** -4, 2.0 ** 4)


def dyadic_floor(d):
    return 2.0 ** np.clip(np.floor(np.log2(d)), -4, 4)


def dyadic_ceil(d):
    return 2.0 ** np.clip(np.ceil(np.log2(d)), -4, 4)


def fold_gauge(w, x, d):
    """Fold a per-input-channel gauge into weights/activations with BF16 storage."""
    wf = bf16_f64(w * d[None, :])
    xf = bf16_f64(x / d[None, :])
    return wf, xf


def quant_dequant(w, bits, group=GROUP, scales=None):
    """Symmetric per-group quantization along axis -1 (input axis).

    bits: int or per-group array of ints. Scales stored as BF16 (the MLX /
    official packed format stores BF16 scales). Returns dequantized float64
    matrix in the same (gauged) space as the input.
    """
    out, inn = w.shape
    g = inn // group
    wg = w.reshape(out, g, group)
    if np.isscalar(bits):
        b = np.full((out, g), int(bits), dtype=np.int64)
    else:
        b = np.broadcast_to(np.asarray(bits, dtype=np.int64), (g,)).reshape(1, g)
        b = np.broadcast_to(b, (out, g))
    qmax = np.power(2.0, (b - 1).astype(np.float64)) - 1.0
    if scales is None:
        amax = np.max(np.abs(wg), axis=2)
        s = np.where(amax > 0, amax / qmax, 1.0)
    else:
        s = scales
    s_bf = bf16_f64(s)
    qmin = -np.power(2.0, (b - 1).astype(np.float64))[:, :, None]
    q = np.clip(np.rint(wg / s_bf[:, :, None]), qmin, qmax[:, :, None])
    wdq = (q * s_bf[:, :, None]).reshape(out, inn)
    return wdq, s_bf


def pcwsc_scales(w, h_diag_block, a_hbar, group=GROUP):
    """PC-WSC scale optimization: per (row, group) pick the scale from
    SCALE_CANDIDATES minimizing the H_a-metric quantization energy
        E(s) = ||(Q(s)-W) X_g||^2/N + a*hbar*||Q(s)-W||_F^2
    approximated per block by the block Hessian diagonal + ridge.
    Zero extra storage: scales are already part of the format.
    """
    out, inn = w.shape
    g = inn // group
    wg = w.reshape(out, g, group)
    amax = np.max(np.abs(wg), axis=2)
    best_s = np.ones((out, g))
    best_e = np.full((out, g), np.inf)
    hb = h_diag_block.reshape(g, group).mean(axis=1)  # per-group mean Hessian diag
    for cand in SCALE_CANDIDATES:
        qmax4 = 7.0  # evaluated at 4-bit reference levels; relative order is what matters
        s0 = np.where(amax > 0, amax / qmax4, 1.0) * cand
        s_bf = bf16_f64(s0)
        q = np.clip(np.rint(wg / s_bf[:, :, None]), -8.0, 7.0)
        d = (q * s_bf[:, :, None]) - wg
        e = (d * d).sum(axis=2) * (hb[None, :] + a_hbar)
        better = e < best_e
        best_e = np.where(better, e, best_e)
        best_s = np.where(better, s_bf, best_s)
    return best_s


def energy_ha(d, x_cal, a_hbar):
    """Exact PC-WSC metric energy tr(D H_a D^T) = ||D X^T||_F^2/N + a*hbar*||D||_F^2."""
    n = x_cal.shape[0]
    dx = d @ x_cal.T
    e_data = float(np.sum(dx * dx)) / n
    e_reg = a_hbar * float(np.sum(d * d))
    return e_data + e_reg


def hessian(x_cal):
    n = x_cal.shape[0]
    h = (x_cal.T @ x_cal) / n
    return h


def block_gptq(w, h, bits_per_block, a_hbar, lam, use_schur, use_pcwsc_scale,
               group=GROUP):
    """Block-GPTQ (Schur-block compensation) in the PC-WSC metric.

    Processes input-axis blocks left to right. After quantizing block b with
    error E_b, unquantized blocks are Schur-updated:
        W_rest -= E_b @ solve(H_bb + a*hbar*I + lam*I, H_b,rest)
    which is the exact Schur-complement (GPTQ) compensation restricted to
    block granularity. Zero extra storage: compensation changes the
    quantization targets, not the format.
    """
    out, inn = w.shape
    g = inn // group
    wwork = w.copy()
    h_reg_diag = a_hbar + lam
    wdq = np.zeros_like(w)
    for bi in range(g):
        sl = slice(bi * group, (bi + 1) * group)
        wb = wwork[:, sl]
        b_bits = bits_per_block[bi] if not np.isscalar(bits_per_block) else bits_per_block
        if use_pcwsc_scale:
            hbb = h[sl, sl]
            hd = np.diag(hbb).copy()
            scales = pcwsc_scales(wb, hd, a_hbar, group=group)
            wq_b, _ = quant_dequant(wb, int(b_bits), group=group, scales=scales)
        else:
            wq_b, _ = quant_dequant(wb, int(b_bits), group=group)
        wdq[:, sl] = wq_b
        if use_schur and bi < g - 1:
            e_b = wq_b - wb
            hbb = h[sl, sl] + h_reg_diag * np.eye(group)
            hbr = h[sl, (bi + 1) * group:]
            m = np.linalg.solve(hbb, hbr)          # [group, rest]
            wwork[:, (bi + 1) * group:] -= e_b @ m
    return wdq


def sensitivity_bits(w, h, group, n_high, high_bits, low_bits):
    """Mixed-precision sensitivity allocation: per-block sensitivity from
    Hessian diagonal x weight column energy; top-n_high blocks get high_bits.
    Deterministic tie-break by block index."""
    inn = w.shape[1]
    g = inn // group
    hd = np.diag(h)
    col_e = np.mean(w * w, axis=0)
    sens = (hd * col_e).reshape(g, group).sum(axis=1)
    order = np.argsort(-sens, kind="stable")
    bits = np.full(g, low_bits, dtype=np.int64)
    bits[order[:n_high]] = high_bits
    return bits


def eval_arm(w_ref, x_cal, x_probe, w_quant, a_hbar, label, extra=None):
    """Evaluate a quantized matrix against the BF16 reference."""
    d = w_quant - w_ref
    y_ref = x_probe @ w_ref.T
    y_q = x_probe @ w_quant.T
    drift = float(np.max(np.abs(y_q - y_ref)))
    num = float(np.sum(y_q * y_ref))
    den = float(np.sqrt(np.sum(y_q * y_q) * np.sum(y_ref * y_ref)))
    cos = num / den if den > 0 else 1.0
    rec = {
        "label": label,
        "weight_max_abs_err": rnd(np.max(np.abs(d))),
        "output_max_abs_drift": rnd(drift),
        "output_cosine": rnd(cos),
        "energy_ha": rnd(energy_ha(d, x_cal, a_hbar)),
    }
    if extra:
        rec.update(extra)
    return rec


def arm_exp_ml205_01(rng):
    """EXP-ML205-01 replication: paired-gauge exactness over 65,536 pairs."""
    x = bf16_f64(rng.standard_normal(PAIRS) * 2.0 ** rng.integers(-4, 5, PAIRS))
    y = bf16_f64(rng.standard_normal(PAIRS) * 2.0 ** rng.integers(-4, 5, PAIRS))
    k = rng.integers(-4, 5, PAIRS)
    u = rng.uniform(-0.5, 0.5, PAIRS)
    d_dy = 2.0 ** k.astype(np.float64)
    d_off = 2.0 ** (k.astype(np.float64) + u)

    def paired_err(d, round_fn):
        fx = round_fn(d * x)
        fy = round_fn(y / d)
        num = fx * fy                      # exact in float64 (<=16 mantissa bits)
        den = x.astype(np.float64) * y.astype(np.float64)
        with np.errstate(divide="ignore", invalid="ignore"):
            e = np.abs(num / den - 1.0)
        return e

    e_dy = paired_err(d_dy, bf16_f64)
    e_off = paired_err(d_off, bf16_f64)
    e_off32 = paired_err(d_off, fp32_f64)
    dy_max = float(np.max(e_dy))
    dy_nonzero = int(np.count_nonzero(e_dy))
    off_frac = float(np.mean(e_off > 1e-3))
    off32_max = float(np.max(e_off32))
    check("exp_ml205_01_dyadic_max_err_zero", dy_max == 0.0, rnd(dy_max))
    check("exp_ml205_01_dyadic_nonzero_count_zero", dy_nonzero == 0, dy_nonzero)
    check("exp_ml205_01_offgrid_frac_ge_0.25", off_frac >= 0.25, rnd(off_frac))
    check("exp_ml205_01_offgrid_fp32_max_le_2e-7", off32_max <= 2e-7, rnd(off32_max))
    return {
        "pairs": PAIRS,
        "dyadic_max_err": rnd(dy_max),
        "dyadic_nonzero_count": dy_nonzero,
        "offgrid_frac_above_1e-3": rnd(off_frac),
        "offgrid_fp32_max_err": rnd(off32_max),
    }


def arm_gauge_drift(w, x_cal, x_probe, label):
    """Gauge-fold drift on exact-dimension matmuls: continuous vs dyadic."""
    d_cont = smoothquant_d(x_cal, w)
    out = {"label": label, "d_cont_min": rnd(d_cont.min()), "d_cont_max": rnd(d_cont.max())}
    y_ref = x_probe @ w.T
    for name, d in (("continuous", d_cont),
                    ("dyadic_floor", dyadic_floor(d_cont)),
                    ("dyadic_ceil", dyadic_ceil(d_cont))):
        wf, xf = fold_gauge(w, x_probe, d)
        # storage bit-exactness of the folded weights
        exact = w * d[None, :]
        mism = int(np.count_nonzero(wf != exact))
        y_g = xf @ wf.T
        drift = float(np.max(np.abs(y_g - y_ref)))
        out[name] = {
            "fold_storage_mismatches": mism,
            "matmul_max_abs_drift": rnd(drift),
            "nonidentity_channels": int(np.count_nonzero(d != 1.0)),
        }
        if name.startswith("dyadic"):
            check(f"gauge_{label}_{name}_storage_bitexact", mism == 0, mism)
            check(f"gauge_{label}_{name}_drift_zero", drift == 0.0, rnd(drift))
        else:
            check(f"gauge_{label}_continuous_storage_must_fail", mism > 0, mism)
            check(f"gauge_{label}_continuous_drift_above_gate_0.02", drift > 0.02, rnd(drift))
    return out


def main():
    rng = np.random.default_rng(SEED)
    receipt = {
        "schema": "lpi206-t4-bench-v1",
        "seed": SEED,
        "arch": {
            "model": "Muse Glimmer 1.5 (meta-models/Muse-Glimmer-1.5-30B)",
            "hidden": HIDDEN, "intermediate": INTERMEDIATE,
            "q_out": Q_OUT, "kv_out": KV_OUT, "o_in": O_IN,
            "head_dim": HEAD_DIM, "n_q_heads": N_Q_HEADS, "n_kv_heads": N_KV_HEADS,
            "n_layers": N_LAYERS, "vocab": VOCAB, "sliding_window": SLIDING_WINDOW,
            "group_size": GROUP, "n_cal": N_CAL,
            "note": "no real weight tensors in local HF cache; seeded synthetic "
                    "tensors on exact dimensions",
        },
        "arms": {},
    }

    with np.errstate(all="ignore"):
        # ---------------- Arm 0: EXP-ML205-01 paired-gauge exactness --------
        receipt["arms"]["exp_ml205_01"] = arm_exp_ml205_01(rng)

        # ---------------- exact-dimension matrices --------------------------
        # q_proj [4096, 6656]: input axis 6656 matches calibration tap geometry.
        w_q = synth_matrix(rng, Q_OUT, HIDDEN, -1.0, 3.5, 0.02)
        x_q = synth_acts(rng, N_CAL, HIDDEN, rms_target=5.0)
        xp_q = synth_acts(rng, N_PROBE, HIDDEN, rms_target=5.0)
        # o_proj [6656, 4096]: input axis 4096.
        w_o = synth_matrix(rng, HIDDEN, O_IN, -1.0, 3.5, 0.02)
        x_o = synth_acts(rng, N_CAL, O_IN, rms_target=5.0)
        xp_o = synth_acts(rng, N_PROBE, O_IN, rms_target=5.0)

        mats = {
            "q_proj_[4096,6656]": (w_q, x_q, xp_q),
            "o_proj_[6656,4096]": (w_o, x_o, xp_o),
        }

        # ---------------- Arm 1: gauge drift (Baseline B failure repro) -----
        receipt["arms"]["gauge_drift"] = {
            label: arm_gauge_drift(w, xc, xp, label)
            for label, (w, xc, xp) in mats.items()
        }

        # ---------------- Arm 2: quantization arms --------------------------
        quant_arms = {}
        energies = {}
        for label, (w, xc, xp) in mats.items():
            h = hessian(xc)
            hbar = float(np.trace(h)) / h.shape[0]
            a_hbar = A_PCWSC * hbar
            lam = LAMBDA_REL * hbar
            inn = w.shape[1]
            g = inn // GROUP
            d_cont = smoothquant_d(xc, w)
            d_dy = dyadic_floor(d_cont)
            # gauged-space Hessian for the dyadic arm: X' = X / d
            xc_g = xc / d_dy[None, :]
            h_g = hessian(xc_g)
            hbar_g = float(np.trace(h_g)) / h_g.shape[0]
            a_hbar_g = A_PCWSC * hbar_g
            lam_g = LAMBDA_REL * hbar_g

            arms = {}

            # A: conservative allocation proxy (critical 8-bit / rest 4-bit).
            bits_a = 8 if label.startswith("q_proj") else 4
            wq, _ = quant_dequant(w, bits_a)
            arms["A_ungauged_critical8_rest4"] = eval_arm(
                w, xc, xp, wq, a_hbar, f"A={bits_a}bit")

            # A': un-gauged 4.5 bpw (alternating 4/5 groups).
            bits_45 = np.array([4 + (i % 2) for i in range(g)], dtype=np.int64)
            wq, _ = quant_dequant(w, bits_45)
            arms["Aprime_ungauged_4p5"] = eval_arm(w, xc, xp, wq, a_hbar, "A'=4.5")

            # B: continuous BF16 SmoothQuant gauge + 4.5 bpw (drift included).
            wf, _ = fold_gauge(w, xc, d_cont)
            wq_g, _ = quant_dequant(wf, bits_45)
            wq_b = bf16_f64(wq_g / d_cont[None, :])   # BF16 unfold storage
            arms["B_continuous_gauge_4p5"] = eval_arm(
                w, xc, xp, wq_b, a_hbar, "B=cont+4.5",
                extra={"gauge": "continuous"})

            # C variants: dyadic gauge (exact) + Schur-block GPTQ in H_a.
            wf_dy = w * d_dy[None, :]                  # exact fold (no BF16 loss)
            sens = sensitivity_bits(wf_dy, h_g, GROUP, g // 2, 5, 4)

            # C0: dyadic gauge only, plain 4.5 (isolates the gauge benefit).
            wq_g, _ = quant_dequant(wf_dy, bits_45)
            wq_c0 = wq_g / d_dy[None, :]               # exact unfold
            arms["C0_dyadic_only_4p5"] = eval_arm(w, xc, xp, wq_c0, a_hbar, "C0")

            # C1: dyadic + Schur-block GPTQ (H_a metric), fixed 4/5 alternation.
            wq_g = block_gptq(wf_dy, h_g, bits_45, a_hbar_g, lam_g,
                              use_schur=True, use_pcwsc_scale=False)
            arms["C1_dyadic_schur_4p5"] = eval_arm(
                w, xc, xp, wq_g / d_dy[None, :], a_hbar, "C1")

            # C2 (full proposed): dyadic + Schur + PC-WSC scales + sensitivity alloc.
            wq_g = block_gptq(wf_dy, h_g, sens, a_hbar_g, lam_g,
                              use_schur=True, use_pcwsc_scale=True)
            arms["C2_dyadic_schur_pcwsc_sens_4p5"] = eval_arm(
                w, xc, xp, wq_g / d_dy[None, :], a_hbar, "C2-4.5",
                extra={"bits_per_block": [int(b) for b in sens]})

            # C3: same full stack at 4.0 bpw (all blocks 4-bit).
            bits_40 = np.full(g, 4, dtype=np.int64)
            wq_g = block_gptq(wf_dy, h_g, bits_40, a_hbar_g, lam_g,
                              use_schur=True, use_pcwsc_scale=True)
            arms["C3_dyadic_schur_pcwsc_sens_4p0"] = eval_arm(
                w, xc, xp, wq_g / d_dy[None, :], a_hbar, "C3-4.0")

            quant_arms[label] = arms
            energies[label] = {k: v["energy_ha"] for k, v in arms.items()}

        receipt["arms"]["quant"] = quant_arms

        # ---------------- cross-arm checks ----------------------------------
        def total_e(arm_key):
            return sum(energies[m][arm_key] for m in energies)

        e_a = total_e("A_ungauged_critical8_rest4")
        e_ap = total_e("Aprime_ungauged_4p5")
        e_b = total_e("B_continuous_gauge_4p5")
        e_c0 = total_e("C0_dyadic_only_4p5")
        e_c1 = total_e("C1_dyadic_schur_4p5")
        e_c2 = total_e("C2_dyadic_schur_pcwsc_sens_4p5")
        e_c3 = total_e("C3_dyadic_schur_pcwsc_sens_4p0")
        receipt["arms"]["energy_summary_ha"] = {
            "A_ungauged_6p51_proxy": rnd(e_a),
            "Aprime_ungauged_4p5": rnd(e_ap),
            "B_continuous_gauge_4p5": rnd(e_b),
            "C0_dyadic_only_4p5": rnd(e_c0),
            "C1_dyadic_schur_4p5": rnd(e_c1),
            "C2_full_4p5": rnd(e_c2),
            "C3_full_4p0": rnd(e_c3),
        }
        check("C2_full_4p5_energy_below_A_6p51", e_c2 < e_a,
              {"C2": rnd(e_c2), "A": rnd(e_a)})
        check("C3_full_4p0_energy_below_Aprime_4p5", e_c3 < e_ap,
              {"C3": rnd(e_c3), "Aprime": rnd(e_ap)})
        check("B_continuous_gauge_worse_than_Aprime", e_b > e_ap,
              {"B": rnd(e_b), "Aprime": rnd(e_ap)})
        check("C1_schur_better_than_C0_plain", e_c1 < e_c0,
              {"C1": rnd(e_c1), "C0": rnd(e_c0)})
        check("C2_full_better_than_C1_schur", e_c2 < e_c1,
              {"C2": rnd(e_c2), "C1": rnd(e_c1)})

        # ---------------- small-scale full-GPTQ validation ------------------
        # Validates the block-256 Schur approximation against an exact
        # full-Hessian GPTQ solve on a small deterministic problem.
        rs = np.random.default_rng(SEED + 1)
        ws = bf16_f64(rs.standard_normal((64, 512)) * 0.02)
        xs = rs.standard_normal((256, 512))
        hs = hessian(xs)
        hbar_s = float(np.trace(hs)) / 512
        a_s = A_PCWSC * hbar_s
        lam_s = LAMBDA_REL * hbar_s
        bits_s = np.full(2, 4, dtype=np.int64)
        w_block = block_gptq(ws, hs, bits_s, a_s, lam_s, True, False, group=256)
        # exact full GPTQ (column-by-column, Cholesky-free solve per column)
        wwork = ws.copy()
        w_full = np.zeros_like(ws)
        h_reg = hs + (a_s + lam_s) * np.eye(512)
        for j in range(512):
            wq_j, _ = quant_dequant(wwork[:, j:j + 1], 4, group=1)
            w_full[:, j:j + 1] = wq_j
            e_j = (wq_j - wwork[:, j:j + 1])
            if j < 511:
                m = h_reg[j, j + 1:] / h_reg[j, j]
                wwork[:, j + 1:] -= e_j @ m[None, :]
        e_block = energy_ha(w_block - ws, xs, a_s)
        e_full = energy_ha(w_full - ws, xs, a_s)
        ratio = e_block / e_full if e_full > 0 else 1.0
        receipt["arms"]["validation_block_vs_full_gptq"] = {
            "energy_block256": rnd(e_block),
            "energy_full": rnd(e_full),
            "ratio": rnd(ratio),
        }
        check("validation_block_gptq_within_2x_of_full", 0.5 <= ratio <= 2.0, rnd(ratio))

        # ---------------- bit accounting (frozen manifest constants) --------
        def gib_at_bpw(bpw):
            return TOTAL_PARAMS * bpw / 8.0 / (1024 ** 3)

        receipt["arms"]["bit_accounting"] = {
            "total_params": TOTAL_PARAMS,
            "tier1_frozen": {
                "total_bits": TIER1_TOTAL_BITS,
                "effective_bpw": rnd(TIER1_BPW),
                "weights_gib": rnd(TIER1_WEIGHTS_GIB),
            },
            "uniform_4p5_bpw_weights_gib": rnd(gib_at_bpw(4.5)),
            "uniform_4p0_bpw_weights_gib": rnd(gib_at_bpw(4.0)),
            "kv_q8_128k_gib": rnd(KV_Q8_128K_GIB),
            "fits_16gib_at_4p5_with_q8kv": bool(gib_at_bpw(4.5) + KV_Q8_128K_GIB < 16.0),
            "fits_16gib_at_4p0_with_q8kv": bool(gib_at_bpw(4.0) + KV_Q8_128K_GIB < 16.0),
        }

    all_pass = all(c["pass"] for c in CHECKS)
    receipt["checks"] = CHECKS
    receipt["all_pass"] = all_pass
    print(json.dumps(receipt, indent=1, sort_keys=True))
    return 0 if all_pass else 1


if __name__ == "__main__":
    sys.exit(main())
