#!/usr/bin/env python3
"""flash-pc-e8-bayt · Task 2 independent probe: E8 / H128 + null-code codec repair.

ZERO shared code with astra_phase.py / cartridge.py: written from scratch from the
mathematics in ASTRA_ULTRA_PC_DAG_PHASE_E8.md sections B1-B4 (E8 root system in the
D8 + half-integer convention, Sylvester Hadamards, pooled least-squares shared scale,
null-code prefix-sum repair, pooled-chi_8 shrinkage law). CPU only, NumPy only.
NO bare asserts: every check is recorded through check() into the JSON receipt.

Codec model (B3): 128 coordinates = 16 blocks of 8. Mix y = M x with orthogonal M
(paired H64+H64 or full H128). Per block choose the best unit E8 root r_i
(score z_i = x_i . r_i >= 0, roots come in +/- pairs so max dot = max |dot|).
Shared least-squares radius d = sum(z)/16 stored in float16 (18 bytes per 128 dims:
2 bytes scale + 16 root indices). Null-code repair (B3 upgrade 2): reserve root index
240 for the zero vector, sort scores, pick k maximizing prefix-sum^2/k, d = S_k/k on
the winners only.
"""
import json
import math
from decimal import Decimal, getcontext
from fractions import Fraction

import numpy as np

CHECKS = []


def check(name, ok, detail=""):
    CHECKS.append({"name": name, "pass": bool(ok), "detail": str(detail)[:300]})


# ---------------------------------------------------------------- E8 + Hadamard
def e8_unit_roots():
    """240 unit-norm roots of E8 in the D8 + (D8 + 1/2*1) convention, divided by sqrt(2).
    Type A: +-e_i +-e_j (112). Type B: (+-1/2)^8 with even minus parity (128)."""
    roots = []
    for i in range(8):
        for j in range(i + 1, 8):
            for si in (1.0, -1.0):
                for sj in (1.0, -1.0):
                    v = np.zeros(8)
                    v[i] = si
                    v[j] = sj
                    roots.append(v / math.sqrt(2.0))
    for mask in range(256):
        signs = np.array([1.0 if (mask >> b) & 1 == 0 else -1.0 for b in range(8)])
        if int(np.sum(signs < 0)) % 2 == 0:
            roots.append(signs * 0.5 / math.sqrt(2.0))
    R = np.array(roots)
    check("e8_root_count", R.shape[0] == 240, f"got {R.shape[0]}")
    nrm = np.linalg.norm(R, axis=1)
    check("e8_roots_unit", np.allclose(nrm, 1.0, atol=1e-14), f"max dev {np.max(np.abs(nrm-1)):.2e}")
    # root system closed under reflection: spot-check |<r, r'>| ∈ {0, 1/2, 1} for unit roots
    G = R @ R.T
    vals = np.unique(np.round(np.abs(G), 12))
    check("e8_root_inner_products", set(vals.tolist()) <= {0.0, 0.5, 1.0}, f"vals={vals.tolist()}")
    return R


def sylvester_hadamard(n):
    """Normalized Sylvester Hadamard H_n = W_n / sqrt(n), H_1 = [1]."""
    H = np.array([[1.0]])
    while H.shape[0] < n:
        H = np.block([[H, H], [H, -H]]) / math.sqrt(2.0)
    check(f"hadamard_{n}_orthogonal", np.allclose(H @ H.T, np.eye(n), atol=1e-12),
          f"max dev {np.max(np.abs(H@H.T - np.eye(n))):.2e}")
    return H


# ---------------------------------------------------------------- codec
def codec_batch(X, M, R, null_code=False, fp16_scale=True):
    """Encode/decode a batch X (N,128) with mixing matrix M (128,128) and root table R (240,8).
    Returns dict of per-block quantities (all float64 unless noted)."""
    N = X.shape[0]
    Y = X @ M.T                       # mix (row convention: Y = X M^T)
    chunks = Y.reshape(N, 16, 8)
    dots = chunks @ R.T               # (N,16,240)
    best = np.argmax(dots, axis=-1)   # (N,16)
    z = np.take_along_axis(dots, best[..., None], axis=-1)[..., 0]   # (N,16) >= 0
    oriented = R[best]                # (N,16,8)
    energy = np.sum(chunks ** 2, axis=(1, 2))     # ||x||^2 (orthogonal mix)
    if not null_code:
        d = z.sum(axis=1) / 16.0
        if fp16_scale:
            d = d.astype(np.float16).astype(np.float64)
        xhat_chunks = d[:, None, None] * oriented
        alpha_ideal = (z.sum(axis=1) ** 2) / (16.0 * energy)
        k_chosen = np.full(N, 16)
    else:
        order = np.argsort(-z, axis=1)             # descending
        zs = np.take_along_axis(z, order, axis=1)
        S = np.cumsum(zs, axis=1)                  # prefix sums S_k, k=1..16
        ks = np.arange(1, 17)
        vals = S ** 2 / ks                          # (N,16)
        k_idx = np.argmax(vals, axis=1)             # 0-based; empty choice scores 0 <= vals
        k_chosen = k_idx + 1
        # empty choice (k=0) scores 0; vals >= 0 so argmax already prefers any positive k
        d = np.where(k_chosen > 0, S[np.arange(N), k_idx] / np.maximum(k_chosen, 1), 0.0)
        if fp16_scale:
            d = d.astype(np.float16).astype(np.float64)
        win = (np.arange(16)[None, :] < k_chosen[:, None])   # in SORTED position space
        # apply the winner mask in sorted space, then invert the permutation
        oriented_sorted = np.take_along_axis(oriented, order[:, :, None], axis=1)
        xhat_sorted = np.where(win[:, :, None], d[:, None, None] * oriented_sorted, 0.0)
        inv_order = np.argsort(order, axis=1)
        xhat_chunks = np.take_along_axis(xhat_sorted, inv_order[:, :, None], axis=1)
        alpha_ideal = np.where(k_chosen > 0,
                               S[np.arange(N), k_idx] ** 2 / (np.maximum(k_chosen, 1) * energy), 0.0)
    xhat = xhat_chunks.reshape(N, 128) @ M         # decode: X = Y M (M orthogonal)
    nmse = np.sum((X - xhat) ** 2, axis=1) / energy
    slope = np.sum(X * xhat, axis=1) / energy
    return {"z": z, "d": d, "alpha_ideal": alpha_ideal, "nmse": nmse, "slope": slope,
            "k_chosen": k_chosen, "xhat": xhat, "energy": energy, "best": best}


# ---------------------------------------------------------------- experiments
def exp_impulses(R, H64, H128):
    """All 128 coordinate impulses through paired-H64 and H128, with/without null code."""
    M_pair = np.zeros((128, 128))
    M_pair[:64, :64] = H64
    M_pair[64:, 64:] = H64
    out = {}
    X = np.eye(128)
    for name, M in (("paired_H64", M_pair), ("H128", H128)):
        for null in (False, True):
            r = codec_batch(X, M, R, null_code=null)
            key = f"{name}{'_null' if null else '_shared'}"
            out[key] = {
                "alpha_min": float(r["alpha_ideal"].min()), "alpha_max": float(r["alpha_ideal"].max()),
                "alpha_mean": float(r["alpha_ideal"].mean()),
                "d_min": float(r["d"].min()), "d_max": float(r["d"].max()),
                "nmse_min": float(r["nmse"].min()), "nmse_max": float(r["nmse"].max()),
                "slope_min": float(r["slope"].min()), "slope_max": float(r["slope"].max()),
                "k_min": int(r["k_chosen"].min()), "k_max": int(r["k_chosen"].max()),
                "z_nonzero_count_min": int((r["z"] > 1e-12).sum(axis=1).min()),
                "z_nonzero_count_max": int((r["z"] > 1e-12).sum(axis=1).max()),
                "z_nonzero_value": float(r["z"][r["z"] > 1e-12].mean()) if (r["z"] > 1e-12).any() else 0.0,
            }
    # report values (B3 table): paired H64 shared: alpha .5, stored d .1767578125,
    # decoded slope .4999465942, NMSE .5000000057; H128: alpha 1, d .25, NMSE 2.93e-16
    p = out["paired_H64_shared"]
    check("impulse_pairedH64_alpha_half", abs(p["alpha_mean"] - 0.5) < 1e-12 and p["alpha_min"] > 0.4999999,
          f"alpha_mean={p['alpha_mean']:.15f}")
    check("impulse_pairedH64_eight_scores", p["z_nonzero_count_min"] == 8 and p["z_nonzero_count_max"] == 8,
          f"nonzero chunks per impulse: {p['z_nonzero_count_min']}..{p['z_nonzero_count_max']}")
    check("impulse_pairedH64_score_value", abs(p["z_nonzero_value"] - 1.0 / math.sqrt(8)) < 1e-12,
          f"z={p['z_nonzero_value']:.15f} vs 1/sqrt(8)={1/math.sqrt(8):.15f}")
    check("impulse_pairedH64_d_fp16", abs(p["d_max"] - 0.1767578125) < 1e-15,
          f"d_fp16={p['d_max']:.10f} (ideal sqrt(2)/8={math.sqrt(2)/8:.10f})")
    check("impulse_pairedH64_slope", abs(p["slope_max"] - 0.4999465942) < 1e-6,
          f"slope={p['slope_max']:.10f}")
    check("impulse_pairedH64_nmse", abs(p["nmse_max"] - 0.5000000057) < 1e-6,
          f"nmse={p['nmse_max']:.10f}")
    h = out["H128_shared"]
    check("impulse_H128_alpha_one", abs(h["alpha_mean"] - 1.0) < 1e-12, f"alpha_mean={h['alpha_mean']:.15f}")
    check("impulse_H128_sixteen_scores", h["z_nonzero_count_min"] == 16 and h["z_nonzero_count_max"] == 16,
          f"nonzero={h['z_nonzero_count_min']}..{h['z_nonzero_count_max']}")
    check("impulse_H128_score_quarter", abs(h["z_nonzero_value"] - 0.25) < 1e-12, f"z={h['z_nonzero_value']:.15f}")
    check("impulse_H128_d_quarter", abs(h["d_max"] - 0.25) < 1e-15, f"d={h['d_max']:.10f}")
    check("impulse_H128_nmse_tiny", h["nmse_max"] < 1e-12, f"nmse_max={h['nmse_max']:.3e}")
    pn = out["paired_H64_null"]
    check("impulse_pairedH64_null_alpha_one", abs(pn["alpha_mean"] - 1.0) < 1e-12,
          f"alpha_mean={pn['alpha_mean']:.15f}")
    check("impulse_pairedH64_null_k8", pn["k_min"] == 8 and pn["k_max"] == 8,
          f"k={pn['k_min']}..{pn['k_max']}")
    check("impulse_pairedH64_null_nmse_small", pn["nmse_max"] < 1e-3,
          f"nmse_max={pn['nmse_max']:.3e} (fp16 scale rounding only)")
    hn = out["H128_null"]
    check("impulse_H128_null_k16", hn["k_min"] == 16 and hn["k_max"] == 16,
          f"k={hn['k_min']}..{hn['k_max']} (equal scores -> k=16 = shared)")
    return out


def exp_parity(R, H64):
    """B1/B2 parity forensics: chunk even-parity of H64 columns, row-sign randomization
    (lattices.py orientation), input-sign orientation (WGSL), and the even-parity repair."""
    out = {}
    # plain Sylvester: every 8-chunk of every column must be an exact type-B root direction
    odd = 0
    root_exact = 0
    for j in range(64):
        col = H64[:, j]
        for c in range(8):
            chunk = col[8 * c:8 * c + 8]
            if int(np.sum(chunk < 0)) % 2 == 1:
                odd += 1
            u = chunk / np.linalg.norm(chunk)
            if np.max(np.abs(R @ u)) > 1 - 1e-12:
                root_exact += 1
    out["plain_odd_chunks"] = odd
    out["plain_root_exact_chunks"] = root_exact
    check("parity_plain_512_even", odd == 0, f"odd={odd}/512")
    check("parity_plain_512_root_exact", root_exact == 512, f"root_exact={root_exact}/512")
    # row-sign randomization (output-signed orientation, lattices.py: signs[:,None]*H)
    rng = np.random.default_rng(20260401)
    s = np.where(rng.random(64) > 0.5, 1.0, -1.0)
    M = s[:, None] * H64
    odd_row = 0
    band_parity = []
    for c in range(8):
        band_parity.append(int(np.sum(s[8 * c:8 * c + 8] < 0)) % 2)
    for j in range(64):
        col = M[:, j]
        for c in range(8):
            if int(np.sum(col[8 * c:8 * c + 8] < 0)) % 2 == 1:
                odd_row += 1
    out["rowsign_odd_chunks"] = odd_row
    out["rowsign_band_parity"] = band_parity
    check("parity_rowsign_multiple_of_64", odd_row % 64 == 0,
          f"odd={odd_row} (column-independent band parity -> multiple of 64)")
    check("parity_rowsign_matches_bands", odd_row == 64 * sum(band_parity),
          f"odd={odd_row} vs 64*sum(bands)={64*sum(band_parity)}")
    # input-signed orientation (WGSL: H D_s x): global sign per column, parity invariant
    Min = H64 * s[None, :]
    odd_in = 0
    for j in range(64):
        col = Min[:, j]
        for c in range(8):
            if int(np.sum(col[8 * c:8 * c + 8] < 0)) % 2 == 1:
                odd_in += 1
    out["inputsign_odd_chunks"] = odd_in
    check("parity_inputsign_0_odd", odd_in == 0, f"odd={odd_in}/512 (input signs are safe)")
    # even-parity repair: s[8c+7] = product of the first seven signs in each band
    s_rep = s.copy()
    for c in range(8):
        s_rep[8 * c + 7] = float(np.prod(s_rep[8 * c:8 * c + 7]))
    M_rep = s_rep[:, None] * H64
    odd_rep = 0
    for j in range(64):
        col = M_rep[:, j]
        for c in range(8):
            if int(np.sum(col[8 * c:8 * c + 8] < 0)) % 2 == 1:
                odd_rep += 1
    out["repaired_odd_chunks"] = odd_rep
    check("parity_repair_0_odd", odd_rep == 0, f"odd={odd_rep}/512 after even-parity repair")
    check("parity_repair_orthogonal", np.allclose(M_rep @ M_rep.T, np.eye(64), atol=1e-12),
          "repaired matrix still orthogonal")
    return out


def exp_alpha16(R):
    """B4 pooled-chi_8 law: exact constant, certified alpha_16 interval, Monte Carlo."""
    getcontext().prec = 50
    PI = Decimal("3.14159265358979323846264338327950288419716939937510")
    a1 = Decimal("0.84960492575058079908")
    a2 = Decimal("0.72329201492633945126")
    chi8 = Decimal(11025) * PI / Decimal(36864)     # (E R)^2 / 8 for R ~ chi_8
    # exact rational identity: (E R)^2/8 = 1225*pi/4096 = 11025*pi/36864
    check("chi8_rational_identity", Fraction(1225, 4096) == Fraction(11025, 36864),
          "1225/4096 == 11025/36864")
    ER_gamma = math.sqrt(2.0) * math.gamma(4.5) / math.gamma(4.0)
    check("chi8_gamma_value", abs(ER_gamma ** 2 / 8 - 11025 * math.pi / 36864) < 1e-15,
          f"(ER)^2/8={ER_gamma**2/8:.17f} vs 11025pi/36864={11025*math.pi/36864:.17f}")

    def alpha_m(m):
        mD = Decimal(m)
        return a2 / mD + (mD - 1) / mD * chi8 * a1 * a1

    a16 = alpha_m(16)
    a8 = alpha_m(8)
    ainf = chi8 * a1 * a1
    lo = Decimal("0.68102157613605505264")
    hi = Decimal("0.68102157613605505265")
    # a1/a2 inputs carry 20 significant digits, so the comparison is meaningful to ~1e-20
    tol_in = Decimal("1e-20")
    check("alpha16_certified_interval", lo - tol_in <= a16 <= hi + tol_in,
          f"alpha16={a16} (interval [{lo}, {hi}] to input precision 1e-20)")
    check("alpha16_19sig_digits", abs(float(a16) - 0.68102157613605505) < 1e-17,
          f"alpha16={float(a16):.17f}")
    check("alpha8_report", abs(float(a8) - 0.68383960538874067921) < 1e-17, f"alpha8={float(a8):.17f}")
    check("alphainf_report", abs(float(ainf) - 0.67820354688336942606) < 1e-17, f"ainf={float(ainf):.17f}")
    check("inv_alpha16_report", abs(float(1 / a16) - 1.46838225842086855) < 1e-14,
          f"1/alpha16={float(1/a16):.17f}")
    check("inv_sqrt_alpha16_report", abs(float(1 / a16.sqrt()) - 1.21176823626503288) < 1e-14,
          f"1/sqrt(alpha16)={float(1/a16.sqrt()):.17f}")
    f32 = float(np.float32(0.6801))
    check("float32_06801_value", abs(f32 - 0.6801000237464905) < 1e-16, f"float32(0.6801)={f32:.17f}")
    gap = float(a16) - f32
    check("alpha16_gap_positive", 0.0009 < gap < 0.0010, f"gap={gap:.15f}")
    beta_patch = float(np.float32(1.4704))
    dF_exact = (1 - float(a16)) / (2 * float(a16)) * 2.0     # sigma_0^2 = 2
    dF_patch = (1 - f32) / (2 * f32) * 2.0
    out = {"alpha16": str(a16), "alpha8": str(a8), "alpha_inf": str(ainf),
           "chi8_constant": str(chi8), "float32_0.6801": f32, "gap": gap,
           "beta_mean_exact": float(1 / a16), "beta_patch_1.4704f": beta_patch,
           "deltaF_exact_sigma0sq2": dF_exact, "deltaF_patch_sigma0sq2": dF_patch}

    # Monte Carlo a1, a2: c = max over 240 unit roots of u.r, u uniform on S^7
    rng = np.random.default_rng(507)
    n_samp = 1 << 20
    batch = 1 << 16
    c_sum = 0.0
    c2_sum = 0.0
    done = 0
    while done < n_samp:
        b = min(batch, n_samp - done)
        U = rng.standard_normal((b, 8))
        U /= np.linalg.norm(U, axis=1, keepdims=True)
        c = np.max(U @ R.T, axis=1)
        c_sum += float(c.sum())
        c2_sum += float((c ** 2).sum())
        done += b
    a1_mc = c_sum / n_samp
    a2_mc = c2_sum / n_samp
    # SE via batch accumulation is skipped; use conservative binomial-scale SE estimate
    out["mc_a1"] = a1_mc
    out["mc_a2"] = a2_mc
    out["mc_n"] = n_samp
    check("mc_a1_close", abs(a1_mc - float(a1)) < 5e-4, f"mc={a1_mc:.6f} certified={float(a1):.6f}")
    check("mc_a2_close", abs(a2_mc - float(a2)) < 5e-4, f"mc={a2_mc:.6f} certified={float(a2):.6f}")

    # direct pooled-codec simulation on Gaussian blocks (m=16 pools of N(0,I_8))
    H128 = sylvester_hadamard(128)
    n_pools = 1 << 18
    batch = 1 << 13
    rng = np.random.default_rng(508)
    alpha_sum = 0.0
    alpha_null_sum = 0.0
    slope_num = 0.0
    slope_den = 0.0
    done = 0
    while done < n_pools:
        b = min(batch, n_pools - done)
        X = rng.standard_normal((b, 128))
        r_shared = codec_batch(X, H128, R, null_code=False, fp16_scale=False)
        r_null = codec_batch(X, H128, R, null_code=True, fp16_scale=False)
        alpha_sum += float(r_shared["alpha_ideal"].sum())
        alpha_null_sum += float(r_null["alpha_ideal"].sum())
        slope_num += float((r_shared["d"] * r_shared["z"].sum(axis=1)).sum())
        slope_den += float(r_shared["energy"].sum())
        done += b
    mean_alpha = alpha_sum / n_pools
    mean_alpha_null = alpha_null_sum / n_pools
    slope = slope_num / slope_den
    out["pooled_mean_alpha"] = mean_alpha
    out["pooled_mean_alpha_null"] = mean_alpha_null
    out["pooled_null_gain"] = mean_alpha_null - mean_alpha
    out["pooled_regression_slope"] = slope
    out["pooled_n"] = n_pools
    check("pooled_alpha_near_certified", abs(mean_alpha - float(a16)) < 3e-4,
          f"mean={mean_alpha:.6f} certified={float(a16):.6f} n={n_pools}")
    check("pooled_slope_near_certified", abs(slope - float(a16)) < 3e-4,
          f"slope={slope:.6f}")
    check("pooled_null_weak_improvement", mean_alpha_null >= mean_alpha - 1e-12,
          f"null={mean_alpha_null:.6f} shared={mean_alpha:.6f}")
    check("pooled_null_gain_scale", 0.0005 < (mean_alpha_null - mean_alpha) < 0.003,
          f"gain={mean_alpha_null - mean_alpha:.6f} (report paired gain .00143933)")
    # per-pool weak improvement (real arithmetic): null alpha >= shared alpha for every pool
    rng = np.random.default_rng(509)
    X = rng.standard_normal((4096, 128))
    rs = codec_batch(X, H128, R, null_code=False, fp16_scale=False)
    rn = codec_batch(X, H128, R, null_code=True, fp16_scale=False)
    check("perpool_null_dominates", bool(np.all(rn["alpha_ideal"] >= rs["alpha_ideal"] - 1e-12)),
          f"min diff={float((rn['alpha_ideal'] - rs['alpha_ideal']).min()):.3e}")
    return out


def exp_synthetic_blocks(R, H64, H128):
    """Heavy-tailed and outlier-spiked synthetic LLM KV/weight blocks, 4 codecs."""
    M_pair = np.zeros((128, 128))
    M_pair[:64, :64] = H64
    M_pair[64:, 64:] = H64
    codecs = {
        "paired_H64_shared": (M_pair, False),
        "H128_shared": (H128, False),
        "paired_H64_null": (M_pair, True),
        "H128_null": (H128, True),
    }
    rng = np.random.default_rng(20270101)
    N = 20000
    regimes = {}

    def make(regime):
        if regime == "gaussian":
            X = rng.standard_normal((N, 128))
            spikes = None
        elif regime == "heavy_tailed":
            scales = rng.lognormal(0.0, 1.2, size=(N, 128))
            X = rng.standard_normal((N, 128)) * scales
            spikes = None
        elif regime == "outlier_spiked":
            X = rng.standard_normal((N, 128))
            spikes = np.zeros((N, 128), dtype=bool)
            n_sp = rng.integers(1, 4, size=N)
            for i in range(N):
                idx = rng.choice(128, size=int(n_sp[i]), replace=False)
                X[i, idx] += rng.choice([-1.0, 1.0], size=len(idx)) * rng.uniform(10.0, 50.0, size=len(idx))
                spikes[i, idx] = True
        else:  # heavy + spiked
            scales = rng.lognormal(0.0, 1.2, size=(N, 128))
            X = rng.standard_normal((N, 128)) * scales
            spikes = np.zeros((N, 128), dtype=bool)
            n_sp = rng.integers(1, 4, size=N)
            for i in range(N):
                idx = rng.choice(128, size=int(n_sp[i]), replace=False)
                X[i, idx] += rng.choice([-1.0, 1.0], size=len(idx)) * rng.uniform(10.0, 50.0, size=len(idx)) * scales[i, idx].mean()
                spikes[i, idx] = True
        return X, spikes

    for regime in ("gaussian", "heavy_tailed", "outlier_spiked", "heavy_and_spiked"):
        X, spikes = make(regime)
        regimes[regime] = {}
        for cname, (M, null) in codecs.items():
            # batched to bound memory
            agg = {"alpha": [], "nmse": [], "spike_rel": [], "top1_energy": []}
            B = 2000
            for s in range(0, N, B):
                Xb = X[s:s + B]
                r = codec_batch(Xb, M, R, null_code=null, fp16_scale=True)
                agg["alpha"].append(r["alpha_ideal"])
                agg["nmse"].append(r["nmse"])
                if spikes is not None:
                    sb = spikes[s:s + B]
                    denom = np.abs(Xb[sb])
                    rel = np.abs(r["xhat"][sb] - Xb[sb]) / np.maximum(denom, 1e-12)
                    agg["spike_rel"].append(rel)
                    # top-1% energy retention
                    thr = np.quantile(np.abs(Xb), 0.99, axis=1, keepdims=True)
                    mask = np.abs(Xb) >= thr
                    e_x = np.sum((Xb * mask) ** 2, axis=1)
                    e_xh = np.sum((r["xhat"] * mask) ** 2, axis=1)
                    agg["top1_energy"].append(e_xh / np.maximum(e_x, 1e-12))
            row = {
                "mean_alpha": float(np.mean(np.concatenate(agg["alpha"]))),
                "mean_nmse": float(np.mean(np.concatenate(agg["nmse"]))),
            }
            if spikes is not None:
                row["mean_spike_rel_err"] = float(np.mean(np.concatenate(agg["spike_rel"])))
                row["mean_top1pct_energy_retained"] = float(np.mean(np.concatenate(agg["top1_energy"])))
            regimes[regime][cname] = row
    # hypothesis checks (B3): isolated outlier loses ~half its energy under paired H64
    # with one shared scale; H128 and null-code recover it.
    g = regimes["gaussian"]
    # isotropic Gaussian: orthogonal mixing leaves chunks iid N(0,I8) either way,
    # so both mixings must give the SAME alpha (~alpha_16); differences appear only
    # on anisotropic / outlier-spiked blocks.
    check("synth_gaussian_mixings_equal",
          abs(g["H128_shared"]["mean_alpha"] - g["paired_H64_shared"]["mean_alpha"]) < 0.01,
          f"H128={g['H128_shared']['mean_alpha']:.4f} paired={g['paired_H64_shared']['mean_alpha']:.4f} (both ~ alpha_16)")
    check("synth_gaussian_alpha_near_alpha16",
          abs(g["H128_shared"]["mean_alpha"] - 0.68102) < 0.01,
          f"gaussian mean alpha={g['H128_shared']['mean_alpha']:.4f}")
    o = regimes["outlier_spiked"]
    check("synth_spike_paired_loses_energy",
          o["paired_H64_shared"]["mean_top1pct_energy_retained"] < 0.75,
          f"paired top1% retained={o['paired_H64_shared']['mean_top1pct_energy_retained']:.4f}")
    check("synth_spike_H128_recovers",
          o["H128_shared"]["mean_top1pct_energy_retained"] > o["paired_H64_shared"]["mean_top1pct_energy_retained"] + 0.1,
          f"H128={o['H128_shared']['mean_top1pct_energy_retained']:.4f} paired={o['paired_H64_shared']['mean_top1pct_energy_retained']:.4f}")
    check("synth_spike_null_recovers_paired",
          o["paired_H64_null"]["mean_top1pct_energy_retained"] > o["paired_H64_shared"]["mean_top1pct_energy_retained"] + 0.1,
          f"null={o['paired_H64_null']['mean_top1pct_energy_retained']:.4f} shared={o['paired_H64_shared']['mean_top1pct_energy_retained']:.4f}")
    check("synth_spike_null_lowers_relerr",
          o["paired_H64_null"]["mean_spike_rel_err"] < o["paired_H64_shared"]["mean_spike_rel_err"],
          f"null rel={o['paired_H64_null']['mean_spike_rel_err']:.4f} shared rel={o['paired_H64_shared']['mean_spike_rel_err']:.4f}")
    h = regimes["heavy_tailed"]
    check("synth_heavy_null_weak_improvement",
          h["paired_H64_null"]["mean_alpha"] >= h["paired_H64_shared"]["mean_alpha"] - 1e-12,
          f"null={h['paired_H64_null']['mean_alpha']:.4f} shared={h['paired_H64_shared']['mean_alpha']:.4f}")
    return regimes


def main():
    R = e8_unit_roots()
    H64 = sylvester_hadamard(64)
    H128 = sylvester_hadamard(128)
    out = {"agent": "flash-pc-e8-bayt", "task": "E8/H128 + null-code codec repair"}
    out["impulses"] = exp_impulses(R, H64, H128)
    out["parity"] = exp_parity(R, H64)
    out["alpha16"] = exp_alpha16(R)
    out["synthetic_blocks"] = exp_synthetic_blocks(R, H64, H128)
    out["checks"] = CHECKS
    n_pass = sum(1 for c in CHECKS if c["pass"])
    out["check_summary"] = {"pass": n_pass, "total": len(CHECKS),
                            "failed": [c["name"] for c in CHECKS if not c["pass"]]}
    print(json.dumps(out, indent=1, default=float))


if __name__ == "__main__":
    main()
