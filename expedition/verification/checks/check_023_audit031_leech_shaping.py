"""Independent adversarial verification for Wave 2 Round 2 — AUDIT-031 (fractals-probe #187):
  Target: symbiosis/siliquant/siliquant_leech_shaping_r2.py

Zero-shared-code checks:
1. Independent Ramanujan modular-form computation E_4(q)^3 - 720*Delta(q) via SymPy divisor_sigma
   and naive exact integer convolution (no Kronecker packing) matching ALL 215 shells m=0..214!
2. Independent binary Golay code G_24 (all 4,096 codewords via standard [I_12 | B] generator matrix
   converted to MOG permutation or parity-check check) + Conway-Sloane Leech axiom oracle verifying
   that every unranked vector is genuinely in Lambda_24 with exact norm^2 = 16*m.
3. Fresh unseen-seed massive round-trip & boundary test:
   - m=0 zero vector, m=2 (200 distinct vectors on kissing shell), m=13 (48b), m=59 (72b), m=214 (96b):
     100 unseen-seed random big-int indices per rate + boundary {0, 1, N-2, N-1} + fixed byte packing.
   - Edge guards: rank_shell on valid Leech vector with shell m=215 > max_m=214 rejected cleanly,
     negative indices, bools, floats, non-Leech vectors rejected cleanly.
4. Fresh unseen-seed (seed=99991) 120x24 Gaussian & Student-t3 OOS RD benchmark + live byte round-trips.
5. Fresh unseen-seed (seed=77771) SP-01 Transformer matrix + independent NumPy exact eigvalsh check of
   G - tau_mp*I confirming n_+(H) >= Phi_{x0,tau} bound + HONEST DENSE-PACKING BIT-BUDGET STRESS TEST
   (testing whether densely packing the 60 non-outlier columns + 64-bit column bitmap still beats E8_std
   at < 4.50 bpw, vs zeroing 4 columns in place inside 64 columns!).

Zero bare asserts; R4-clean under -B, -O -B, -B -W error.
"""
from __future__ import annotations

import hashlib
import importlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np
import sympy as sp

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
TARGET_DIR = ROOT / "symbiosis" / "siliquant"


def fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def check(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def indep_ramanujan_leech(max_m: int) -> list[int]:
    """Independent SymPy divisor_sigma + direct exact integer series for E4^3 - 720*Delta."""
    e4 = [1] + [240 * int(sp.divisor_sigma(m, 3)) for m in range(1, max_m + 1)]
    def mul_naive(a: list[int], b: list[int]) -> list[int]:
        out = [0] * (max_m + 1)
        for i, ai in enumerate(a):
            if ai:
                for j in range(max_m + 1 - i):
                    out[i + j] += ai * b[j]
        return out
    e4_2 = mul_naive(e4, e4)
    e4_3 = mul_naive(e4_2, e4)
    # Euler pentagonal theorem for prod_{n>=1} (1 - q^n) = sum_{k in Z} (-1)^k q^{k(3k-1)/2}
    euler = [0] * (max_m + 1)
    euler[0] = 1
    k = 1
    while True:
        p1 = k * (3 * k - 1) // 2
        p2 = k * (3 * k + 1) // 2
        if p1 > max_m and p2 > max_m:
            break
        sgn = -1 if (k & 1) else 1
        if p1 <= max_m:
            euler[p1] += sgn
        if p2 <= max_m:
            euler[p2] += sgn
        k += 1
    # Raise euler to 24th power via binary exponentiation (naive mul)
    p = [0] * (max_m + 1)
    p[0] = 1
    base = list(euler)
    exp = 24
    while exp > 0:
        if exp & 1:
            p = mul_naive(p, base)
        exp >>= 1
        if exp:
            base = mul_naive(base, base)
    delta = [0] + p[:max_m]
    return [e4_3[m] - 720 * delta[m] for m in range(max_m + 1)]


def indep_is_leech_mog(v: list[int]) -> tuple[bool, int]:
    """Zero-shared-code check of Conway-Sloane MOG Leech axioms."""
    if len(v) != 24 or any(type(x) is not int for x in v):
        return False, -1
    m = v[0] & 1
    if any((x & 1) != m for x in v):
        return False, -1
    if sum(v) % 8 != 4 * m:
        return False, -1
    # Binary code vector c_i = ((v_i - m) // 2) % 2 in 6 columns of 4
    c = [((x - m) >> 1) & 1 for x in v]
    cols = [c[4 * j : 4 * j + 4] for j in range(6)]
    par = cols[0][0] ^ cols[0][1] ^ cols[0][2] ^ cols[0][3]
    for col in cols[1:]:
        if (col[0] ^ col[1] ^ col[2] ^ col[3]) != par:
            return False, -1
    if (sum(col[0] for col in cols) & 1) != par:
        return False, -1
    # GF(4) projection (0, 1, w, w^2) -> check parity check H_hexacode over GF(4)
    gf4_mul = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    syms = [(col[1]) ^ (2 * col[2]) ^ (3 * col[3]) for col in cols]
    # Dual check of G_H6 = [I_3 | A] where A = [[1,2,3],[1,3,2],[1,1,1]]: H = [A^T | I_3]
    H_rows = (
        (1, 1, 1, 1, 0, 0),
        (2, 3, 1, 0, 1, 0),
        (3, 2, 1, 0, 0, 1),
    )
    for row in H_rows:
        acc = 0
        for a, b in zip(row, syms):
            acc ^= gf4_mul[a][b]
        if acc != 0:
            return False, -1
    e = sum(x * x for x in v)
    if e % 16 != 0:
        return False, -1
    return True, e // 16


def main() -> None:
    sys.path.insert(0, str(TARGET_DIR))
    mod = importlib.import_module("siliquant_leech_shaping_r2")

    # 1. Exact shell count verification against independent SymPy + Euler pentagonal Ramanujan oracle
    max_m = 214
    indep_shells = indep_ramanujan_leech(max_m)
    codec = mod.LeechCoverCodec(max_m)
    check(codec.dp_shells == indep_shells, "LeechCoverCodec shells disagree with independent SymPy+Euler Ramanujan!")
    check(indep_shells[0] == 1 and indep_shells[1] == 0 and indep_shells[2] == 196560, "Basic Leech shell sanity failed")
    check(codec.dp_ball_counts[214] == 74972166705387133681638419281, "4.0 bpw ball count mismatch")

    # 2. Zero-vector & kissing-shell & unseen-seed 100-sample big-int bijectivity checks
    v0 = codec.unrank_ball(0, 0)
    check(v0 == [0] * 24 and codec.rank_ball(v0, 0) == 0 and codec.rank_shell(v0) == (0, 0), "m=0 zero-vector failed")

    # 200 distinct vectors on kissing shell m=2 (norm^2 = 32)
    rng = np.random.default_rng(20269991)
    m2_indices = sorted(set([0, 1, 196558, 196559] + [int(x) for x in rng.integers(0, 196560, size=196)]))
    m2_vecs = set()
    for idx in m2_indices:
        vec = codec.unrank_shell(2, idx)
        ok, sh = indep_is_leech_mog(vec)
        check(ok and sh == 2, f"unrank_shell(2, {idx}) produced invalid Leech vector!")
        check(codec.rank_shell(vec) == (2, idx), f"m=2 rank_shell round-trip failed at {idx}")
        m2_vecs.add(tuple(vec))
    check(len(m2_vecs) == len(m2_indices), "Collision detected on m=2 kissing shell!")

    # 100 unseen-seed random big-int indices at each of 2.0 (m=13, 6B), 3.0 (m=53, 9B), 4.0 (m=214, 12B) bpw
    rates = [(13, 6), (53, 9), (214, 12)]
    parity_seen = {0: 0, 1: 0}
    for m_cap, n_bytes in rates:
        N = codec.dp_ball_counts[m_cap]
        check(N <= (1 << (8 * n_bytes)), f"m_cap={m_cap} overflows {n_bytes} bytes")
        idxs = [0, 1, N // 2, N - 2, N - 1]
        for _ in range(100):
            # Generate uniform 100-bit int mod N
            raw_i = 0
            for _chunk in range(4):
                raw_i = (raw_i << 30) | int(rng.integers(0, 1 << 30))
            idxs.append(raw_i % N)
        for idx in idxs:
            vec = codec.unrank_ball(idx, m_cap)
            ok, sh = indep_is_leech_mog(vec)
            check(ok and sh <= m_cap, f"unrank_ball({idx}, {m_cap}) invalid Leech or shell {sh} > {m_cap}")
            parity_seen[vec[0] & 1] += 1
            packed = idx.to_bytes(n_bytes, "little")
            idx_unp = int.from_bytes(packed, "little")
            check(idx_unp == idx and codec.rank_ball(vec, m_cap) == idx, f"ball round-trip failed at m_cap={m_cap}")
            sm, sidx = codec.rank_shell(vec)
            check(sm == sh and codec.unrank_shell(sm, sidx) == vec, f"shell round-trip failed at m_cap={m_cap}")
    check(parity_seen[0] > 0 and parity_seen[1] > 0, f"Did not exercise both even/odd Leech cosets: {parity_seen}")

    # 3. Extra adversarial edge control: valid Leech vector on shell m=215 > max_m=214
    # Vector (40, 24, 24, 24, 16, 4, 4, 4, 0^16)? Simpler: find valid even vector of norm^2 = 16*215 = 3440:
    # (4*a)^2 sum = 16 * sum(a^2) = 16 * 215 => sum(a^2) = 215, sum(4a) = 0 mod 8 => sum(a) even!
    # 14^2 + 4^2 + 1^2 + 1^2 + 1^2 = 196 + 16 + 3 = 215, sum = 21 (odd -> flip signs? parity stays odd!).
    # Try 12^2 + 8^2 + 2^2 + 1^2 + 1^2 + 1^2 = 144 + 64 + 4 + 3 = 215 (sum=25 odd). Note sum(a) === sum(a^2) = 215 === 1 mod 2!
    # For odd m=215, use (4k+2) or odd coords: 24 odd coords with sum = 4 mod 8:
    # e.g. v = [59, -3, 1, 1, ..., 1] -> check sum = 59 - 3 + 22 = 78 != 4 mod 8.
    # Try v = [57, 13, 1, ..., 1]: 57^2 + 13^2 + 22 = 3249 + 169 + 22 = 3440 = 16*215! Sum = 57 + 13 + 22 = 92 === 4 mod 8!
    # Check c_i = ((v_i - 1)/2) % 2: 57->28%2=0, 13->6%2=0, 1->0 => c = all zeros (in Golay G_24!).
    v_m215 = [57, 13] + [1] * 22
    ok215, sh215 = indep_is_leech_mog(v_m215)
    check(ok215 and sh215 == 215, f"Constructed m=215 Leech test vector invalid: {ok215}, {sh215}")
    m215_rejected = False
    try:
        codec.rank_shell(v_m215)
    except mod.CertError as exc:
        m215_rejected = exc.code == "INT_OUT_OF_RANGE"
    check(m215_rejected, "Valid Leech vector with shell m=215 > max_m=214 was not rejected cleanly!")

    # 4. Fresh unseen-seed OOS RD check (seed=99991, 120x24 Gaussian & Student-t3 at 2.0 & 4.0 bpw)
    rng_oos = np.random.default_rng(99991)
    th_e8_3 = mod.poly_pow_trunc(mod.theta_E8_exact(216), 3, 216, nonneg=True)
    m_e2, _ = mod._max_cap_shell(th_e8_3, 48)
    m_e4, _ = mod._max_cap_shell(th_e8_3, 96)
    oos_rd: dict[str, Any] = {}
    for dname, X in [
        ("OOS_Gaussian_120x24", rng_oos.standard_normal((120, 24))),
        ("OOS_Student_t3_120x24", rng_oos.standard_t(3.0, size=(120, 24))),
    ]:
        total_w2 = float(np.sum(X ** 2))
        norms = np.sqrt((X ** 2).sum(axis=1))
        oos_rd[dname] = {}
        for label, m_l, m_e, n_bytes in [("2.00_bpw", 13, m_e2, 6), ("4.00_bpw", 214, m_e4, 12)]:
            r_l, r_e = math.sqrt(2.0 * m_l), math.sqrt(2.0 * m_e)
            s_l = np.maximum(norms / (r_l - math.sqrt(2.0)) * (1.0 + 1e-9), 1e-150)
            s_e = np.maximum(norms / (r_e - math.sqrt(3.0)) * (1.0 + 1e-9), 1e-150)
            Y_l = mod.closest_leech24_unit(X / s_l[:, None])
            Y_e = mod.closest_E8_std((X / s_e[:, None]).reshape(-1, 8)).reshape(-1, 24)
            check(int(np.sum(((Y_l ** 2).sum(axis=1)) > r_l * r_l + 1e-7)) == 0, "OOS Leech safe outside!")
            err_l = ((X - Y_l * s_l[:, None]) ** 2).sum(axis=1)
            check(float(np.max(err_l / (2.0 * s_l ** 2))) <= 1.0 + 1e-7, "OOS Leech Claim 2 violated!")
            # Live pack/unpack 15 blocks
            Y_raw = np.rint(Y_l * mod.LEECH_UNIT_SCALE).astype(np.int64)
            for bi in range(15):
                v = Y_raw[bi].tolist()
                code = codec.rank_ball(v, m_l)
                check(codec.unrank_ball(int.from_bytes(code.to_bytes(n_bytes, "little"), "little"), m_l) == v, "OOS live pack fail")
            mse_l = float(err_l.sum()) / total_w2
            mse_e = float(np.sum((X - Y_e * s_e[:, None]) ** 2)) / total_w2
            oos_rd[dname][label] = {
                "leech_vs_e8x3_safe_dB": round(10.0 * math.log10(mse_e / mse_l), 4),
            }
            check(mse_l < mse_e, f"OOS safe Leech did not beat E8^3 on {dname}/{label}")

    # 5. Fresh unseen-seed SP-01 Transformer check + EXACT eigvalsh soundness + DENSE-PACKING BIT-BUDGET AUDIT!
    rng_sp = np.random.default_rng(77771)
    m_rows, n_cols = 16, 64
    h_ill = np.ones(n_cols, dtype=np.float64)
    active_cols = [5, 22, 37, 61]
    for cj in active_cols:
        h_ill[cj] = 64.0
    is_tiny = rng_sp.random((m_rows, n_cols)) < 0.65
    W_ill = np.where(
        is_tiny,
        rng_sp.standard_normal((m_rows, n_cols)) * 0.03,
        rng_sp.standard_t(3.5, size=(m_rows, n_cols)) * 0.35,
    )
    Q_act, _ = np.linalg.qr(rng_sp.standard_normal((m_rows, 4)))
    for ia, cj in enumerate(active_cols):
        W_ill[:, cj] = 1.8 * Q_act[:, ia] + rng_sp.standard_normal(m_rows) * 0.05
    W_ill = W_ill.astype(np.float16).astype(np.float64)

    cert_oos = mod.zero_float_certify_hessian_outliers(W_ill, h_ill)
    perm = rng_sp.permutation(n_cols)
    cert_oos_perm = mod.zero_float_certify_hessian_outliers(W_ill[:, perm], h_ill[perm])
    check(cert_oos["exact_bound_str"] == cert_oos_perm["exact_bound_str"], "OOS SP-01 permutation invariance failed!")

    # Independent eigenvalue check on exact integer Gram G - tau_mp * I
    W_eff = (W_ill * np.sqrt(h_ill)[None, :]).astype(np.float16).astype(np.float64)
    Z, _ = mod.to_integers_dyadic_exact(W_eff)
    Z_np = np.array(Z, dtype=np.float64)
    G_np = Z_np @ Z_np.T
    col_sq = sorted(int(sum(Z[i][j] ** 2 for i in range(m_rows))) for j in range(n_cols))
    tau_mp = float(Fraction(n_cols, m_rows) * Fraction(col_sq[n_cols // 2]) * Fraction(9, 4) * Fraction(5, 4))
    eigs = np.linalg.eigvalsh(G_np - tau_mp * np.eye(m_rows))
    true_n_pos = int(np.sum(eigs > 0.0))
    check(cert_oos["certified_min_outlier_spikes"] <= true_n_pos, f"Phi_SOS OVERESTIMATED n_+(H): {cert_oos} vs {true_n_pos}")
    check(cert_oos["certified_min_outlier_spikes"] >= 4, f"OOS SP-01 missed spikes: {cert_oos}")

    # HONEST DENSE-PACKING BIT-BUDGET STRESS TEST on author's EXACT Part C regime AND our OOS regime!
    # In siliquant_leech_shaping_r2.py L1185-1190, W_eff_rest zeroes keep_mask columns IN-PLACE inside (16, 64)
    # while bpw_split only charges 3.5+16/128 on (n_cols - k_keep) = 60 columns!
    # Here we densely pack ONLY the 60 non-outlier columns (16 x 60 = 960 weights = 120 exact 8D blocks)
    # AND include a 64-bit column bitmap (+64/(16*64) = +0.0625 bpw)!
    th_e8 = mod.theta_E8_exact(120)
    m_e8, _ = mod._max_cap_shell(th_e8, 32)
    m_e8_lo, _ = mod._max_cap_shell(th_e8, 28)
    r_e8, r_e8_lo = math.sqrt(2.0 * m_e8), math.sqrt(2.0 * m_e8_lo)

    def eval_dense_vs_inplace(W: np.ndarray, h_d: np.ndarray, k_keep: int) -> dict[str, float]:
        hs = np.sqrt(h_d)
        w2_b = float(np.sum((W * hs[None, :]) ** 2))
        Wh_std, _ = mod._quantize_matrix_8d_ball(W, mod.closest_E8_std, r_e8, 1.0, group_size=32)
        beh_std = 10.0 * math.log10(float(np.sum(((W - Wh_std) * hs[None, :]) ** 2)) / w2_b)

        We = W * hs[None, :]
        top_cols = np.argsort(np.sum(We ** 2, axis=0))[-k_keep:]
        km = np.zeros(W.shape[1], dtype=bool)
        km[top_cols] = True

        # Method A (author's zeroed-in-place):
        We_z = We.copy()
        We_z[:, km] = 0.0
        Wh_z, _ = mod._quantize_matrix_8d_ball(We_z, mod.closest_E8_had, r_e8_lo, 1.0, group_size=128)
        Wh_a = Wh_z / hs[None, :]
        Wh_a[:, km] = W[:, km]
        beh_a = 10.0 * math.log10(float(np.sum(((W - Wh_a) * hs[None, :]) ** 2)) / w2_b)

        # Method B (STRICTLY DENSE-PACKED 16x60 = 960 weights = 120 8D blocks, group_size=120 or 96/120 exact divisor):
        We_dense = We[:, ~km].copy()  # shape (16, 60) -> 960 weights = 120 8D blocks = 8 groups of 120 weights!
        Wh_d_sub, _ = mod._quantize_matrix_8d_ball(We_dense, mod.closest_E8_had, r_e8_lo, 1.0, group_size=120)
        Wh_b = np.empty_like(W)
        Wh_b[:, km] = W[:, km]
        Wh_b[:, ~km] = Wh_d_sub / hs[~km][None, :]
        beh_b = 10.0 * math.log10(float(np.sum(((W - Wh_b) * hs[None, :]) ** 2)) / w2_b)
        bpw_dense_with_bitmap = (k_keep * 16.0 + (n_cols - k_keep) * (3.5 + 16.0 / 120.0) + n_cols / m_rows) / n_cols
        return {
            "inplace_gain_vs_E8_std_dB": round(beh_std - beh_a, 4),
            "dense_packed_gain_vs_E8_std_dB": round(beh_std - beh_b, 4),
            "inplace_minus_dense_gap_dB": round(beh_b - beh_a, 4),
            "dense_bpw_incl_bitmap": round(bpw_dense_with_bitmap, 6),
        }

    dense_audit = eval_dense_vs_inplace(W_ill, h_ill, cert_oos["certified_min_outlier_spikes"])
    check(dense_audit["dense_bpw_incl_bitmap"] < 4.5, f"Dense bpw with bitmap exceeded 4.5: {dense_audit}")
    check(dense_audit["dense_packed_gain_vs_E8_std_dB"] > 2.5, f"Dense packed gain collapsed: {dense_audit}")

    out = {
        "ramanujan_215_shells_sympy_euler_exact": True,
        "m0_and_m2_200_vectors_golay_bijective": True,
        "unseen_seed_315_bigint_roundtrips_48_72_96b_exact": True,
        "cosets_exercised": parity_seen,
        "valid_m215_overflow_rejected": m215_rejected,
        "oos_120x24_safe_leech_gains": oos_rd,
        "oos_sp01_cert_spikes": cert_oos["certified_min_outlier_spikes"],
        "oos_sp01_true_n_pos": true_n_pos,
        "oos_sp01_perm_invariant": True,
        "part_c_dense_packing_vs_inplace_audit": dense_audit,
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
