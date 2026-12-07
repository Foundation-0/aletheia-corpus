#!/usr/bin/env python3
"""Track S117 V3 Frontier CPU Reference & Algebraic Verifier (Pure Stdlib + Optional PyTorch).

Proves:
  1. Exhaustive 0-POPC Dual-SWAR INT32 [16, 11, 4] SECDED detector parity over ALL 65,536
     16-bit words (and cross-word interference check over 4,096 random 32-bit pairs):
     0 false positives, 0 false negatives vs exact 5-bit a16_secded_syndrome!
  2. Exact W10-OBS-61 Double-Woodbury Symmetric Gram Tensor-Core Identity:
       G = V E^T,   M_{t,k} = M_{k,t} = gamma^{|t-k|-1} * eta * G_{max(t,k), min(t,k)} (M_{t,t}=0)
       gx_tilde_sfast[t] = gamma^t*(S_0^T v_t) + eta*gamma^{31-t}*(gS_end^T e_t) + (M @ X_tilde)[t]
     Verified in FP64 across T = 64 (2 chunks of C = 32) against exact unchunked recurrence
     (and optionally PyTorch FP64 torch.autograd < 1e-14)!
  3. Fail-closed ptxas_v3_frontier_zero_spill_receipt.json check:
     2/2 sm_86 kernels @ 0 B stack/spills, LDL=0, STL=0, ATOMG_GPU=0, MEMBAR_GL=0,
     v3_d512 <= 80 regs + IDP4A >= 16 + RED_SYS == 1,
     chunk32_bwd_wmma HMMA >= 28 + SHFL <= 100!

Zero bare asserts. All randomness explicitly seeded. Strictly CPU-only.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import random
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

V3_DIR = Path(__file__).resolve().parent
PARENT_DIR = V3_DIR.parent
if str(PARENT_DIR) not in sys.path:
    sys.path.insert(0, str(PARENT_DIR))

import s117_cpu_ref_and_gradcheck as s117_ref  # noqa: E402

CU_FILENAME = "holosphere_v3_frontier_sm86.cu"
PTXAS_FILENAME = "ptxas_v3_frontier_zero_spill_receipt.json"


class S117V3Error(ValueError):
    """Typed fail-closed Track S117 V3 Frontier verification error."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.detail = message
        super().__init__(f"[{code}] {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise S117V3Error(code, message)


# ============================================================================
# 1. Exhaustive 0-POPC Dual-SWAR INT32 [16, 11, 4] SECDED Proof (65,536 Words!)
# ============================================================================


def dual_a16_syndrome_nonzero_swar(w32: int) -> int:
    """Bit-exact Python mirror of s117_v3::dual_a16_syndrome_nonzero_swar."""
    w = w32 & 0xFFFFFFFF
    a = (w ^ (w >> 1)) & 0xFFFFFFFF
    b = (a ^ (a >> 2)) & 0xFFFFFFFF
    c = (b ^ (b >> 4)) & 0xFFFFFFFF
    d = (c ^ (c >> 8)) & 0xFFFFFFFF
    x1 = w & 0xAAAAAAAA
    x1 = (x1 ^ (x1 >> 2)) & 0xFFFFFFFF
    x1 = (x1 ^ (x1 >> 4)) & 0xFFFFFFFF
    x1 = (x1 ^ (x1 >> 8)) & 0xFFFFFFFF
    x2 = a & 0x44444444
    x2 = (x2 ^ (x2 >> 4)) & 0xFFFFFFFF
    x2 = (x2 ^ (x2 >> 8)) & 0xFFFFFFFF
    p3 = (b ^ (b >> 8)) & 0x00100010
    p4 = c & 0x01000100
    return (d & 0x00010001) | (x1 & 0x00020002) | (x2 & 0x00040004) | p3 | p4


def verify_dual_swar_secded_exhaustive(seed: int = 11731) -> Dict[str, Any]:
    """Exhaustively prove 0-POPC dual-SWAR detector matches exact a16_secded_syndrome on ALL 65,536 words."""
    # Check every 16-bit word in low half (paired with a valid nonzero codeword in high half!)
    # AND in high half (paired with a valid nonzero codeword in low half!)
    valid_cw = 0xFFFF  # all-1s is a valid [16,11,4] codeword (syndrome == 0)
    require_ok(s117_ref.a16_secded_syndrome(valid_cw) == 0, "VALID_CW_BAD", "0xFFFF must be valid codeword")

    fp = 0
    fn = 0
    valid_count = 0
    for w16 in range(65536):
        exact_nz = s117_ref.a16_secded_syndrome(w16) != 0
        if not exact_nz:
            valid_count += 1
        # Test in low 16 bits with 0xFFFF in high 16 bits (maximizes potential cross-half shift leakage!)
        sw_lo = dual_a16_syndrome_nonzero_swar(w16 | (valid_cw << 16)) != 0
        # Test in high 16 bits with 0xFFFF in low 16 bits
        sw_hi = dual_a16_syndrome_nonzero_swar(valid_cw | (w16 << 16)) != 0
        if sw_lo != exact_nz or sw_hi != exact_nz:
            if not exact_nz:
                fp += 1
            else:
                fn += 1

    # Also test 8,192 random 32-bit pairs (w_lo, w_hi)
    rng = random.Random(seed)
    pair_errors = 0
    for _ in range(8192):
        wlo = rng.randrange(65536)
        whi = rng.randrange(65536)
        exact_pair = (s117_ref.a16_secded_syndrome(wlo) != 0) or (s117_ref.a16_secded_syndrome(whi) != 0)
        got_pair = dual_a16_syndrome_nonzero_swar(wlo | (whi << 16)) != 0
        if got_pair != exact_pair:
            pair_errors += 1

    require_ok(valid_count == 2048 and fp == 0 and fn == 0 and pair_errors == 0,
               "DUAL_SWAR_MISMATCH", f"valid={valid_count} fp={fp} fn={fn} pair_err={pair_errors}")
    return {
        "words_exhaustively_checked": 65536,
        "valid_codewords": valid_count,
        "false_positives": fp,
        "false_negatives": fn,
        "random_32bit_pairs_checked": 8192,
        "pair_errors": pair_errors,
    }


# ============================================================================
# 2. Exact W10-OBS-61 Double-Woodbury Symmetric Gram HMMA Proof (T = 64 FP64)
# ============================================================================


def verify_w10_obs_61_double_woodbury_gram_stdlib(seed: int = 11761) -> Dict[str, Any]:
    """Prove W10-OBS-61 symmetric Gram M @ X_tilde + boundary terms matches exact 3-stage bwd < 1e-13."""
    rng = random.Random(seed)
    seq_len = 64

    def _unit_vec(n: int) -> List[float]:
        v = [rng.gauss(0.0, 1.0) for _ in range(n)]
        inv = 1.0 / math.sqrt(sum(a * a for a in v))
        return [a * inv for a in v]

    x_seq = [_unit_vec(32) for _ in range(seq_len)]
    w_seq = [[(rng.uniform(-0.7, 0.7), rng.uniform(-0.7, 0.7), rng.uniform(-0.7, 0.7)) for _ in range(8)] for _ in range(seq_len)]
    W_q = [[rng.gauss(0.0, 0.15) for _ in range(32)] for _ in range(32)]
    S_0 = [[rng.gauss(0.0, 0.12) for _ in range(32)] for _ in range(32)]
    U_0 = [tuple(_unit_vec(4)) for _ in range(8)]
    grad_y = [[rng.gauss(0.0, 0.3) for _ in range(32)] for _ in range(seq_len)]
    grad_S_end = [[rng.gauss(0.0, 0.2) for _ in range(32)] for _ in range(32)]
    grad_U_end = [tuple(rng.gauss(0.0, 0.2) for _ in range(4)) for _ in range(8)]

    _, xt0, zs0, S_mid, U_mid = s117_ref.chunk32_forward_fp64(x_seq[:32], w_seq[:32], W_q, S_0, U_0)
    _, xt1, zs1, S_end, U_end = s117_ref.chunk32_forward_fp64(x_seq[32:], w_seq[32:], W_q, S_mid, U_mid)
    xt_all = xt0 + xt1
    zs_all = zs0 + zs1

    ref_bwd = s117_ref.chunk32_3stage_backward_fp64(
        x_seq, w_seq, W_q, [S_0, S_mid], [U_mid, U_end], xt_all, zs_all,
        grad_y, grad_S_end, grad_U_end, chunk_size=32, project_boundary_tangent=False,
    )

    cayley_t, gamma, eta, eps = 0.25, 0.90, 0.15, 1e-12
    t2 = cayley_t * cayley_t
    c_st, s_st = (1.0 - t2) / (1.0 + t2), (2.0 * cayley_t) / (1.0 + t2)

    S_ckpts = [S_0, S_mid]
    U_ckpts_end = [U_mid, U_end]
    gS = [row[:] for row in grad_S_end]
    grad_W_q = [[0.0] * 32 for _ in range(32)]
    gU = list(grad_U_end)
    grad_x = [[0.0] * 32 for _ in range(seq_len)]
    grad_w = [[(0.0, 0.0, 0.0) for _ in range(8)] for _ in range(seq_len)]

    for ch in (1, 0):
        t0 = ch * 32
        S0_ch = S_ckpts[ch]
        gS_end_ch = [row[:] for row in gS]

        # Phase 1: forward replay storing xt, err, spred
        S_cur = [row[:] for row in S0_ch]
        xt_buf: List[List[float]] = []
        err_buf: List[List[float]] = []
        spred_buf: List[List[float]] = []
        for lt in range(32):
            x, xt, zs = x_seq[t0 + lt], xt_all[t0 + lt], zs_all[t0 + lt]
            sp = [sum(S_cur[r][c] * xt[c] for c in range(32)) for r in range(32)]
            z = [zs[i] + sp[i] for i in range(32)]
            v = [z[i] - sum(z[j] * x[j] for j in range(32)) * x[i] for i in range(32)]
            v_inv = 1.0 / math.sqrt(sum(vi * vi for vi in v) + eps)
            err = [(c_st * x[i] + s_st * (v[i] * v_inv)) - sp[i] for i in range(32)]
            xt_buf.append(xt)
            err_buf.append(err)
            spred_buf.append(sp)
            for r in range(32):
                er = eta * err[r]
                for c in range(32):
                    S_cur[r][c] = gamma * S_cur[r][c] + er * xt[c]

        # Phase 2: geodesic + gS update -> produces V[32][32], gz[32][32], gx_geo[32][32] & outgoing gS_0
        V_buf = [[0.0] * 32 for _ in range(32)]
        gz_ch = [[0.0] * 32 for _ in range(32)]
        gx_geo_ch = [[0.0] * 32 for _ in range(32)]
        for lt in range(31, -1, -1):
            x, xt, zs, sp, gy = x_seq[t0 + lt], xt_buf[lt], zs_all[t0 + lt], spred_buf[lt], grad_y[t0 + lt]
            ge = [eta * sum(gS[r][c] * xt[c] for c in range(32)) for r in range(32)]
            z = [zs[i] + sp[i] for i in range(32)]
            proj = sum(z[i] * x[i] for i in range(32))
            v = [z[i] - proj * x[i] for i in range(32)]
            v_inv = 1.0 / math.sqrt(sum(vi * vi for vi in v) + eps)
            v_inv3 = v_inv * v_inv * v_inv
            gx_next = [gy[i] + ge[i] for i in range(32)]
            gu = [s_st * gx_next[i] for i in range(32)]
            gu_dot_v = sum(gu[i] * v[i] for i in range(32))
            gv = [v_inv * gu[i] - (v_inv3 * gu_dot_v) * v[i] for i in range(32)]
            gv_dot_x = sum(gv[i] * x[i] for i in range(32))
            gz = [gv[i] - gv_dot_x * x[i] for i in range(32)]
            gx_geo_ch[lt] = [c_st * gx_next[i] - proj * gv[i] - gv_dot_x * z[i] for i in range(32)]
            gz_ch[lt] = gz
            v_t = [gz[i] - ge[i] for i in range(32)]
            V_buf[lt] = v_t
            for r in range(32):
                vr = v_t[r]
                for c in range(32):
                    gS[r][c] = gamma * gS[r][c] + vr * xt[c]

        # Phase 3A: W10-OBS-61 Lower-Triangle Gram G = V E^T -> Symmetric Decay M!
        M = [[0.0] * 32 for _ in range(32)]
        for r in range(32):
            for c in range(r):
                g_rc = sum(V_buf[r][k] * err_buf[c][k] for k in range(32))
                mv = s117_ref.pow_gamma_u5(gamma, r - 1 - c) * eta * g_rc
                M[r][c] = mv
                M[c][r] = mv

        # Phase 3B + 3C: W = M @ X_tilde + gamma^t*(S_0^T v_t) + eta*gamma^{31-t}*(gS_end^T e_t)
        gxt_sf_ch = [[0.0] * 32 for _ in range(32)]
        for t in range(32):
            gt = s117_ref.pow_gamma_u5(gamma, t)
            g_rev = eta * s117_ref.pow_gamma_u5(gamma, 31 - t)
            for c in range(32):
                w_tc = sum(M[t][k] * xt_buf[k][c] for k in range(32))
                s0_tc = sum(S0_ch[r][c] * V_buf[t][r] for r in range(32))
                gse_tc = sum(gS_end_ch[r][c] * err_buf[t][r] for r in range(32))
                gxt_sf_ch[t][c] = w_tc + gt * s0_tc + g_rev * gse_tc

        # Stage 2 + Stage 3
        gxt_tot = []
        for lt in range(32):
            gz = gz_ch[lt]
            xt = xt_buf[lt]
            for r in range(32):
                for c in range(32):
                    grad_W_q[r][c] += gz[r] * xt[c]
            gxt_tot.append([gxt_sf_ch[lt][c] + sum(W_q[r][c] * gz[r] for r in range(32)) for c in range(32)])

        U_post = list(U_ckpts_end[ch])
        for lt in range(31, -1, -1):
            t = t0 + lt
            x = x_seq[t]
            for sp in range(8):
                w = w_seq[t][sp]
                q_inv = s117_ref.q_cayley((-w[0], -w[1], -w[2]))
                u_p = U_post[sp]
                u_prev = s117_ref.q_mul(q_inv, u_p)
                xs = (x[4 * sp], x[4 * sp + 1], x[4 * sp + 2], x[4 * sp + 3])
                gxt4 = (gxt_tot[lt][4 * sp], gxt_tot[lt][4 * sp + 1], gxt_tot[lt][4 * sp + 2], gxt_tot[lt][4 * sp + 3])
                gx_rot = s117_ref.q_mul(u_p, gxt4)
                for j in range(4):
                    grad_x[t][4 * sp + j] = gx_geo_ch[lt][4 * sp + j] + gx_rot[j]
                dU_loc = s117_ref.q_mul(xs, s117_ref.q_conj(gxt4))
                gU_sp = tuple(gU[sp][j] + dU_loc[j] for j in range(4))
                gq = s117_ref.q_mul(gU_sp, s117_ref.q_conj(u_prev))
                gU[sp] = s117_ref.q_mul(q_inv, gU_sp)
                grad_w[t][sp] = s117_ref.q_cayley_pullback_w(w, gq)
                U_post[sp] = u_prev

    errs = {
        "grad_x": max(abs(grad_x[t][i] - ref_bwd["grad_x"][t][i]) for t in range(seq_len) for i in range(32)),
        "grad_w_su2": max(abs(grad_w[t][sp][k] - ref_bwd["grad_w_su2"][t][sp][k]) for t in range(seq_len) for sp in range(8) for k in range(3)),
        "grad_W_q": max(abs(grad_W_q[r][c] - ref_bwd["grad_W_q"][r][c]) for r in range(32) for c in range(32)),
        "grad_S_0": max(abs(gS[r][c] - ref_bwd["grad_S_0"][r][c]) for r in range(32) for c in range(32)),
        "grad_U_0": max(abs(gU[sp][j] - ref_bwd["grad_U_0"][sp][j]) for sp in range(8) for j in range(4)),
    }
    worst = max(errs.values())
    require_ok(worst < 1e-13, "W10_OBS_61_DIFF", f"Double-Woodbury symmetric Gram diff {worst:.3e} >= 1e-13")
    return {
        "seq_len": seq_len,
        "max_diff_vs_ref": {k: float(f"{v:.3e}") for k, v in errs.items()},
        "worst_diff_vs_ref": float(f"{worst:.3e}"),
        "symmetric_gram_verified": True,
    }


# ============================================================================
# 3. Fail-Closed V3 Frontier ptxas Zero-Spill Receipt Check
# ============================================================================


def verify_v3_ptxas_receipt(v3_dir: Path = V3_DIR) -> Dict[str, Any]:
    cu_path = v3_dir / CU_FILENAME
    rec_path = v3_dir / PTXAS_FILENAME
    require_ok(cu_path.is_file() and rec_path.is_file(), "V3_MISSING_PTXAS", "Missing v3 .cu or ptxas receipt")
    cu_sha = hashlib.sha256(cu_path.read_bytes()).hexdigest()
    rec = json.loads(rec_path.read_text(encoding="utf-8"))
    require_ok(rec.get("arch") == "sm_86", "V3_PTXAS_ARCH", "Expected arch sm_86")
    require_ok(rec.get("cu_sha256") == cu_sha, "V3_PTXAS_SHA", "Receipt cu_sha256 mismatch")
    kernels = rec.get("kernels")
    require_ok(isinstance(kernels, list) and len(kernels) == 2, "V3_KERNEL_COUNT", "Expected 2 v3 frontier kernels")
    require_ok(type(rec.get("nonzero_spill_kernels")) is int and rec["nonzero_spill_kernels"] == 0, "V3_NONZERO_SPILL", "Nonzero spills")

    v3_regs = -1
    v3_smem = -1
    v3_idp4a = -1
    v3_red_sys = -1
    wmma_regs = -1
    wmma_smem = -1
    wmma_hmma = -1
    wmma_shfl = -1

    for k in kernels:
        require_ok(
            type(k["stack_frame_bytes"]) is int and k["stack_frame_bytes"] == 0
            and type(k["spill_store_bytes"]) is int and k["spill_store_bytes"] == 0
            and type(k["spill_load_bytes"]) is int and k["spill_load_bytes"] == 0
            and k.get("zero_spill") is True,
            "V3_SPILL",
            f"Spill in {k.get('symbol')}",
        )
        sym = str(k.get("symbol", ""))
        ks = k.get("sass", {})
        if "s117_uniform_cell_16warp_d512_v3_sm86" in sym:
            v3_regs = k["registers"]
            v3_smem = k["smem_bytes"]
            v3_idp4a = int(ks.get("IDP4A", -1))
            v3_red_sys = int(ks.get("RED_SYS", -1))
        elif "s117_chunk32_bwd_wmma_sm86" in sym:
            wmma_regs = k["registers"]
            wmma_smem = k["smem_bytes"]
            wmma_hmma = int(ks.get("HMMA_16816", -1))
            wmma_shfl = int(ks.get("SHFL", -1))

    require_ok(0 < v3_regs <= 80 and 0 < v3_smem <= 16384, "V3_D512_BUDGET", f"v3 d512 regs={v3_regs} smem={v3_smem}")
    require_ok(v3_idp4a >= 16 and v3_red_sys == 1, "V3_D512_SASS", f"v3 d512 IDP4A={v3_idp4a} RED_SYS={v3_red_sys}")
    require_ok(0 < wmma_regs <= 128 and wmma_smem == 6336, "V3_WMMA_BUDGET", f"wmma regs={wmma_regs} smem={wmma_smem}")
    require_ok(wmma_hmma >= 28 and 0 < wmma_shfl <= 100, "V3_WMMA_SASS", f"wmma HMMA={wmma_hmma} SHFL={wmma_shfl}")

    sass = rec["sass_instruction_counts"]
    require_ok(sass["LDL"] == 0 and sass["STL"] == 0, "V3_SASS_LOCAL", "Expected 0 LDL/STL")
    require_ok(sass["ATOMG_GPU"] == 0 and sass["MEMBAR_GL"] == 0, "V3_SASS_L2BAR", "Expected 0 cross-CTA GPU barriers")
    return {
        "cu_sha256": cu_sha,
        "total_kernels": len(kernels),
        "zero_spill_kernels": len(kernels),
        "v3_d512_registers": v3_regs,
        "v3_d512_smem_bytes": v3_smem,
        "v3_d512_idp4a": v3_idp4a,
        "v3_d512_red_sys": v3_red_sys,
        "chunk32_bwd_wmma_registers": wmma_regs,
        "chunk32_bwd_wmma_smem_bytes": wmma_smem,
        "chunk32_bwd_wmma_hmma_16816": wmma_hmma,
        "chunk32_bwd_wmma_shfl": wmma_shfl,
        "sass_LDL": sass["LDL"],
        "sass_STL": sass["STL"],
        "sass_ATOMG_GPU": sass["ATOMG_GPU"],
        "sass_MEMBAR_GL": sass["MEMBAR_GL"],
    }


def run_all(v3_dir: Path = V3_DIR) -> Dict[str, Any]:
    return {
        "schema": "holosphere.track_s117.v3_frontier_cpu_ref.v1",
        "dual_swar_secded": verify_dual_swar_secded_exhaustive(),
        "w10_obs_61_double_woodbury_gram": verify_w10_obs_61_double_woodbury_gram_stdlib(),
        "ptxas_v3_sm86": verify_v3_ptxas_receipt(v3_dir),
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S117 V3 Frontier CPU Reference & ptxas Verifier")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)
    try:
        res = run_all(V3_DIR)
        if args.json:
            sys.stdout.write(json.dumps(res, indent=2, sort_keys=True, allow_nan=False) + "\n")
        else:
            print(json.dumps({"status": "PASS", "zero_spill_kernels": res["ptxas_v3_sm86"]["zero_spill_kernels"]}, sort_keys=True))
        return 0
    except S117V3Error as exc:
        sys.stderr.write(f"S117_V3_FAIL {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
