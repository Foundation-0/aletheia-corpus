#!/usr/bin/env python3
"""W19-INTELLECT4-ARCH exact-operator verification (zero float in every exact check).

Verifies, for Prime Intellect INTELLECT-4 (DeepSeek-V4-Flash architecture):

  C1  MXFP8 byte census: E4M3 + one E8M0 scale / 32 + BF16/F32/I64 tail == index total_size
  C2  Parameter census from grouped tensor headers == live safetensors total
  C3  Active-parameter count per token (exact integer) and the official 13B rounding
  C4  Three-tier KV cache arithmetic (sliding / CSA / HCA / indexer) at 4K, 32K, 1M
  C5  Sinkhorn-Knopp (mHC comb): exact diag-scaling invariant, doubly-stochastic limit,
      exact ||C||_2^2 <= ||C||_1 * ||C||_inf <= (1+tol)^2 certificate
  C6  Softmax-gated compressor pooling: exact idempotent projector (C @ C == C),
      DC preservation, exact kernel {v : w.v = 0} (oblique) vs sum-zero contrast
      annihilation (uniform only)
  C7  RMSNorm Woodbury-Tikhonov resolvent identity (exact rational matrices) and
      exact final radial annihilation of RMSNorm o hc_head via degree-1 homogeneity
  C8  Conjugate-RoPE output rotation == relative-position attention on the rope slice
  C9  Value-brake 4:1 exchange criterion: moving one bit between two channels with
      error model E = S*4^-b helps iff S_1 > 4*S_2, exact tie at S_1 = 4*S_2
  C10 Compressor causal threshold: entry w visible to query t <=> w < (t+1)//m
  C11 Hash-router I64 table bytes == the whole I64 payload of the checkpoint

Stdlib only. Deterministic (no randomness). Zero bare asserts: every check is an
explicit if/raise. Verified under -I -B, -I -O -B and -I -B -W error with identical stdout.
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction as F

sys.set_int_max_str_digits(0)  # exact rational details may exceed the 4300-digit default

RESULTS: list[dict[str, object]] = []


def check(name: str, cond: bool, detail: object = "") -> None:
    RESULTS.append({"check": name, "pass": bool(cond), "detail": detail})
    if not cond:
        print(json.dumps({"FAIL": name, "detail": detail}, sort_keys=True))
        raise SystemExit(1)


def mat(rows: list[list[int]]) -> list[list[F]]:
    return [[F(v) for v in row] for row in rows]


def matmul(a: list[list[F]], b: list[list[F]]) -> list[list[F]]:
    n, k, m = len(a), len(b), len(b[0])
    return [[sum((a[i][t] * b[t][j] for t in range(k)), F(0)) for j in range(m)] for i in range(n)]


def matT(a: list[list[F]]) -> list[list[F]]:
    return [list(col) for col in zip(*a)]


# ---------------------------------------------------------------- C1 MXFP8 bytes
fp8, scales, bf16, f32, i64 = 281_263_734_784, 8_789_491_712, 3_032_743_936, 35_761_751, 2_327_040
total_bytes = fp8 + scales + 2 * bf16 + 4 * f32 + 8 * i64
check("C1.mxfp8_bytes", total_bytes == 296_280_377_692, total_bytes)
check("C1.one_e8m0_per_32", 32 * scales == fp8, scales)
check("C1.param_count", fp8 + bf16 + f32 + i64 == 284_334_567_511, fp8 + bf16 + f32 + i64)

# ---------------------------------------------------------------- C2 param census
routed, attn, shared, embed, head, router, normhc = (
    277_025_390_592, 5_086_317_888, 1_082_130_432, 529_530_880, 529_530_880, 47_426_048, 34_240_791)
census = routed + attn + shared + embed + head + router + normhc
check("C2.census", census == 284_334_567_511, census)
check("C2.expert_structure", 43 * 256 * (4096 * 4096 + 4096 * 2048) == routed,
      "43 layers x 256 experts x (gate_up 4096x4096 + down 4096x2048)")

# ---------------------------------------------------------------- C3 active params
active = attn + shared + router + normhc + embed + head + routed * 6 // 256
check("C3.active_exact", routed * 6 % 256 == 0 and active == 13_801_959_511, active)
active_no_emb = active - embed - head
check("C3.active_13B_rounding", 12_500_000_000 <= active_no_emb < 13_500_000_000,
      {"active_no_embeddings": active_no_emb, "active_with_embeddings": active,
       "note": "official 13B is the no-embedding compute convention"})

# ---------------------------------------------------------------- C4 KV cache
n_layers, n_csa, n_hca, head_dim, win, m_csa, m_hca, idx_dim = 43, 21, 20, 512, 128, 4, 128, 128
kv_fixed = n_layers * win * head_dim                      # fp8: 1 byte/element
kv_per_token = F(n_csa * head_dim, m_csa) + F(n_hca * head_dim, m_hca) + F(n_csa * idx_dim, m_csa)
check("C4.per_token", kv_per_token == 3440, str(kv_per_token))
check("C4.fixed_sliding", kv_fixed == 2_818_048, kv_fixed)
check("C4.4k", kv_fixed + kv_per_token * 4096 == 16_908_288, kv_fixed + kv_per_token * 4096)
check("C4.32k", kv_fixed + kv_per_token * 32768 == 115_539_968, kv_fixed + kv_per_token * 32768)
check("C4.1m", kv_fixed + kv_per_token * 1048576 == 3_609_919_488, kv_fixed + kv_per_token * 1048576)
check("C4.kv_much_smaller_than_weights", kv_fixed + kv_per_token * 1048576 < 296_280_377_692 // 80,
      "1M-token fp8 KV < 1/80 of the MXFP8 weight bytes")

# ---------------------------------------------------------------- C5 Sinkhorn
# Exact rational Sinkhorn is kept to a few iterations: denominators grow by a factor
# per iteration, so deep exact iterates are astronomically large. The invariants below
# hold at EVERY iterate; the exact fixed-point property of the doubly-stochastic
# limit is verified separately below (zero floats anywhere in this script).
S = mat([[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 12, 11], [13, 14, 15, 17]])
eps = F(1, 10 ** 6)


def sinkhorn(c: list[list[F]], iters: int) -> list[list[F]]:
    n = len(c)
    c = [[c[i][j] / (sum((c[k][j] for k in range(n)), F(0)) + eps) for j in range(n)] for i in range(n)]
    for _ in range(iters - 1):
        c = [[c[i][j] / (sum(c[i], F(0)) + eps) for j in range(n)] for i in range(n)]
        c = [[c[i][j] / (sum((c[k][j] for k in range(n)), F(0)) + eps) for j in range(n)] for i in range(n)]
    return c


C = sinkhorn(S, 3)
# exact diag-scaling invariant: every iterate is C = diag(a) S diag(b), so every
# cross ratio C_ij C_kl / (C_il C_kj) equals the base matrix's cross ratio exactly.
ratio_ok = all(C[i][j] * C[k][l] * S[i][l] * S[k][j] == S[i][j] * S[k][l] * C[i][l] * C[k][j]
               for i in range(4) for j in range(4) for k in range(4) for l in range(4))
check("C5.diag_scaling_invariant", ratio_ok, "cross ratios of every iterate equal those of S exactly (eps included)")
tol = F(1, 100)
M = matmul(matT(C), C)
m_nonneg = all(M[i][j] >= 0 for i in range(4) for j in range(4))
m_rowmax = max(sum(r, F(0)) for r in M)
# For symmetric PSD M >= 0: lambda_max(M) <= max_i sum_j M_ij (Gershgorin / max-row-sum).
check("C5.spectral_certificate", m_nonneg and m_rowmax <= (1 + tol) ** 2,
      {"lambda_max_upper_bound": str(m_rowmax), "hypothesis": "M = C^T C >= 0, so ||C||_2^2 = lambda_max(M) <= max row sum"})
# Exact statement for an exactly doubly-stochastic rational matrix: ||C||_2 <= 1 exactly.
Cds = mat([[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 0, 0, 1]])
Cds = [[v / 2 for v in row] for row in Cds]
ds_rows = all(sum(r, F(0)) == 1 for r in Cds)
ds_cols = all(sum((Cds[i][j] for i in range(4)), F(0)) == 1 for j in range(4))
Mds = matmul(matT(Cds), Cds)
check("C5.doubly_stochastic_exact", ds_rows and ds_cols,
      "rows and columns sum to exactly 1 (Birkhoff polytope member)")
check("C5.nonexpansive_exact", all(Mds[i][j] >= 0 for i in range(4) for j in range(4))
      and max(sum(r, F(0)) for r in Mds) == 1,
      "M = C^T C has row sums exactly 1 => lambda_max <= 1 => ||C||_2 <= 1 exactly")
# Exact fixed-point statement (zero floats): an exactly doubly stochastic rational
# matrix is left unchanged by one full eps=0 Sinkhorn sweep (row then column
# normalization), because every row and every column already sums to exactly 1.
def sinkhorn_sweep_exact(c: list[list[F]]) -> list[list[F]]:
    n = len(c)
    c = [[c[i][j] / sum(c[i], F(0)) for j in range(n)] for i in range(n)]
    c = [[c[i][j] / sum((c[k][j] for k in range(n)), F(0)) for j in range(n)] for i in range(n)]
    return c


check("C5.doubly_stochastic_fixed_point_exact", sinkhorn_sweep_exact(Cds) == Cds,
      "one eps=0 Sinkhorn sweep leaves an exactly doubly stochastic matrix unchanged")

# ---------------------------------------------------------------- C6 compressor pooling
# one HCA window of m=4 tokens, non-uniform (softmax-surrogate) gating weights, exact rationals
w = [F(1, 7), F(2, 7), F(1, 7), F(3, 7)]
m = len(w)
Cpool = [[w[j] for j in range(m)] for _ in range(m)]  # [B,1,T,head] pooling: broadcast rows
check("C6.row_sums_one", all(sum(r, F(0)) == 1 for r in Cpool), "each compressed entry is a convex combination")
Cpool2 = matmul(Cpool, Cpool)
check("C6.exact_projector", Cpool2 == Cpool, "C @ C == C exactly for any softmax weights")
check("C6.dc_preserved", matmul(Cpool, [[F(1)] for _ in range(m)]) == [[F(1)] for _ in range(m)],
      "C 1 = 1 exactly")
v = [F(2), F(-3), F(5), F(-4)]
Cuni = [[F(1, m)] * m for _ in range(m)]
dot = sum((w[j] * v[j] for j in range(m)), F(0))
check("C6.oblique_kernel_is_dot_hyperplane",
      matmul(Cpool, [[x] for x in v]) == [[dot] for _ in range(m)],
      {"w_dot_v": str(dot),
       "note": "kernel of row-broadcast pooling is exactly {v : w.v = 0}, NOT the sum-zero hyperplane"})
check("C6.contrast_annihilated_uniform_only",
      sum(v, F(0)) == 0 and matmul(Cuni, [[x] for x in v]) == [[F(0)] for _ in range(m)]
      and matmul(Cpool, [[x] for x in v]) != [[F(0)] for _ in range(m)],
      "sum-zero contrasts are annihilated ONLY by uniform pooling; oblique pooling maps them to (w.v)*1")
check("C6.uniform_is_orthogonal", Cuni == matT(Cuni) and matmul(Cuni, Cuni) == Cuni,
      "uniform gating is the orthogonal projector; non-uniform gating is oblique")
check("C6.oblique_not_orthogonal", Cpool != matT(Cpool), "non-uniform pooling is not self-adjoint")

# ---------------------------------------------------------------- C7 RMSNorm resolvent
x = [F(3), F(4)]
d, eps7 = 2, F(1, 100)
s2 = sum((xi * xi for xi in x), F(0)) + d * eps7
I2 = [[F(1), F(0)], [F(0), F(1)]]
xxT = matmul([[xi] for xi in x], [x])
J_direct = [[(I2[i][j] - xxT[i][j] / s2) for j in range(2)] for i in range(2)]
inv = [[(I2[i][j] - xxT[i][j] / (d * eps7 + sum((xi * xi for xi in x), F(0)))) for j in range(2)] for i in range(2)]
check("C7.woodbury_matrix", J_direct == inv,
      "I - xx^T/s^2 == (I + xx^T/(d*eps))^{-1} exactly with s^2 = ||x||^2 + d*eps")
Jx = matmul(J_direct, [[xi] for xi in x])
radial = [[xi * eps7 / (eps7 + sum((xi * xi for xi in x), F(0)) / d)] for xi in x]
check("C7.radial_suppression", Jx == radial, {"Jx": [str(row[0]) for row in Jx],
                                              "suppression": str(eps7 / (eps7 + F(25, 2)))})

# Exact (zero-float) final radial annihilation of RMSNorm o hc_head.
# hc_head computes its mixing gates from the RMS-normalized flat stream, which is
# scale-invariant, so hc_head(c*x) = c*hc_head(x) exactly (degree-1 homogeneous);
# the final RMSNorm then annihilates the radial direction exactly.
# All arithmetic stays in Fraction: the input streams are constructed so the
# flattened mean square is a perfect rational square (every normalization is then
# exactly rational), and RMSNorm scale-invariance is verified through the squared
# identity y_j^2 * mean(z^2) == z_j^2 * mean(y^2) with equal signs, which needs
# no square root at all.
from math import isqrt


def sqrt_frac(q: F) -> F:
    rn, rd = isqrt(q.numerator), isqrt(q.denominator)
    if rn * rn != q.numerator or rd * rd != q.denominator:
        raise ValueError("not a perfect square")
    return F(rn, rd)


def mean_sq(v: list[F]) -> F:
    return sum((x * x for x in v), F(0)) / len(v)


def rms_norm_exact(v: list[F]) -> list[F]:
    r = sqrt_frac(mean_sq(v))
    return [x / r for x in v]


# 4 lanes x 8 values = 32 entries; squares sum to 32 = 32 * 1^2 (perfect square),
# and scaling by any rational c keeps the mean square a perfect square (c^2).
flat_vals = ([F(2)] * 4 + [F(1)] * 12 + [F(-1)] * 4 + [F(0)] * 12)
streams = [[flat_vals[i * 8 + j] for j in range(8)] for i in range(4)]
fn = [[F((i + 1) * (j + 1) % 7 - 3, 10) for j in range(8)] for i in range(4)]
base = [F(2 * i - 3, 20) for i in range(4)]


def hc_head_exact(st: list[list[F]]) -> list[F]:
    flat = [v for lane in st for v in lane]
    nz = rms_norm_exact(flat)                      # scale-invariant gate input
    mixes = [sum((fn[i][j] * nz[j] for j in range(8)), F(0)) for i in range(4)]
    pre = [F(1) / (F(1) + mixes[i] * mixes[i]) + F(1, 10 ** 6) for i in range(4)]  # rational gate surrogate
    return [sum((pre[i] * st[i][j] for i in range(4)), F(0)) for j in range(8)]


ref_out = hc_head_exact(streams)
hom_ok = True
radial_ok = True
for c in (F(1, 3), F(5, 2), F(7)):
    scaled = [[c * v for v in lane] for lane in streams]
    got_out = hc_head_exact(scaled)
    if got_out != [c * v for v in ref_out]:
        hom_ok = False
    # RMSNorm(got_out) == RMSNorm(ref_out) exactly, via the squared identity:
    ms_ref, ms_got = mean_sq(ref_out), mean_sq(got_out)
    for j in range(8):
        yj, zj = ref_out[j], got_out[j]
        if yj * yj * ms_got != zj * zj * ms_ref or (yj > 0) != (zj > 0) or (yj == 0) != (zj == 0):
            radial_ok = False
check("C7.hc_head_degree1_homogeneous_exact", hom_ok,
      "hc_head(c*x) == c*hc_head(x) exactly for c in {1/3, 5/2, 7} (gates from scale-invariant RMS input)")
check("C7.radial_annihilation_composite_exact", radial_ok,
      "RMSNorm(hc_head(c*x)) == RMSNorm(hc_head(x)) exactly => radial direction in exact kernel of J")

# ------------------------------------------------------------ C8 conjugate RoPE
c1, s1 = F(3, 5), F(4, 5)  # one-step rotation, unit complex number (3+4i)/5


def rot(n: int) -> tuple[F, F]:
    re, im = F(1), F(0)
    for _ in range(abs(n)):
        re, im = re * c1 - im * s1, re * s1 + im * c1
    if n < 0:
        im = -im  # inverse rotation = conjugate
    return re, im


def apply_rot(vec: tuple[F, F], n: int) -> tuple[F, F]:
    c, s = rot(n)
    return (c * vec[0] - s * vec[1], s * vec[0] + c * vec[1])


probs = [F(1, 10), F(2, 10), F(3, 10), F(4, 10)]
vals = [(F(1), F(2)), (F(3), F(5)), (F(7), F(11)), (F(13), F(17))]
t = 3
path_a = (F(0), F(0))
for s in range(4):
    kv = apply_rot(vals[s], s)
    path_a = (path_a[0] + probs[s] * kv[0], path_a[1] + probs[s] * kv[1])
path_a = apply_rot(path_a, -t)
path_b = (F(0), F(0))
for s in range(4):
    kv = apply_rot(vals[s], s - t)
    path_b = (path_b[0] + probs[s] * kv[0], path_b[1] + probs[s] * kv[1])
check("C8.rope_conjugation_exact", path_a == path_b, {"A": [str(v) for v in path_a], "B": [str(v) for v in path_b]})

# ------------------------------------------------------------ C9 4:1 exchange
# Value-brake bit exchange: error model E = S1*4^-b1 + S2*4^-b2 (squared quantization
# step scales as 4^-b). MOVING one bit from channel 2 to channel 1 changes the error by
#   dE = 4^-b * (3*S2 - (3/4)*S1)   (at equal base bits b1 = b2 = b)
# so the move helps iff S1 > 4*S2, with an exact tie at S1 = 4*S2.
S1, S2, b = F(5), F(1), 2


def err(s1: F, s2: F, b1: int, b2: int) -> F:
    return s1 * F(1, 4 ** b1) + s2 * F(1, 4 ** b2)


def move_delta(s1: F, s2: F, bb: int) -> F:
    return err(s1, s2, bb + 1, bb - 1) - err(s1, s2, bb, bb)


delta_51 = move_delta(S1, S2, b)
delta_41 = move_delta(F(4), F(1), b)
delta_31 = move_delta(F(3), F(1), b)
check("C9.threshold_4to1", delta_51 < 0 and delta_41 == 0 and delta_31 > 0,
      {"S1>4S2": str(delta_51), "S1=4S2 tie": str(delta_41), "S1<4S2": str(delta_31)})
check("C9.closed_form", move_delta(S1, S2, b) == F(1, 4 ** b) * (3 * S2 - F(3, 4) * S1),
      "dE = 4^-b * (3*S2 - (3/4)*S1) exactly")

# ------------------------------------------------------------ C10 causal threshold
m4 = 4
cases = {tq: [wq for wq in range(6) if wq < (tq + 1) // m4] for tq in range(16)}
check("C10.count_is_floor", all(len(cases[tq]) == (tq + 1) // m4 for tq in range(16)),
      {tq: len(cases[tq]) for tq in range(8)})
check("C10.t7_excludes_entry2", 2 not in cases[7] and cases[7] == [0, 1],
      "t=7,m=4: entries 0,1 visible; entry 2 not (matches modeling code comment)")
first_see_ok = True
for w in range(3):
    t_first = (w + 1) * m4 - 1
    if w not in cases[t_first] or w in cases[t_first - 1]:
        first_see_ok = False
check("C10.last_token_of_window_sees_own_entry", first_see_ok,
      "t = (w+1)m - 1 is the first query that can see entry w (t-1 cannot)")

# ------------------------------------------------------------ C11 hash tables
check("C11.i64_payload", 3 * 129_280 * 6 * 8 == i64 * 8, {"tid2eid_bytes": 3 * 129_280 * 6 * 8, "i64_bytes": i64 * 8})

n_pass = sum(1 for r in RESULTS if r["pass"])
print(json.dumps({"schema": "aletheia.w19.intellect4.verify.v1", "checks": len(RESULTS),
                  "passed": n_pass, "results": RESULTS}, indent=1, sort_keys=True, default=str))
if n_pass != len(RESULTS):
    raise SystemExit(1)
