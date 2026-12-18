# STAGE1 Inkling-2 Tomography — FINDINGS (CPU-only, seed 42, 10k perms, alpha 0.05)
Run: 324/1244 tensors sampled, 401.56 MiB (421,070,784 B) downloaded, runtime 96.6s (fetch 53.5 + compute 40.9). Script SHA-256 c4fcd640…9d9e5. 0 bare asserts; STAGE1_RESULTS.json valid.

FAMILIES (median rel_frob / cos_sim / PR÷min(m,n) / top1 / top8 energy):
controller n=144: 0.5061 / 0.8664 / 0.874 / 3.33% / 20.72%
attn_proj n=24: 0.4721 / 0.8879 / 0.503 / 0.48% / 2.66%
router n=24: 0.2738 / 0.9624 / 0.523 / 7.11% / 23.04%
expert n=24: 0.2672 / 0.8020 / — / — / —
norm n=58: 0.0724 / 0.9989 / 0.0004 / 100% / 100%
attn_res_cross n=50: 0.2563 / 0.9676 / 0.0004 / 100% / 100%

CONTROLLERS (rel_frob/rel_spec/cos, n=48 each): down 0.4660/0.3332/0.8908, forget 0.5397/0.1972/0.8429, gain 0.5186/0.2137/0.8570. Components (n=36 each): attn 0.5028, k 0.5523, v 0.5010, mlp 0.4811.

ZONES (median rel_frob): routers pre_loop 0.2879, looped 0.2751, post_nvfp4 0.1764, tail_mxfp8 0.1965. Attn Q/K/V/O: 0.5411/0.4685/0.3684/0.4194; by zone pre 0.5560, loop 0.4582, post 0.3927, tail 0.4173. All tensors: pre 0.2709 (n=44), looped 0.4662 (n=228), post 0.2353 (n=18), tail 0.2279 (n=29).

NVFP4 experts — nibble flip% / byte flip% / FP8 scale changed% / rel shift (w13, w2):
L0: 83.26, 83.31 / 97.22, 97.24 / 87.18, 86.66 / 0.229, 0.203
L5: 84.57, 84.38 / 97.63, 97.58 / 88.63, 87.01 / 0.227, 0.218
L11: 81.95, 80.96 / 96.74, 96.37 / 87.25, 85.09 / 0.256, 0.187
L17: 82.26, 81.14 / 96.80, 96.38 / 87.04, 87.17 / 0.228, 0.221
L19: 80.12, 78.32 / 96.05, 95.28 / 85.06, 83.00 / 0.181, 0.174
Mean nibble flip 82.03% (median 82.11%).

MXFP8 L22: w13 byte flip 95.82%, rel_frob 0.6309, cos 0.8008, scale changed 20.62%, rel shift 0.0018; w2 byte flip 95.45%, rel_frob 0.6275, cos 0.8032, scale changed 20.30%, rel shift 0.0018.

HYPOTHESES (raw p → Holm-Bonferroni; 16 tests, 8 rejected @ 0.05):
H1 MIXED: vs attention FALSIFIED (MW p=0.669, perm p=0.794; medians 0.4788 vs 0.4721), vs router PASS (MW p=2.17e-09, perm p=1e-04); erank vs attn p=9.27e-15, vs router p=3.02e-14.
H2 PASS: role KW H=41.25 p=1.10e-09; components KW p=4.76e-06; down<gain<forget; forget_vs_gain raw p=0.0428 → Holm 0.299 ns.
H3 PARTIAL: router KW p=0.00445 (Holm 0.040) and norm KW p=2.11e-05 reject; attn_proj p=0.138, expert p=0.552 ns.
H4 FALSIFIED: controller delta subspaces orthogonal — mean cos −0.00021 vs null −7.8e-06, MW p=0.919, perm p=0.992.
H5 MIXED: NVFP4 nibble 82.0% vs MXFP8 byte flip 95.6%, MW p=0.0303 raw → Holm 0.242 ns.

#1 SURPRISE: norm & attn_res_cross deltas are effectively rank-1 — PR/min(m,n)≈0.0004 with top-1 energy 100.00% (one direction = all delta energy) vs controllers PR 0.87. Corollaries: H4 subspaces orthogonal; MXFP8 L22 scales nearly unchanged (20% changed, shift 0.0018) while 95.6% of weight bytes flipped.
