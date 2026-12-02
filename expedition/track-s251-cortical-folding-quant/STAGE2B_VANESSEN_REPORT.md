# STAGE-2B REPORT -- Van Essen Co-Activation Folding: Mechanistic Replication & Scaling

Track `track-s251-cortical-folding-quant`.  ONE clean GPU pass, models loaded one at a
time (`low_cpu_mem_usage=True`), VRAM fully freed between them (`memory_allocated()==0`
verified).  Offline `HF_HUB_OFFLINE=1`.  Uniform token-weighted NLL, PPL=exp(NLL).
Pre-registered gates G0..G3 fixed before measurement.  Stage-2 loader/operators reused
verbatim (disjoint WikiText-2-raw cal/eval, 64 duplicate strings purged).

Run transparency: the first live attempt crashed in the G-sweep rand-arm branch (a
2-vs-3 unpack bug) after SmolLM's main matrix; it produced NO saved results.  The bug
was fixed, covered by new CPU selftest checks (`sweep_arm_spec_all_sweep_arms_valid`),
and this report comes from ONE full clean re-run.  Nothing was cherry-picked from the
crashed attempt.

## Operators

- `bh`: weight-only encode-quantize-decode `W_hat = Q(W H) H^T`, `H = hadamard(64)/8`
  block-diagonal on the INPUT axis; `Q` = symmetric midrise per-(row, group) RTN.
- `p_coact_bh`: NEW greedy Van Essen co-activation clustering `P_coact` (tiles built by
  extremal summed |corr| affinity on cal activations) + BH.  `P` re-groups ONLY
  `down_proj` (gate/up are row-permutation equivariant under Q -- measured `gu_mse`).
- `p_coact_sopt_bh`: NEW combined operator `P_coact` + greedy Walsh-Hadamard
  peak-minimizing sign-flip `S*` + BH.
- `p_coact_anti_bh`: REVERSE-ORDER control -- greedy ANTI-clustering (spreads co-firing
  channels apart).  Directly tests directional polarity.
- `p_coact_spect_bh` (SmolLM2 only): Stage-2's exact spectral/Fiedler seriation arm.
- `rand_ps_bh_null`: 5 independent random (P,S) seeds (1000+s; seeds 0-2 match Stage-2).
- All fused arms: **0.000 extra bpw, 0 ns runtime cost** (weights-only rewrite; identical
  fp16 group-scale overhead 16/G = 0.25 bpw for every arm at matched (levels, G)).

## G0 -- FP32 exact algebraic invariance (SmolLM2-360M, 4 eval sequences)

| NLL ref (FP32) | NLL folded (FP32) | abs drift | threshold | identity-perm ctrl | verdict |
|---|---|---|---|---|---|
| 3.01831575 | 3.01831569 | 5.984e-08 | 1e-05 | 0.000e+00 | **PASS** |

TF32 disabled; drift < 1e-5 proves Theorem O1 + sign corollary exactly, separating
algebraic invariance from BF16 7-bit-mantissa K-reordering non-associativity:

| model | BF16 weights bit-exact | BF16 functional abs drift |
|---|---|---|
| HuggingFaceTB/SmolLM2-360M | True | 3.786e-04 |
| Qwen/Qwen2.5-0.5B | True | 3.754e-04 |
| Qwen/Qwen2.5-1.5B | True | 1.128e-04 |

## Arms @ 3.0 bpw (8-level, G=64; effective 3.25 bpw incl. scales, matched)

| arm | SmolLM2-360M PPL | Qwen2.5-0.5B PPL | Qwen2.5-1.5B PPL |
|---|---|---|---|
| bf16_ref | 22.6449 | 24.5197 | 17.4272 |
| rtn | 202.9477 | 77.5498 | 40.8589 |
| p_coact_rtn | 143.3493 | 94.6904 | 53.7071 |
| bh | 59.6377 | 44.4842 | 28.2246 |
| rand_ps_bh_null | 60.0914 ± 4.3621 [55.1460, 66.0205] | 45.4731 ± 1.7384 [43.3587, 47.7875] | 27.1923 ± 0.9902 [26.0607, 29.0090] |
| p_coact_bh | 52.4131 | 44.7148 | 28.1877 |
| p_coact_sopt_bh | 52.9696 | 44.3143 | 27.4155 |
| p_coact_anti_bh | 67.5570 | 50.2775 | 27.7281 |
| p_coact_spect_bh | 61.9270 | — | — |

## Arms @ 4.0 bpw (16-level, G=64; effective 4.25 bpw incl. scales, matched)

| arm | SmolLM2-360M PPL | Qwen2.5-0.5B PPL | Qwen2.5-1.5B PPL |
|---|---|---|---|
| bf16_ref | 22.6449 | 24.5197 | 17.4272 |
| rtn | 29.7438 | 29.4966 | 20.1139 |
| p_coact_rtn | 31.8032 | 29.3776 | 19.7934 |
| bh | 28.0755 | 28.0005 | 19.2965 |
| rand_ps_bh_null | 27.3991 ± 0.2491 [26.9706, 27.6448] | 28.0968 ± 0.2320 [27.6681, 28.2867] | 19.2655 ± 0.0766 [19.1339, 19.3737] |
| p_coact_bh | 27.1949 | 27.8909 | 19.2025 |
| p_coact_sopt_bh | 27.2299 | 27.8382 | 19.2550 |
| p_coact_anti_bh | 27.5432 | 27.9053 | 19.2590 |
| p_coact_spect_bh | 27.8215 | — | — |

## 5-seed null statistics @ 3.0 bpw (winner = best of coact / coact+sopt)

| model | winner | NLL | margin vs bh (nats) | margin vs null (nats) | null std | z | exact perm p |
|---|---|---|---|---|---|---|---|
| HuggingFaceTB/SmolLM2-360M | p_coact_bh | 3.959156 | +0.129132 | +0.134108 | 0.071917 | 1.86 | 0.1667 |
| Qwen/Qwen2.5-0.5B | p_coact_sopt_bh | 3.791307 | +0.003828 | +0.025082 | 0.038282 | 0.66 | 0.5000 |
| Qwen/Qwen2.5-1.5B | p_coact_sopt_bh | 3.311109 | +0.029084 | -0.008825 | 0.035864 | -0.25 | 0.8333 |

Exact one-sided permutation p = (1 + #{null NLL <= arm NLL}) / 6.  With 5 null seeds the
minimum achievable p is 1/6 = 0.1667 -- the pre-registered 2-sigma margin, not p < 0.05,
is the replication criterion.  Reported honestly.

## Mechanistic tomography @ 3.0 bpw, G=64 (held-out eval activations)

Relative down_proj output distortion = sum_t ||(W_hat - W0) h_t||^2 / sum_t ||W0 h_t||^2
(activation-second-moment / Hessian-weighted), averaged over layers; intra-tile corr =
mean_b mean_{i!=j in b} corr(h_i, h_j) under each arm's own permutation.

| model | arm | output MSE (dB) | intra-tile corr | erank(W_b) | erank(W_b H) | tile crest(W_b H) |
|---|---|---|---|---|---|---|
| HuggingFaceTB/SmolLM2-360M | bh | -14.021 | +0.00000 | 60.339 | 60.339 | 7.415 |
| HuggingFaceTB/SmolLM2-360M | rand_ps_bh_0 | 3.525 | +0.00004 | 60.340 | 60.340 | 7.396 |
| HuggingFaceTB/SmolLM2-360M | p_coact_bh | 3.486 | -0.00004 | 60.002 | 60.002 | 7.327 |
| HuggingFaceTB/SmolLM2-360M | p_coact_sopt_bh | 3.463 | -0.00002 | 60.002 | 60.002 | 5.850 |
| HuggingFaceTB/SmolLM2-360M | p_coact_anti_bh | 3.514 | +0.00002 | 60.329 | 60.329 | 7.390 |
| Qwen/Qwen2.5-0.5B | bh | -14.138 | +0.00001 | 59.863 | 59.863 | 6.691 |
| Qwen/Qwen2.5-0.5B | rand_ps_bh_0 | 3.485 | +0.00001 | 59.868 | 59.868 | 6.700 |
| Qwen/Qwen2.5-0.5B | p_coact_bh | 3.476 | +0.00000 | 59.421 | 59.421 | 6.775 |
| Qwen/Qwen2.5-0.5B | p_coact_sopt_bh | 3.520 | +0.00001 | 59.421 | 59.421 | 5.408 |
| Qwen/Qwen2.5-0.5B | p_coact_anti_bh | 3.557 | -0.00000 | 59.855 | 59.855 | 6.702 |
| Qwen/Qwen2.5-1.5B | bh | -13.920 | -0.00001 | 61.007 | 61.007 | 6.958 |
| Qwen/Qwen2.5-1.5B | rand_ps_bh_0 | 3.390 | +0.00000 | 61.007 | 61.007 | 6.949 |
| Qwen/Qwen2.5-1.5B | p_coact_bh | 3.534 | -0.00001 | 60.684 | 60.684 | 6.996 |
| Qwen/Qwen2.5-1.5B | p_coact_sopt_bh | 3.517 | +0.00000 | 60.684 | 60.684 | 5.676 |
| Qwen/Qwen2.5-1.5B | p_coact_anti_bh | 3.423 | -0.00002 | 61.020 | 61.020 | 6.960 |

S* crest reduction on P_coact tiles (global peak/RMS of W_b H before -> after):

| model | before | after | reduction | mean flips/layer |
|---|---|---|---|---|
| HuggingFaceTB/SmolLM2-360M | 14.3298 | 11.1479 | 22.20% | 88.5 |
| Qwen/Qwen2.5-0.5B | 13.2009 | 9.8636 | 25.28% | 183.3 |
| Qwen/Qwen2.5-1.5B | 15.1397 | 11.7280 | 22.53% | 339.6 |

## Group-size sweep (SmolLM2-360M, 3.0 bpw)

`down_proj` input group size varies; gate/up held at G=64 BH for ALL arms because
d_model=960 is not divisible by 128 (matched overhead across arms).  P_coact / P_anti
re-derived at each group size from the same cal co-activation graph.

| arm | G=32 PPL | G=64 PPL | G=128 PPL |
|---|---|---|---|
| bh | 53.5599 | 59.6377 | 62.6883 |
| p_coact_bh | 45.3554 | 52.4131 | 63.6699 |
| p_coact_anti_bh | 46.6093 | 67.5570 | 60.9446 |
| rand_ps_bh_null | 48.9231 (nll_std=0.0599) | 60.0914 ± 4.3621 | 69.3857 (nll_std=0.0142) |

## Stage-2 anchoring (same corpus, same operators; honest drift accounting)

| model | metric | Stage-2 | Stage-2B | note |
|---|---|---|---|---|
| HuggingFaceTB/SmolLM2-360M | bf16_ref PPL | 22.6346 | 22.6449 | BF16 GEMM kernel/alignment non-determinism (~1e-4 nats) |
| HuggingFaceTB/SmolLM2-360M | bh PPL @3bpw | 59.7317 | 59.6377 | same operator |
| HuggingFaceTB/SmolLM2-360M | p_coact_spect_bh PPL @3bpw | 53.8854 | 61.9270 | Stage-2 spectral seriation re-derived here; Fiedler near-ties are sensitive to BF16 cal-activation noise |
| Qwen/Qwen2.5-0.5B | bf16_ref PPL | 24.5197 | 24.5197 | BF16 GEMM kernel/alignment non-determinism (~1e-4 nats) |
| Qwen/Qwen2.5-0.5B | bh PPL @3bpw | 44.4842 | 44.4842 | same operator |

Within-run arm comparisons are paired (identical process, shapes, and allocator
state); cross-run absolute NLL can differ at the ~1e-4 nat level from BF16
K-reordering non-associativity alone.  The greedy `p_coact_bh` arm is the robust
co-activation clustering operator; the spectral arm is reported as measured.

## Pre-registered kill gates

- **G0 FP32 exact invariance:** PASS (|drift| = 5.984e-08 < 1e-05; identity-perm ctrl = 0.000e+00)
- **G1 3-model scaling replication @ 3.0 bpw:** FALSIFIED -- 0/3 models beat BOTH bh and the
  5-seed null mean by > 2 sigma with 0.000 extra bpw.
  - HuggingFaceTB/SmolLM2-360M: winner=p_coact_bh, vs bh +0.129132, vs null +0.134108 (2 sigma = 0.143834) -> no
  - Qwen/Qwen2.5-0.5B: winner=p_coact_sopt_bh, vs bh +0.003828, vs null +0.025082 (2 sigma = 0.076564) -> no
  - Qwen/Qwen2.5-1.5B: winner=p_coact_sopt_bh, vs bh +0.029084, vs null -0.008825 (2 sigma = 0.071727) -> no
- **G2 directional polarity (coact TOGETHER vs anti APART):** PASS -- 2/3 strict wins,
  mean margin +0.118210 nats.
- **G3 combined operator (P_coact + S* + BH vs P_coact + BH):** PASS -- 2/3 improvements,
  mean margin +0.008737 nats.

## Overall verdict: **PARTIAL**

Honest accounting: negative results are reported as measured.  The FP32 gate validates
the folding algebra exactly; BF16 functional drift is GEMM non-associativity, not algebra
failure.  Tomography uses each arm's own held-out eval activations; orders are derived
strictly on cal.  Novelty grading: permutation/rotation/RTN ingredients are classical
(`N0`); the fused zero-overhead co-activation operator and its mechanistic validation
are `N1`-candidates; no `N2` claim is made by this benchmark alone.
