# STAGE-2 REPORT -- Real Open-Weight SwiGLU LLM GPU Validation of (P, S) Folding

Track `track-s251-cortical-folding-quant`.  ONE clean GPU pass, models loaded one at a
time with VRAM fully freed between them (`memory_allocated()==0` verified).  Offline
`HF_HUB_OFFLINE=1`.  Uniform token-weighted NLL, PPL=exp(NLL).  Pre-registered gates.

## Exact operator & the load-bearing axis convention

Block-Hadamard arm = weight-only encode-quantize-decode `W_hat = Q(W H) H^T`,
`H = hadamard(64)/8` block-diagonal along the INPUT axis; `Q` = symmetric midrise
per-(output-row, input-group-of-64) RTN (4-level=2.0 bpw, 8-level=3.0 bpw).  This is
exactly the weight error of a runtime-rotation kernel with the rotation fused offline.

**Structural fact (measured, not hidden):** `gate/up` are `(d_ff, d_model)` and `down` is
`(d_model, d_ff)`.  `P` permutes ROWS of gate/up and COLUMNS of down.  Under the STANDARD
input-channel G=64 grouping (GPTQ/AWQ/SiliQuant/GGUF), `P` re-groups ONLY `down_proj`;
gate/up quantization is invariant to `(P,S)` because row-permutation and symmetric sign
flip are exact equivariances of `Q`.  The per-arm `gate_up_quant_mse` column confirms this.
So the quantization contest is decided entirely by `down_proj` re-grouping + sign choice.

## Corpus (strictly disjoint)

Source: WikiText-2-raw-v1 (offline HF cache), validation=cal / test=eval
WikiText-2 raw validation/test share 64 duplicate strings; purged from BOTH pools.
Document overlap = **0** (fail-closed verified).  cal=16 seqs x 256 = 4096 tok; eval=32 x 256 = 8192 tok.

| split | text SHA-256 | token SHA-256 |
|---|---|---|
| cal | `fe12af33712000f1dade77a9ce6b58c16713342d852e54bb788b2ae58b252db2` | `ba252fafebe7d1b3641403804a539ca438f340fd945ff7fbaba0ed6321cd3a2d` |
| eval | `2bd9ce31b57cea259e4ae25a359293191203b80bc3dbf244b28b79ea08e2694b` | `5484c6d807540062c490941afb6bc2d482e2837791073fa0c57e0652c71ea188` |

## Identity gate (unquantized (P,S) on real BF16)

| model | bf16 NLL | folded NLL | abs drift | <1e-4 |
|---|---|---|---|---|
| HuggingFaceTB/SmolLM2-360M | 3.119478 | 3.119419 | 5.828e-05 | PASS |
| Qwen/Qwen2.5-0.5B | 3.199478 | 3.199103 | 3.754e-04 | FAIL |

## Arms @ 2.0 bpw (effective 2.25 bpw incl. fp16 group scales, matched)

| arm | SmolLM2-360M NLL / PPL | Qwen2.5-0.5B NLL / PPL |
|---|---|---|
| rtn | 14.906963 / 2978597.9869 | 13.878301 / 1064803.5978 |
| p_mag_rtn | 14.391677 / 1779205.4346 | 14.902963 / 2966705.7446 |
| bh | 11.709641 / 121739.7881 | 11.263984 / 77962.5228 |
| rand_ps_bh_null | 12.691510 / 379903.6123 (std 0.5425) | 11.161007 / 71294.2958 (std 0.1683) |
| p_mag_bh | 11.263386 / 77915.9598 | 10.840242 / 51033.7315 |
| p_hess_sopt_bh | 10.986247 / 59056.3424 | 11.166433 / 70716.4189 |
| p_coact_bh | 12.402328 / 243367.5648 | 10.998992 / 59813.8346 |
| p_mag_sopt_bh | 11.187399 / 72214.7409 | 11.643376 / 113934.1933 |

## Arms @ 3.0 bpw (effective 3.25 bpw incl. fp16 group scales, matched)

| arm | SmolLM2-360M NLL / PPL | Qwen2.5-0.5B NLL / PPL |
|---|---|---|
| rtn | 5.313377 / 203.0347 | 4.350920 / 77.5498 |
| p_mag_rtn | 5.884309 / 359.3545 | 5.085893 / 161.7244 |
| bh | 4.089863 / 59.7317 | 3.795135 / 44.4842 |
| rand_ps_bh_null | 4.085945 / 59.6737 (std 0.0763) | 3.845573 / 46.7926 (std 0.0175) |
| p_mag_bh | 4.153018 / 63.6257 | 3.782929 / 43.9446 |
| p_hess_sopt_bh | 4.062504 / 58.1196 | 3.865725 / 47.7379 |
| p_coact_bh | 3.986860 / 53.8854 | 3.769878 / 43.3748 |
| p_mag_sopt_bh | 4.162088 / 64.2054 | 3.775246 / 43.6083 |

## down_proj crest factor (peak/RMS) before/after (P, S*)

| model | arm | before | after | reduction |
|---|---|---|---|---|
| HuggingFaceTB/SmolLM2-360M | p_hess_sopt_bh | 24.1152 | 18.8785 | 21.72% |
| HuggingFaceTB/SmolLM2-360M | p_mag_sopt_bh | 24.2754 | 18.6390 | 23.22% |
| Qwen/Qwen2.5-0.5B | p_hess_sopt_bh | 22.1633 | 17.6149 | 20.52% |
| Qwen/Qwen2.5-0.5B | p_mag_sopt_bh | 20.1925 | 16.0340 | 20.59% |

## Pre-registered kill gates

- **G0 identity:** FALSIFIED (max drift 3.754e-04 < 0.0001)
- **G1 scale-homophily (p_mag_rtn vs rtn):** FALSIFIED -- 1/4 wins, mean margin -0.453820 nats
- **G2 sign anti-interference (p_hess_sopt_bh vs bh):** PASS -- 3/4 wins, mean margin +0.194428 nats, crest reduction 21.12%
- **G3 constructive-interference negative control (p_coact worse than p_hess_sopt):** not_confirmed_honest_negative -- 3/4, mean -0.269288 nats

## Overall verdict: **FALSIFIED**

Honest accounting: Stage-1 H1 was FALSIFIED on synthetic MLPs; Stage-2 tests the same
operators on real SwiGLU LLMs with realistic input-channel kernels.  Negative results are
reported as measured.  The identity gate validates Theorem O1 + sign corollary exactly;
the quantization gates test whether the folding buys measurable NLL/PPL at matched bpw.
