# Stage-1 Verification Report: `EXP-TRANSFORMER-GAUGE-GROUP`

- **Study ID:** `EXP-TRANSFORMER-GAUGE-GROUP`
- **Schema:** `transformer_gauge_stage1_verdict.v1`
- **Law-4 Novelty Claim:** `N1` (honest conservative; prior-art separated in `PREREGISTRATION.md`)
- **Data Provenance:** `synthetic_proxy` (`wc_opti_r05_heavy_tailed_outlier_proxy`, CPU FP64 NumPy, `gpu_used=False`)
- **Preregistration SHA-256:** `049cda72aef0fc0555b9a28ec1597f7677589617ab38ac8474bad59402118a81`
- **Overall In-Script Verdict:** `PASS`

## 1. Kill-Gate Summary (`KG-1..KG-5`)

| Gate | Scope | Status |
|---|---|---|
| `KG-1` Pure-`Init` Lean `4.36.0` | `live_lean_4.36.0` | `PASS` |
| `KG-2` Zero-Shared-Code Exact-Q Oracle | `in_script` | `PASS` |
| `KG-3` Pre-Quantization Equivalence & Obstructions | `in_script` | `PASS` |
| `KG-4` Calibrated CPU Block Quantization | `in_script` | `PASS` |
| `KG-5` `3x -I -B`, `mutate verify_gauge.py 100%`, `audit-check 0` | `external_cli_gates_required` | External CLI receipts (`mutate` targets `verify_gauge.py`) |

## 2. Arm A — Pure-`Init` Lean `4.36.0` Classification of `G_free`

- **Toolchain:** `leanprover/lean4:v4.36.0` (`packages_count=0`)
- **Exported Theorems:** `143` (`VerifyAxioms.lean` coverage `143/143`)
- **Live Build & Kernel Check:** `lake build -- -DwarningAsError=true` (`RC=0`), `leanchecker --fresh GaugeGroup` (`RC=0`), `leanchecker --fresh VerifyAxioms` (`RC=0`)
- **Observed Axioms:** `[]=5`, `[propext]=16`, `[propext, Quot.sound]=122`, `forbidden_axioms_count=0`

## 3. Arm B1 — Zero-Shared-Code Exact-Q Oracle (`oracle.py`, `0` float ops)

- **Family 1 (GQA `V -> O` `GL(d_h)`):** `gqa_gl_invariance_residual=0/1`, `u64_orth_residual=0/1`, `non_orthogonal_gap_kv0=15/1`, `gqa_broadcast_obstruction_err=47107161/616000`
- **Family 2 (RoPE `(C^*)^{d_h/2}` & QK-Norm):** `rope_multiplane_cstar_max_residual=0/1`, `non_cstar_same_pos_residual=0/1`, `non_cstar_rel_pos_obstruction_err=3/2`, `sylvester_4x4_det=784/4225`, `qknorm_nonuniform_gamma_so2_comm_err=4/5`, `qknorm_eps0_scalar_residual=0/1`, `qknorm_eps_pos_scalar_obstruction_err=3200/2728001`, `qknorm_pair_uniform_so2_residual=0/1`, `qknorm_sign_flip_residual=0/1`
- **Family 3 (SwiGLU `up -> down` & Pre-LN):** `swiglu_diag_invariance_residual=0/1`, `swiglu_nondiag_obstruction_err=375808/3049025`, `silu_gate_min_obstruction_gap=1/24`, `preln_shared_3branch_residual=0/1`, `preln_pareto_decoupled_opt=50/1`, `preln_pareto_shared_min=68/1`
- **Family 4 (Joint Block & `D^*` Strict Dominance):** `full_block_output_residual=0/1`, `group_id/inv/comp=0/1/0/1/0/1`, `vo_2ch_phi_dstar=64/1` vs `vo_2ch_phi_r2=289/1` (`ratio=64/289`), `vo_4ch_phi_dstar=88209/1` vs `vo_4ch_phi_r2=3790278/1` vs `overshoot=107268/1`

## 4. Arm B2 — Calibrated CPU `synthetic_proxy` Benchmark (`0` Extra Runtime Ops)

- **Pre-Quantization Functional Equivalence (all 3 regimes x 5 arms x 5 seeds):** `max_prequant_diff_all=2.842e-14 <= 1.000e-12`
- **Empirical Obstruction Probes (`5/5 > 1e-2`):** `gqa_broadcast_mismatch=3.970439`, `qknorm_non_orth_cstar=1.963669`, `qknorm_nonuniform_so2=3.328523`, `rope_non_cstar_diag=0.813937`, `swiglu_nondiag_shear=0.734886`

### Unobstructed `no_qk_norm` Regime (5-Seed Mean Block SQNR dB, Strictly `0` Extra Runtime Ops + Segregated Online Ref)

| Scope | Quantizer | `Id` | `QuaRot_R2_O` | `Diag_only` | `Full_Free_GL` | `dB vs Id / R2 / Diag` | Wins (`Id/R2/Diag`) | Segregated `Online_U64_Ref` |
|---|---|---:|---:|---:|---:|---|---|---:|
| `W4_only` | `NVFP4_g16` | 17.77 | 16.63 | 24.61 | **24.71** | `+6.94 / +8.08 / +0.10` | `5/5, 5/5, 5/5` | 24.70 |
| `W4_only` | `INT4_g64` | 11.71 | 11.82 | 18.57 | **19.27** | `+7.57 / +7.45 / +0.70` | `5/5, 5/5, 5/5` | 20.86 |
| `W4_only` | `BW16_int_g64` | 11.16 | 11.52 | 18.68 | **19.40** | `+8.23 / +7.88 / +0.71` | `5/5, 5/5, 5/5` | 20.93 |
| `W4_KV4` | `NVFP4_g16` | 17.53 | 16.45 | 23.77 | **23.91** | `+6.38 / +7.46 / +0.13` | `5/5, 5/5, 5/5` | 23.90 |
| `W4_KV4` | `INT4_g64` | 10.75 | 10.80 | 18.20 | **18.98** | `+8.23 / +8.18 / +0.78` | `5/5, 5/5, 5/5` | 20.45 |
| `W4_KV4` | `BW16_int_g64` | 10.06 | 10.33 | 18.35 | **19.15** | `+9.09 / +8.82 / +0.80` | `5/5, 5/5, 5/5` | 20.59 |

### QK-Norm Regimes & Residual `SO(2)^{d_h/2}` Logit Advantage (`W4_KV4`, `eps=1e-6`)

| Quantizer | `qk_norm_nonuniform` `Full_Free_GL` Block dB (dB vs Id/R2/Diag) | `qk_norm_pair_uniform` `Full_Free_GL` Block dB | Within-Regime `SO(2)` `pu_Full - pu_Diag` (dB, Wins) | Prereg Direct `pu_Full - nu_Full` (dB, Wins, Status) | Baseline-Adjusted DiD `(pu-Id)-(nu-Id)` (dB, Wins) |
|---|---|---|---|---|---|
| `NVFP4_g16` | 23.00 (`+5.77/+6.89/+0.01`) | 24.82 | `+0.9800 dB` (`5/5`) | `+1.0445 dB` (`5/5`, `PASS`) | `+0.8343 dB` (`5/5`) |
| `INT4_g64` | 15.48 (`+4.73/+4.68/+0.32`) | 18.62 | `+0.7126 dB` (`5/5`) | `+0.0529 dB` (`3/5`, `PARTIAL`) | `+0.6084 dB` (`5/5`) |
| `BW16_int_g64` | 14.90 (`+4.80/+4.49/+0.22`) | 18.75 | `+1.8528 dB` (`5/5`) | `+1.4882 dB` (`5/5`, `PASS`) | `+1.7930 dB` (`5/5`) |

### Honest Sub-Arm & Modeling-Scope Disclosure (`Law 4`)

- Under `qk_norm_nonuniform` (`gamma_{2i} != gamma_{2i+1}`), continuous `Q <-> K` symmetry is strictly obstructed (`qknorm_nonuniform_so2` probe diff = `3.328523`), reducing `W4_KV4` attention-logit SQNR vs `no_qk_norm` (`INT4_g64`: `6.78 dB` vs `16.08 dB`).
- **KG-4b Framing Transparency:** Direct cross-regime `pu_Full - nu_Full` compares two distinct base QK-Norm gain distributions (`[0.7, 1.6]` vs `[0.5, 2.2]` with `1.5x` pair skew), yielding `5/5` (`PASS`) on `NVFP4_g16` and `BW16_int_g64` and `+0.0529 dB` (`3/5`, `PARTIAL`) on `INT4_g64`. Isolating residual `SO(2)^{d_h/2}` cleanly within `qk_norm_pair_uniform` (`pu_Full - pu_Diag`, identical base blocks) achieves `5/5` across all 3 quantizers, matching the baseline-adjusted DiD `5/5` sweep (`KG-4b` gated on within-regime `5/5` + DiD `5/5`, with direct cross-regime status emitted verbatim).
- On `NVFP4_g16` under both QK-Norm regimes, `Full_Free_GL` vs `Diag_only` is near parity (`+0.01..+0.04 dB`, `3/5` seed wins), reflecting small-group E2M1 dynamic-range saturation once `D^*` is applied, whereas `Full_Free_GL` decisively beats `Diag_only` `5/5` on `INT4_g64` and `BW16_int_g64` across every regime and scope, and `5/5` on `NVFP4_g16` in `no_qk_norm`.
- **Formal Scope:** Lean maximality is proved component-wise (no joint cross-layer uniqueness claim); `blockFullForward` abstracts congruent `normFn` / `alpha` (coupled via `full_block_softmax_congruence_corollary`, with `oracle.py` using congruent proxy `v/(1+||v||^2)` and Sylvester `H_16`); `voDistortion` isolates diagonal `D` under orthogonal `U`-neutrality (`n >= 2` forced by `vo_gl_nonprop_implies_dim_ge_two`); full `9/9`-field `BlockEq` group-action laws (`id`, `inv`, `comp`) are machine-checked.
- All empirical numbers are explicitly `synthetic_proxy` CPU measurements; real multi-billion-parameter model validation is deferred to GPU Stage-2.
