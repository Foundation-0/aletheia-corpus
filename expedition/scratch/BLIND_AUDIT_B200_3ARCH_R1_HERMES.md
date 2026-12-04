VERDICT: FAIL
COUNTS: P0=3 | P1=6 | P2=9

Audit scope honored: read-only, single auditor, only `read_file` / `search_files` inside `.`. All six manifest files probed; the 20,943-line raw JSON was read in bounded slices plus targeted key searches. SHA-256 hashes could not be recomputed (no shell/hash tool permitted), so hash verification is limited to string-consistency: `STAGE1_VERDICT.json:712` `raw_data_sha256` matches `SHA256SUMS:3`, and `STAGE1_VERDICT.json:681` `payload_sha256` matches the manifest value. This limitation is noted, not counted as a finding.

────────────────────────────────────────────────────────────
1. ENUMERATED FINDINGS
────────────────────────────────────────────────────────────

[P0-1] The "exact FP64 pre-quant invariance, ≤1e-12, 0 extra ops" claim is established only on a truncated toy, not on the deployed model.
  file:lines  modal_b200_frontier_2026.py:1394-1487 (A0 "on real weights"), :668-739/:741-839/:842-915 (toy `_fwd` reimplementations), :1929-1934 (deployed pre-quant check); verify_b200_frontier_2026.py:245-246, :262; raw_b200_frontier_2026.json:2342-2346, :9160-9164, :16537-16541; STAGE1_VERDICT.json:126, :335, :537.
  mechanism/evidence  A0-on-real-weights uses 10×-truncated tensors and random FP64 inputs: ministral `d_sl=512` vs real 5120, `n_q=8` vs 32, `ff=512` vs 16384 (L1399-1400); gpt_oss `d_sl=256` vs 2880, only 4 of 32 experts (L1417); nemotron `d_sl=256` vs 2688 (L1447). It calls hand-written `_fwd` functions (L686-695, L758-785, L859-890), never `model(...)`. The Mamba-2 SSM is a linear proxy `y_raw + 0.3*roll(...)` (L865). The deployed fold `_fold_and_quantize_all` (L1643-1927) runs in BF16 with `.to(torch.bfloat16)` write-backs. Its own exactness check `prequant_fg_bf16_nll` (L1931-1933) gives ΔNLL = −0.001277 (ministral), +0.000212 (gpt_oss), +0.02823 (nemotron) — up to ~2.8e10× the claimed 1e-12. The verifier reads `delta_nll_vs_bf16` (L246) but applies NO bound and never checks the folded `nll`/`ppl`; G2 `pass: True` is hardcoded (L401-402).
  impact  The headline invariance guarantee does not hold for any of the three real full models. Every A2 ΔNLL is measured against a slightly perturbed BF16 reference, so the "0 extra runtime ops / exact" framing is over-scoped by ~10 orders of magnitude on nemotron.
  minimal fix  Scope the ≤1e-12 claim to the FP64 toy block, or verify A0 against the real HF forward in FP64. Add a verifier gate `abs(fg_bf16.delta_nll_vs_bf16) <= tol` plus PPL/ops checks on `bf16_full_free_gauge_folded`; reconcile the three disclosed ΔNLL values in the report.

[P0-2] All E2E "quantized" arms are fake-quant values stored in BF16 tensors; no low-precision kernel, storage, or throughput was ever measured.
  file:lines  modal_b200_frontier_2026.py:1643-1670 (`_q_lin`, `qname is None` path), :1727-1731, :1752-1755, :1776-1781, :1852-1855, :1915-1918 (`.to(torch.bfloat16)` write-backs), :1927/1992 (`extra_runtime_ops: 0`), :1931, :1936-1968 (A3 NVML), :2130-2131; verify_b200_frontier_2026.py:271.
  mechanism/evidence  `apply_quant_torch` / `apply_sih_col_quant_torch` return float32; every result is immediately cast to BF16 and written into the existing `.weight.data`. There is no 4-bit packed buffer, no INT4/NVFP4 GEMM, no memory saving. `model_avg_bpw` (L1644-1645, L1661-1669) counts only matrices routed through `_q_lin` or 3D-expert quantizers — embeddings, lm_head, all RMSNorm gains, biases, router weights, and attention sinks are excluded — and is therefore ~constant (4.5 / 4.25) by construction (verdict L158, L382, L571). `extra_runtime_ops: 0` is vacuous because no runtime op was added. A3 measures `"full_free_gauge"` with `qname=None` (L1931) versus restored BF16: both are BF16, so `tok_per_s` / `tok_per_j` describe a weight reparameterization, not quantized inference.
  impact  The "0 extra runtime ops", "model_avg_bpw", and "20 Hz NVML tok/J parity" claims imply deployed 4-bit inference that was never run. The A3 energy/throughput numbers cannot support any quantization-deployment conclusion.
  minimal fix  Either implement real 4-bit kernels and re-measure A2/A3, or relabel A2/A3 as "simulated quantization (fake-quant, BF16 storage)", rename `model_avg_bpw` → `quantized_subset_bpw`, and drop deployment/throughput implications.

[P0-3] The verifier cannot detect the two disclosed contradictions and emits a meaningless `overall_pass: true`.
  file:lines  verify_b200_frontier_2026.py:389-424 (G1/G2/G5/G6 `pass: True` hardcoded), :410 (G4 `>=2 of 3`), :429 (`engineering_integrity_passed: True`), :215-216/236 (`r5_shuf_ok` computed, never gated), :253-254 (shuffled E2E read, never gated), :330 (Arm B `by_block_type` passed through); STAGE1_VERDICT.json:23-41, :680.
  mechanism/evidence  G4 passes with `models_fg_improves_nvfp4_nll = 2` (verdict L29) — the disclosed ministral NVFP4 regression (Full FG +0.0320 > Id +0.0214, verdict L364-383) is unflagged. The folded ΔNLL +0.02823 (verdict L537), the shuffled control beating the method on ministral (+0.0071, verdict L392-398), and the 34/35 shuffle-degrade count (verdict L323) are all recorded but none is gated. `overall_pass` is `all(g["pass"])`, and four of six gates are literals `True`.
  impact  `STAGE1_VERDICT.json` is not an integrity certificate: a receipt containing all three contradictions still verifies. The verdict "re-derives" only a subset of metrics while certifying all of them.
  minimal fix  Replace hardcoded `pass` fields with computed predicates; require 3/3 (or explicitly emit a regression flag); add gates for folded ΔNLL, shuffled E2E, A1 shuffle counts, and recompute `by_block_type` from `layers`.

[P1-1] `r5_shuffled_d_star` is a confounded control that beats the proposed method on 1 of 3 models, silently.
  file:lines  modal_b200_frontier_2026.py:1647-1650 (mode flags), :1672-1703 (`_apply_vo_gauge`), :1978; raw_b200_frontier_2026.json:9239; STAGE1_VERDICT.json:323, :392-398; verify_b200_frontier_2026.py:215-216, :253-254.
  mechanism/evidence  `r5_shuffled_d_star` sets `use_fg=True, use_r2=False`; `full_free_gauge` sets `use_fg=True, use_r2=True`. With `use_r2=False`, `_apply_vo_gauge` uses `m_h = diag(1/d_h_vec)`, `m_inv = diag(d_h_vec)` (L1693-1694) — i.e. NO U_64 V→O rotation — while FG uses `u_dh_f32` (L1690-1691). Two variables change at once (shuffled d AND omitted rotation). Result: ministral shuffled ΔNLL = +0.007099 (raw L9239), lower/better than Id +0.021361, R2 +0.011908, FG +0.031961, FG_sih +0.030866. gpt_oss/nemotron shuffled are +0.232116/+0.378236 (degrade), so the control is inconsistent across models. `r5_shuffled_degrade_count = 34/35` for ministral NVFP4 (verdict L323) is stored but never required.
  impact  The control does not isolate "D* alignment"; it mostly removes the BF16-lossy U_64 rotation. On ministral it contradicts the study's thesis, and the verifier accepts it.
  minimal fix  Build the control as `full_free_gauge` with ONLY the d-vectors shuffled (keep `use_r2=True`); add E2E gate `shuffled.nll > fg.nll` and require `r5_shuf_ok == tot`.

[P1-2] A1 and A2 evaluate different operators; the A1 headline gains are never deployed E2E.
  file:lines  modal_b200_frontier_2026.py:970-978 (A1 `_rot_blocks_64`/`_unrot_blocks_64` with `u64_f32`, SIH-Col `u64_f32=u64_f32`), :1658-1670 (A2 `_q_lin` → plain `apply_quant_torch`, SIH-Col `u64_f32=None`), :1690-1700 (A2's only U_64 = exact V→O GL gauge); raw_b200_frontier_2026.json:7621, :15108; STAGE1_VERDICT.json:134-168, :545-578, :364-376.
  mechanism/evidence  A1's `d_star_u64`, `d_star_sih_col_k1/k4` rotate each weight matrix by U_64 along the input dim and rotate the SIH-Col bulk. A2's `full_free_gauge` applies only diagonal D* plus the exact V→O GL gauge — no per-matrix U_64 rotation — and `full_free_gauge_sih_top` calls `apply_sih_col_quant_torch(..., u64_f32=None)` (unrotated bulk). Consequently the +34.62 dB SIH-Col(k=4) spotlight (raw L7621 = 58.9705 net) and the D*+U_64 mean gains describe an operator absent from all E2E arms; `full_free_gauge_sih_top` is in fact slightly WORSE than `full_free_gauge` on 5 of 6 model×format combos.
  impact  A2 improvements cannot be attributed to the A1 findings; the two arms are not the same method.
  minimal fix  Either deploy the A1 U_64-rotated quantizer in A2 and re-measure, or state explicitly that A1 is a standalone operator study not used by A2.

[P1-3] A3 report-vs-receipt mismatches and an undisclosed SwPowerCap throttle confound.
  file:lines  raw_b200_frontier_2026.json:9263-9264, :9271, :9283, :9290, :2446, :2453, :2472, :16641, :16648; modal_b200_frontier_2026.py:627-633 (`telemetry_complete` ignores throttle mask); verify_b200_frontier_2026.py:290-304.
  mechanism/evidence  Report: ministral "(25.98 GiB, 38.1 GiB NVML) ... 738.3 W, 41.0 C". Raw: `max_mem_used_gib = 33.523` (not 38.1), `peak_temp_c = 46.0` baseline / 45.0 folded (not 41.0 — 41.0 is gpt_oss's baseline, raw L2446). Both ministral runs carry `throttle_mask_hex = "0x4"` (SwPowerCap) at L9271/L9290; gpt_oss folded also `0x4` (L2472), yet the report mentions only gpt_oss's. `telemetry_complete` (L627-633) has no throttle-mask term, and the verifier checks only poll counts, `telemetry_complete`, `toks/wall_s`, `toks/energy_j` — never `throttle_mask_hex`, `peak_temp_c`, or `max_mem_used_gib`.
  impact  The tok/J ratios (0.9562× / 0.8803× / 1.0496×) are confounded by software power capping on 2 of 3 models; two ministral telemetry values in the report are wrong.
  minimal fix  Gate `throttle_mask_hex == "0x0"` or stratify/report capped runs; cross-check `peak_temp_c` / `max_mem_used_gib` against the report; correct the two ministral numbers.

[P1-4] Arm B min-PR / max-κ64 block-type misattribution (nemotron L13).
  file:lines  raw_b200_frontier_2026.json:17704, :17719, :17727, :17733, :17736, :20742, :20750, :3132, :3158; STAGE1_VERDICT.json:653-661.
  mechanism/evidence  Report lists under "Full Attn": `PR=13.56 (1.359@L13)`, `k64=390.5 (1,820@L13)`. But `pr_min = 1.359 @ L13` and `kappa_64_max = 1820.32 @ L13` are GLOBAL extrema over all 52 layers (verdict L653-654, L660). Raw L17704 shows layer 13 `block_type: "relu2_moe"`, L17719 circuit `"relu2_shared_up_down"`, L17733 `kappa_64 = 1820.3227`, L17736 `participation_ratio = 1.3588` — a ReLU² MoE layer, not full_attention. (Layer 51 is correctly `relu2_moe` with κσ = 2.248e16 at L20742/L20750 ✓; gpt_oss L6 is correctly `moe_sliding_attention` at L3132 ✓.)
  impact  Two headline parentheticals are attributed to the wrong architecture block; `full_attention`'s κ64 median (390.49) is a different statistic from the global max (1820.32).
  minimal fix  Label these as global extrema and annotate them with the originating layer's `block_type`, or recompute per-block-type extrema in the summary.

[P1-5] `bf16_full_free_gauge_folded` is entirely ungated.
  file:lines  verify_b200_frontier_2026.py:240-246, :260-263; raw_b200_frontier_2026.json:2342-2346, :9160-9164, :16537-16541.
  mechanism/evidence  `bf16_exact` gets a PPL↔exp(NLL) check (L243) and all 10 E2E arms get PPL/dNLL/dPPL/ops checks (L264-282). `bf16_full_free_gauge_folded` gets none of these: only `delta_nll_vs_bf16` is read (L246) and stored (L262). Its `nll`, `ppl`, and any `extra_runtime_ops` are never validated; no bound is applied to the drift (0.000212 / −0.001277 / 0.02823).
  impact  This is exactly the hole through which the P0-1 contradiction (0.02823 vs ≤1e-12) is silently accepted. A receipt could claim an arbitrarily large folded drift or an inconsistent `nll`/`ppl` and still pass.
  minimal fix  Apply the same PPL/dNLL/ops checks to this arm and add `abs(delta_nll_vs_bf16) <= tol` (e.g. 1e-3).

[P1-6] The 11-test suite is 100% synthetic and never exercises the real receipts.
  file:lines  test_b200_frontier_2026.py:22-151 (`_make_one_model`, `_make_synthetic_raw`), :155-252 (all 11 tests); verify_b200_frontier_2026.py:453-457 (`--check`).
  mechanism/evidence  Every test calls `vf.verify_and_derive(_make_synthetic_raw(), "a"*64)`. No test opens `raw_b200_frontier_2026.json` or `STAGE1_VERDICT.json`; none exercises `--check` parity or `payload_sha256`. Untested verifier paths: `RATE_ADJ_MISMATCH`, `E2E_PPL_MISMATCH`, `E2E_DNLL_MISMATCH`, `E2E_DPPL_MISMATCH`, `BF16_PPL_MISMATCH`, `NVML_TOKS_MISMATCH`, `NVML_TOKJ_MISMATCH`, `SPEND_MISMATCH`, `ARM_B_K64_MISMATCH`, `VERDICT_PARITY_FAIL`, plus every field listed in P0-3/P1-5 as ungated.
  impact  The "deterministic unit & tamper-detection suite" is a tautology over fabricated data; it supplies zero evidence about the actual raw/verdict pair.
  minimal fix  Add tests that load the real files, verify `--check` byte parity, and mutate each verifier code path (including the newly added gates).

[P2-1] `model_avg_bpw` is mislabeled and unverified.
  file:lines  modal_b200_frontier_2026.py:1644-1645, :1661-1669, :1802-1804, :1922-1924, :1927; verify_b200_frontier_2026.py:271.
  mechanism/evidence  Only `_q_lin`-routed matrices and 3D-expert tensors enter `tot_w_elems`/`tot_w_bits`. Embeddings, lm_head, RMSNorm gains, biases, `mlp.router.weight`, and attention sinks are never counted, so the value is ~4.5/4.25 by construction (verdict L158, L382, L571) with only a tiny SIH index overhead. The verifier reads `model_avg_bpw` (L271) but neither recomputes nor bounds it.
  impact  "model average bits-per-weight" is not a model-wide average; it is a quantized-subset constant.
  minimal fix  Rename to `quantized_subset_bpw` and, if a true model bpw is claimed, include all parameter tensors and gate it.

[P2-2] Nebius / provider / profile fields are hardcoded, so their "verification" is vacuous.
  file:lines  modal_b200_frontier_2026.py:2139-2142; verify_b200_frontier_2026.py:348-355.
  mechanism/evidence  `nebius_spent_usd: 0.0`, `nebius_instances: 0`, `provider: "modal"`, `profile: "ahraz-arifuddin"` are literals written into the receipt. `require_ok(neb_spend == 0.0 and neb_inst == 0, "NEBIUS_NONZERO")` (L355) can only ever pass.
  impact  The claim "nebius_spent_usd = 0.0, nebius_instances = 0" is true by construction, not by measurement.
  minimal fix  Source these from actual billing/instance APIs, or mark them as declared-constants in the schema.

[P2-3] `peak_vram_gib = 74.683` understates actual GPU memory.
  file:lines  modal_b200_frontier_2026.py:2104, :2130; raw_b200_frontier_2026.json:8, :16640, :20900; STAGE1_VERDICT.json:12.
  mechanism/evidence  Top-level `peak_vram_gib` = `torch.cuda.max_memory_allocated` (allocated tensors only). NVML `max_mem_used_gib` for nemotron = 104.471 GiB (raw L16640) — a ~30 GiB gap. Both numbers appear in the report, but the "Compute & Spend" bullet presents 74.683 as THE peak VRAM.
  impact  Headline peak VRAM is an allocator figure, not GPU occupancy; it understates by ~30 GiB.
  minimal fix  Report both explicitly (`allocated_peak_gib` and `nvml_used_gib`) and use the NVML figure for capacity claims.

[P2-4] Teardown VRAM residuals grow across models and are explicitly tolerated by the verifier.
  file:lines  modal_b200_frontier_2026.py:2029-2035, :2127-2131, :2148; raw_b200_frontier_2026.json:11, :5131, :13868, :20901; verify_b200_frontier_2026.py:157-161, :357.
  mechanism/evidence  Per-model in-frame residuals 1497.853 / 3412.808 / 5367.186 MiB (raw L13868/L5131/L20901, in execution order ministral→gpt_oss→nemotron) increase monotonically, indicating accumulating GPU state. The verifier permits up to `max(128.0, loaded_gib*1024*0.15)` ≈ 4–9 GiB (L158-160). Top-level `teardown_vram_mib = 0.0` (raw L11) is only reached after `del u64_f32, u128_f32; gc.collect(); empty_cache()` at the very end of `_run_remote_all3_b200_impl` (L2127-2131).
  impact  "final teardown = 0.0 MiB" is an end-of-process artifact, not per-model cleanup; the verifier's tolerance makes the clean-teardown claim weakly enforced. The report does disclose the three residuals, which is honest, but the headline is easy to misread.
  minimal fix  Tighten the in-frame bound (e.g. ≤ 256 MiB) and label the top-level value as `post_process_teardown_mib`.

[P2-5] Minor report-vs-raw transcription mismatches in the A1 spotlights.
  file:lines  raw_b200_frontier_2026.json:5264, :7615-7616, :15151; STAGE1_VERDICT.json (A1 section).
  mechanism/evidence  Report: ministral L2 down_proj `top1_sigma_share = 0.671`; raw L5264 = 0.66661 (also `top1_energy_share` 0.66661 at L9312). Report "k=1 = 41.38 net"; raw net = 41.3791, `raw_sqnr_db` = 41.385 (L7615-7616) — the report appears to quote the raw value under a "net" label. Nemotron `top1 = 0.697` correctly matches 0.697223 (L15151) ✓; `k=4 = 35.25 net` matches 35.2471 (L15108) ✓; `D*+U_64 = 32.26` matches 32.2635 ✓; `Id = 25.44` matches 25.4434 ✓; `+2.98 dB` = 35.2471−32.2635 ✓.
  impact  Two small inaccurate figures in the report; the surrounding spotlight math is otherwise correct.
  minimal fix  Correct 0.671 → 0.66661 and label 41.385 as raw (or 41.3791 as net).

[P2-6] A0 toy truncation / Mamba-2 "conv1d/SSM obstruction" overclaim.
  file:lines  modal_b200_frontier_2026.py:865-871, :1417, :1477, :1482; report Arm A0 bullet.
  mechanism/evidence  `_mamba_fwd` uses `y_ssm = y_raw + 0.3*torch.roll(y_raw, 1, dims=1)` — a LINEAR time-shift that commutes with a block-diagonal feature rotation. The obstruction actually arises from the un-rotated `F.silu(z_gate)` elementwise gate and the RMSNormGated normalization (L870-871), not from conv1d/SSM. gpt_oss toy uses `e_sl = 4` of 32 experts (L1417). So the report's "conv1d/SSM/SiLU/RMSNormGated obstruction" overstates which components were modeled.
  impact  The obstruction is real but its stated architectural cause is not what the code tests.
  minimal fix  Model the real conv1d + SSM recurrence, or rename the obstruction to "SiLU(z)-gate + RMSNormGated".

[P2-7] Nemotron A0 attention check is a mismatched toy construction.
  file:lines  modal_b200_frontier_2026.py:1462-1483.
  mechanism/evidence  `fp64_attn = verify_fp64_dense_block(...)` is fed `w_gate` AND `w_up` as the SAME tensor `ly_e.mixer.shared_experts.up_proj.weight` (L1471-1472), and `ly_e.norm.weight` (a MoE layer's norm) as `w_post_ln` (L1470). Only `full_free_gauge_max_abs_diff` is retained (L1480); `fp64_attn`'s obstruction keys are discarded (L1478-1483). The "Attn GL(128) on real Attention layer weights" therefore verifies a dense-transformer toy whose MLP is a MoE shared expert.
  impact  The claim is not a verification of the real attention layer's forward; no mathematical harm (any weights satisfy the algebra), but the labeling is inaccurate.
  minimal fix  Use the attention layer's own MLP/norm tensors and retain the obstruction keys.

[P2-8] Weak "R5 collapse" definition and weak R5 control on nemotron.
  file:lines  verify_b200_frontier_2026.py:213-214, :218; raw_b200_frontier_2026.json:7643-7647; STAGE1_VERDICT.json:601-606.
  mechanism/evidence  "Collapse" is `r5_wrong_inv.raw < d_star_u64.raw − 8.0` (relative 8 dB), not an absolute SQNR floor. Ministral L2 down_proj has `r5_wrong_inv = 15.1174 dB` (raw L7645) yet counts as one of the "35/35 collapse". `r5_wrong_inv_vo` E2E for nemotron = +0.2714 (verdict L601-606), barely above Id +0.2520, because `use_fg=False` (L1648) restricts the wrong inverse to the 6 full-attention V→O gauges only.
  impact  "35/35 / 20/20 / 23/23 collapse" overstates the strength of the control; the E2E nemotron control is nearly a null result.
  minimal fix  Use an absolute SQNR floor (e.g. < 10 dB) and report per-model E2E degradation magnitudes rather than a binary "collapsed_all3".

[P2-9] Remaining unverified receipt fields and weak thresholds.
  file:lines  verify_b200_frontier_2026.py:24, :201-202, :217, :327-328, :335-366, :312-313; raw_b200_frontier_2026.json:20906-20910.
  mechanism/evidence  (a) `require_ok(tot >= 10)` (L217) — the "78 projections = 35+20+23" claim is unverified; a 30-projection receipt passes. (b) `rate_adjusted_sqnr_db` uses hardcoded `RATE_SLOPE_DB_PER_BIT = 6.0206` (L24) as a linear 6.02 dB/bit extrapolation; the verifier recomputes `net = raw − slope*(bpw − ref)` (L201-202) but trusts `bpw`, never recomputing `compute_sih_col_bpw`, and no equivalent-rate quantizer is measured. Internal consistency DOES hold (checked: raw L7622 58.994 − 6.0206×0.003907 = 58.9705 = net L7621; raw L15109 35.3909 − 6.0206×0.023879 = 35.2471 = net L15108). (c) `prefill_tok_s_ratio_fg_over_base` / `prefill_tok_j_ratio_fg_over_base` are copied (L327-328), never recomputed. (d) `prompts` (16/8 + hashes, raw L20906-20910) are never read by `verify_and_derive`; the 16/8 topic disjointness is true by inspection of L123-295 but no runtime or verifier assertion enforces it. (e) `d_star_u64_beats_id` / `sih4_net_beats_*` counts are stored (L231-234) but only G3's mean `delta_d_star_u64_vs_id_db > 0` (L369-373) is gated — gpt_oss NVFP4 is 16/20 and SIH-k4 beats D*+U_64 in only 11/20 (verdict L88-117).
  impact  Several headline counts/claims rest on unverified fields or loose thresholds; per-projection wins are not required.
  minimal fix  Gate `tot == expected per model`, recompute `bpw` from shapes/k, recompute the two A3 ratios, assert `prompts.cal_count/eval_count` and hash inequality, and add per-projection win gates.

────────────────────────────────────────────────────────────
2. VERIFICATION MATRIX
────────────────────────────────────────────────────────────

Area                              | Result | Basis
A0 math / code                    | ALGEBRA SOUND, SCOPE INVALID | I re-derived every fold: Pre-LN D* (`w_in_ln/d`, `W_q,W_k,W_v*d`), GQA V→O GL(`m_inv@m_h = diag(d)Uᵀ·U diag(1/d) = I`), SwiGLU up→down bilinear (`w_up/d_u`, `w_down*d_u`), gpt_oss live sinks (common-softmax scalar does not break bilinearity), router-aware D*, clamped `+1` SwiGLU obstruction, Mamba-2 Pre/Post-Norm D*, degree-2 ReLU² gauge (`W_up/d`, `W_down*d²` = `W_down*s_star`). All are exact for any positive d in FP64. Report A0 values match verdict/raw exactly (4.44e-16/1.89e-2/2.55e-4; 1.51e-14/1.050/5.670; 4.44e-16/5.55e-16/2.22e-16/0.876/9.57e-3). BUT verification is on a truncated toy with a linear SSM proxy, and the deployed BF16 fold drifts by up to +0.02823 — see P0-1, P2-6, P2-7.
A1 implementation & R5 fairness    | NUMBERS CONSISTENT, OPERATOR MISMATCH | All 12 mean-SQNR report figures (25.09/23.45 … 1.58/1.58) match verdict `mean_net_sqnr_db`; collapse counts 35/20/23 match. `rate_adjusted_sqnr_db` internal arithmetic verified on two spotlights. Spotlights confirmed in raw (L7606-7648, L15100-15153) with 0.66661/0.697223/58.9705/35.2471. Cal(16)/eval(8) genuinely disjoint (L123-295; prompts L20906-20910). BUT A1↔A2 operator mismatch (P1-2), confounded shuffled control (P1-1), weak collapse threshold (P2-8), unverified projection count (P2-9).
A3 NVML / spend parity            | SPEND OK, TELEMETRY PARTLY VERIFIED, REPORT ERRORS | 536.45/3600×6.25 = 0.9313 ✓; cap 10.0 ✓; 178.36 GiB / sm_100 / 148 SMs ✓; teardown 0.0 ✓; nebius 0/0 ✓ (hardcoded). Verifier DOES recompute `toks/wall_s` and `toks/energy_j` (L303-304) with 1% tolerance — all six telemetry dicts pass. Ratios are copied, not recomputed (P2-9). Report has two wrong ministral values (38.1 vs 33.523 GiB; 41.0 vs 46.0/45.0 C) and omits ministral `0x4` SwPwrCap; throttle masks are never gated (P1-3, P2-3).
Arm B spectral / BBP / Krein      | MATH SOUND, SUMMARY MOSTLY UNVERIFIED | `mp_median_exact`, `bbp_edge_ratio` (median-normalized σ², γ = min/max ≤ 1, squared singular values `s²/n`), `participation_ratio`, `stable_rank`, `kappa_64`, `weight_kurtosis_excess`, `krein_signature_asym`, `commutator_non_normality` (L995-1151) are correctly implemented; `mp_median_check(1.0) = 0.652776` matches the analytic MP(1) median ≈0.6528. 116 = 40+24+52 ✓; block counts 40 / 12+12 / 6+23+23 ✓; gpt_oss L6 sliding ✓, nemotron L51 relu2_moe ✓. Verdict `by_block_type` figures match the report exactly. BUT verifier recomputes only global `pr_mean` and `kappa_64_median` from `layers` (L310-313) — all BBP/kurtosis/Krein/κσ/block-type summaries are passed through unverified (P0-3); nemotron L13 extrema are misattributed to Full Attn when the layer is `relu2_moe` (P1-4).
Report ↔ Raw-JSON parity         | MOSTLY PASS, 4 DEFECTS | A0/A1/A2/A3 numbers and all percentages recomputed and matched (e.g. −54.9%/−63.8%/−71.2%/−48.9%; −50.4%/−55.6%; −13.5%; +2.98 dB; +34.62 dB). Failures: ministral NVML memory 38.1 vs 33.523, ministral temp 41.0 vs 46.0/45.0 (P1-3), `top1_sigma_share` 0.671 vs 0.66661 and 41.38-net vs 41.3791-net/41.385-raw (P2-5), L13 block-type attribution (P1-4), peak_vram 74.683 vs NVML 104.471 (P2-3).
Verifier / test guard coverage    | FAIL-OPEN IN CRITICAL PLACES | Genuinely fail-closed: strict JSON loader (dup keys/NaN/Inf/CRLF/underflow, L63-92), A0 inequalities, A1 rate-adjustment (`RATE_ADJ_MISMATCH`), E2E PPL/dNLL/dPPL/ops, `r5_wrong_inv` A1+E2E, NVML poll counts + tok/s + tok/J, Arm B `pr_mean`/`kappa_64_median`, spend/cap arithmetic, `--check` byte parity. Fail-open: hardcoded G1/G2/G5/G6 + `engineering_integrity_passed`, G4 `>=2 of 3`, folded ΔNLL unbounded, shuffled E2E ungated, Arm B block-type summaries passthrough, throttle/temp/memory/ratios/prompts/`model_avg_bpw` unchecked (P0-3, P1-5, P1-6, P2-9). All 11 tests run on `_make_synthetic_raw()` and never touch the real receipts.

────────────────────────────────────────────────────────────
Bottom line: the algebra and the internal numeric receipts are largely correct and reproducible, and the strict JSON loader is genuinely fail-closed. But the study's three central claims — exact invariance of the deployed fold, deployed 4-bit inference with `0 extra runtime ops`/`model_avg_bpw`/tok-per-J parity, and a trustworthy canonical verdict — are not supported by the receipts: the fold drifts by up to +0.02823 in BF16, the E2E arms are fake-quant stored in BF16, and the verifier passes all three contradictions with hardcoded `True` gates. Combined with a confounded R5 control that beats the method on ministral, two wrong A3 telemetry values, an undisclosed SwPowerCap confound, and a wrong Arm B block-type attribution, `overall_pass: true` cannot stand. Hence FAIL.

session_id: local-07a137b72e6b582ae59401f64f9c39cd875eedc578d52affa4a662909b7999fd
