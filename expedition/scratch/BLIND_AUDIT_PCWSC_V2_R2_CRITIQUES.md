# Blinded 2-Arch H4 Pre-Spend Audit Critiques (R2) — `EXP-PC-WSC-V2.1-CLOUD` (`studies/pc-wsc-v2-cloud/`)

- **Audit ID:** `AUDIT-PCWSC-V2-CLOUD-R2-DEC06`
- **Date (UTC):** `2026-12-06T13:33Z`
- **Target:** `$HOME/Projects/expedition/studies/pc-wsc-v2-cloud/` (`47` tracked files, `SHA256SUMS` `47/47 OK` `sha256:d6f4b86455168b094622cb27daf5c5b4f959ee4d7bb98a9992415650ee9ec21b`, `diff -rq` vs snapshot = `0`)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/pcwsc_v2_r2_audit/r2/study/` (`chmod -R a-w`, deleted + `rmdir` post-verdict: `SNAP_GONE=1`)
- **Clean-Prompt Discipline:** Zero model, vendor, reviewer-tier, CLI harness, or user home-path tokens in external prompt (`PROMPT.md`: `6,918 B`, `59 L`, `sha256:dedda1f510a27a9ed0a87590c63466ffa84384ffb2041c171a8704fb21cf475f`, `rg -in` banned hits = `0`).

---

## Panel A — `vibe` (`mistral-large-4-0`, RO `--read-only --thinking low --enabled-tools read_file --timeout 360`)

- **Telemetry:** `rc=0`, `149.4s`, `30` `file_system.read_file` tool calls (`1` denied `file_system.bash`), raw log `608,531 B` (`sha256:4bb1bb3ff8e3cd1e63fe179c5098bd793b610f55028819c2475a8c33626e6d03`), extracted markdown `7,469 B` (`43 L`, `sha256:562047a4f18737992ce3f36f341fbd370ce6548336859ff7460fe1e6df39fd05`), `homing=CONVERGING p_fail=0.13 score=+0.75 (0.3ms)`.
- **Raw Verdict:** **`HOLD (P0: 0 | P1: 0 | P2: 0 | P3: 1)`** — *(Host Council upgrades Panel A's `P3-1` together with Panel B's `P1-5` to `P1-3` upon `/tmp` gate-bypass reproduction.)*

````markdown
All required reading is complete. Here is the audit report.

## 1. Verdict

`HOLD (P0: 0 | P1: 0 | P2: 0 | P3: 1)`

All 12 prior blockers are cleanly closed with fail-closed, prereg-bound evidence. One P3 preregistration mismatch remains in the live KG-CLOUD-4 evaluator (cone-dominance check omits `C2`), which must be fixed before clearance since it weakens a live kill gate relative to the preregistered text.

## 2. R1 Closure Verification Table

| Finding | Status | Evidence |
|---|---|---|
| `P0-1` Runtime feasibility / zero silent truncation | CLOSED | GPU-batched capture `batch_size=16, seq_len=256` in `_make_token_batches` + `_capture_span_batches` (`study/modal_pcwsc_v2_cloud.py:1560-1650, 1865-1930`); C0 captures + `hoisted_grams` hoisted per `n_cal` (`modal:1975-1995`); blocked Schur ActGram-EF `block_size=128` on GPU (`modal:2040,2090`; `study/pcwsc/compiler.py:394-509`); wall budget 555.5s = 0.3086 ≤ 0.5×1800s, $0.77 ≤ $12 (`modal:350-423`, matches `STAGE1_VERDICT.json`); `expected_cells`/`completed_cells`/`sweep_truncated`/`missing_cells` fail-closed (`modal:2300-2320, 2355-2365`) |
| `P0-2` No hardcoded/tautological bounds | CLOSED | All metrics measured from post-compilation cal activations (`modal:2115-2160`; `compiler.py:1080-1150`); `apriori_budget = 0.5 * base_cal_final_rms`, `cone_budget = ceil(0.45*SCALE)=4500`, `expected_bit_budget = exact_target_bit_budget(shapes,...)` independent of `total_compiled_bits` (`compiler.py:236-257, 1110-1115`; `oracle.py:217-257`); no `min(2500,...)`/`5000`/`10000` cone constants anywhere in compiler/modal; non-tautological refutation theorems emitted (`cert_bits_exceed_budget`, `cert_cal_breaks_telescopic`, `cert_safety_cone_exceeded`, `cert_overfit_obstruction_rejected`, `cert_bundle_apriori_rejected` in `cert_emitter.py:160-260`), confirmed present in staged overfit artifact (`study/artifacts/staged_cpu_bundle_overfit/certificate.json` `lean_theorem_names`) and exercised by `test_08` (`study/test_pcwsc_v2_cloud.py:446-510`) |
| `P0-3` Real NVML prefill+decode | CLOSED | cuBLAS 2048² warmup + model forward before C0 (`modal:1395, 1815-1822`); `reset_peak_memory_stats` at every arm eval (`modal:1640`); chunked CE `chunk_toks=128` (`modal:1600-1612`); decode loop `min_new_tokens=64, max_new_tokens=64` (no premature EOS), `while` until window ≥ 5.0s primary / 2.1s other (`modal:1700-1735, 1966`); 50ms NVML poll, ≥30 samples, physical bounds, `thr_fail==0`, disclaimer verbatim (`modal:425-598`); `memory_allocated(0)==0` teardown enforced (`modal:2325-2330, 2360-2365`) |
| `P1-1` Fail-closed app/container list, profile pin, budget | CLOSED | `parse_modal_app_list_json`/`parse_modal_container_list_json` reject empty/parse/non-list/non-dict (`modal:192-216`); profile RC=2 on mlabs/empty/other (`modal:116-169`); budget `≤ $12.00`, worst-case $2.50 (`modal:171-190`) |
| `P1-2` Model allowlist + H4 receipt binding | CLOSED | `enforce_frontier_model_policy` allowlist/blocklist (`modal:260-276`); `verify_h4_clearance_receipt` hex64 + SHA-256 match + prereg/plan binding + p0/p1==0 + ≥2 distinct non-Claude reviewers (`modal:278-348`) |
| `P1-3` Layer discovery + crash-proof receipt | CLOSED | `discover_transformer_layers_and_projections` covers `model.layers`, `model.language_model.layers`, hybrid `linear_attn.out_proj`/`self_attn.o_proj`, `mlp.down_proj`, mid hooks (`compiler.py:511-635`); `try/finally` receipt flush on crash (`modal:2370-2420`, tested `test_05`) |
| `P1-4` `evaluate_kg_cloud_4`/`_5` threshold-bound | CLOSED (one P3, see §3) | Both evaluators read `prereg["thresholds"]` dynamically (`modal:600-741, 743-860`); positive/negative controls in `test_15` (`test_pcwsc_v2_cloud.py:740-775`) |
| `P1-5` Turnkey CLI, default `--live-lean` | CLOSED | `pcwsc/cli.py:40-137`: compile (synthetic/torch-mock/HF checkpoints), verify defaults `live_lean=True`, `--static-lean` exits RC=1 (`cli.py:113-136`); `test_17` |
| `P1-6` Bundle anchoring, zero eval peeking | CLOSED | `weights_sha256`/`payload_sha256`/`cert_core_sha256`/`all_tensors_sha256` cross-checks (`verifier.py:909-1030`); `_scan_no_eval_peeking` (`verifier.py:892-907`); `test_09` |
| `P1-7` Rank-8 cone | CLOSED | `build_full_rank_safe_cone_basis` SVD+QR with `rank == cone_dirs` fail-closed (`compiler.py:634-680`); `test_14` |
| `P1-8` Dynamic residual absorption both projections | CLOSED | `res_err_*` from `block_in` (attn) and `block_mid` (`mlp.down_proj`) in both live runner (`modal:2050-2110`) and HF compiler path (`compiler.py:1690-1730`); Gemma-4 post-norm handling (`compiler.py:601-616, 1745-1760`) |
| `P1-9` AST / symlink / Lean static hygiene | CLOSED | `audit_pure_q_ast` bans aliases, `json.loads/dumps` without hooks, `Path.read_text/write_text`, `ast.Mod`, f-string `format_spec`, nested-block dup defs (`verifier.py:427-585`); `O_DIRECTORY|O_NOFOLLOW` ancestor walk + `fstat S_ISREG` (`verifier.py:289-342`); Lean lexer with `interp_stack`, banned tokens, indented-theorem rejection (`verifier.py:587-821`); `_quantize_matrix_rtn` mid-riser with zero-row `scale=0.0` (`compiler.py:106-129`); all covered by `test_11/12/13/08` |

## 3. New or Remaining Findings

- **P3-1 — KG-CLOUD-4 cone-dominance omits `C2`.** `study/modal_pcwsc_v2_cloud.py:700`: `beats_cone = (c3_cd < c1_cd) and (c3_cd < c4_cd) and (c3_cd <= min(cone_bound_rel, cone_budget_rel))`. Prereg (`PREREG_AMENDMENT_V2_1.md` §4, `prereg_pcwsc_v2_1_cloud.json` KG-CLOUD-4) requires C3 to beat **C2, C1, and C4_null** on 8-dir cone drift; PPL and target-retention do compare against C2 (`modal:693-698`) but cone does not. Impact: live gate is weaker than preregistered on one comparison; no spend-safety hole (gate still fails closed on all other criteria). Minimal fix: add `and (c3_cd < float(c2["eval"]["worst_8dir_cone_drift"]))` to `beats_cone` and extend `test_15` with a C2-cone-dominance negative case.

No P0/P1/P2 defects found. Verified-clean spot checks: Wishart condition `N_cal*S ≥ (S−α_S)*K_max` exact in `oracle.py:395-405` (N_cal=16384 passes for both K=12288 and K=10240 at α=0.15; 512/2048/8192 correctly obstructed); 20/20 `required_r5_controls` mapped to `test_02..test_16`; STAGE1_VERDICT/REPORT internally consistent with prereg thresholds (30 samples, 5.0s window, 0.85/3.0 coverage/slack).

## 4. Axis-by-Axis Evidence Matrix

| Axis | Result | Key evidence |
|---|---|---|
| Runtime feasibility & truncation (P0-1) | PASS | `modal:350-423, 1865-1995, 2300-2365`; `compiler.py:394-509` |
| Cert non-tautology & Lean refutation (P0-2) | PASS | `compiler.py:967-1150, 1760-1860`; `oracle.py:326-420`; `cert_emitter.py:160-260`; overfit artifact `certificate.json` |
| NVML prefill/decode (P0-3) | PASS | `modal:425-598, 1395, 1600-1735, 1966, 2325-2365` |
| Cloud guards & H4 (P1-1..P1-3) | PASS | `modal:116-348, 1245-1281, 2370-2420`; `compiler.py:511-635` |
| Evaluators (P1-4) | PASS w/ P3-1 | `modal:600-860`; defect at `modal:700` |
| CLI/bundles/cone/down_proj (P1-5..P1-8) | PASS | `cli.py:40-137`; `verifier.py:909-1030`; `compiler.py:634-680, 1690-1760`; `modal:2050-2110` |
| AST/symlink/Lean/quant hygiene (P1-9, P2) | PASS | `verifier.py:289-342, 427-821`; `compiler.py:106-129`; `test_08/11/12/13` |
| Prereg & test parity | PASS | `PREREG_AMENDMENT_V2_1.md` ↔ `prereg_pcwsc_v2_1_cloud.json` ↔ `STAGE1_VERDICT.json` ↔ `STAGE1_REPORT.md` ↔ `test_pcwsc_v2_cloud.py`; `SHA256SUMS` anchors match (V2 hashes `c0624c…`/`067cb7…` untouched) |
````

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO `--read-only --timeout 600`)

- **Telemetry:** `rc=1` (non-zero CLI exit after emitting complete 107-line markdown audit report), `444.8s`, raw log `17,307 B` (`107 L`, `sha256:2e58e7fd67deab1ccf54edcfbf89270e27d1656111f2369ef29fc5d28c79d7d4`), `homing=ORBITING p_fail=0.26 score=+0.49 (0.3ms)`.
- **Raw Verdict:** **`HOLD (P0: 2 | P1: 6 | P2: 5 | P3: 4)`** — *(Host Council confirms Panel B's `P0-2` runtime feasibility bottleneck, `P1-1` left-pad RMS contamination, `P1-2` cone space mismatch, `P1-5` KG-5 secondary window gap, and `P1-6` / `P2-1` / `P2-3` / `P2-5` / `P3-1..4`; downgrades `P0-1` + `P1-4` to `P2-1` and `P1-3` after `/tmp` testing; notes `P2-4` rotated-space `codes`/`scales` context.)*

````markdown
## 1. Verdict

`HOLD (P0: 2 | P1: 6 | P2: 5 | P3: 4)`

Staging artifacts are cryptographically self-consistent (`sha256sum -c SHA256SUMS` OK; V2.1 JSON/MD hashes `9384a5…`/`dbebc9…` and locked V2 hashes `c0624c…`/`067cb7…` all match). Live spend remains blocked because one prior P0 is demonstrably not closed (bit-budget tautology) and the analytical wall-clock model that authorizes the H200 run is not defensible.

## 2. R1 Closure Verification Table

| R1 ID | Status | Evidence |
|---|---|---|
| `P0-1` runtime feasibility / zero silent truncation | `PARTIAL` | Truncation logic is real: `modal_pcwsc_v2_cloud.py:2294-2320` builds `scheduled_keys`/`observed_keys`, sets `sweep_truncated`, and `:2348-2350` fails closed. Feasibility is not: `:374-384` charges `3.1s` per 8-layer EF arm and `:382-384` derives `gpu_ef_s=105.4s`/model, while `pcwsc/compiler.py:463-485` executes a Python loop of `k/block × block` columns × 3 scale candidates × 2 projections × 8 layers. See P0-2 below. |
| `P0-2` zero hardcoded / tautological bounds | `OPEN` | `pcwsc/compiler.py:1313-1314` sets `stored_bits = exact_layer_bits(...)`; `:2006` sets `expected_bit_budget = exact_target_bit_budget(layer_shapes, target_bits=bits, max_scale_bits=16)` — the same formula over the same shapes. `pcwsc/oracle.py:390` then evaluates `bits_ok = tbits <= ebud`, i.e. `X <= X`. Every staged certificate confirms `total_compiled_bits == expected_bit_budget` (e.g. `artifacts/staged_cpu_bundle_safe/certificate.json`: `155648 == 155648`). |
| `P0-3` multi-second NVML decode / prefill | `CLOSED` | Warm-up `:1406-1412`; `reset_peak_memory_stats` `:1612`; chunked CE `:1587-1599`; prefill/decode split `:1629-1716`; `min_new_tokens=64` `:1704-1708`; 50 ms monitor `:1686-1695`; teardown `:2290-2292`. Caveats in P1-5/P2-4. |
| `P1-1` fail-closed app/container list | `CLOSED` | `:192-215` strict JSON list-of-dict parsing; `:228-236` non-zero/non-empty rejection; `:245-257` container list. Missing `State` is treated as active (`:230`). |
| `P1-2` profile pin / budget / model policy / H4 receipt | `CLOSED` | Profile `:116-168`; budget `:171-189`; model policy `:260-275`; H4 `:278-343` (64-hex, on-disk SHA, `p0/p1==0`, prereg+plan binding, ≥2 distinct non-Claude reviewers). |
| `P1-3` layer discovery / crash-safe receipt | `CLOSED` | `compiler.py:511-631` covers `model.language_model.layers`, `linear_attn.out_proj` and `self_attn.o_proj`, `mlp.down_proj`, `pre_feedforward_layernorm`/`post_attention_layernorm`; `modal…:2358-2383` `try/finally` receipt. Residual risk: live load uses `AutoModelForCausalLM` for `Gemma4ForConditionalGeneration` (`:1772-1777`). |
| `P1-4` explicit threshold-bound KG4/KG5 | `PARTIAL` | `evaluate_kg_cloud_4` `:600-740` and `evaluate_kg_cloud_5` `:743-855` are bound to `prereg["thresholds"]`; but coverage input is contaminated (P1-1) and KG5 omits the 2.0 s secondary window (P1-5). |
| `P1-5` turnkey CLI + default `--live-lean` | `CLOSED` | `pcwsc/cli.py:71-84` (`--live-lean` default `True`, `--static-lean` returns RC=1 at `:131`); `:95-131` compile/verify dispatch. |
| `P1-6` tensor/calibration digests, no `X_eval` peek | `PARTIAL` | Cross-check `verifier.py:909-1030`; cal digest `:934-939`; eval-key scan `:892-906`. But `dequant_f16_sha256` is only format-checked (`:986-992`, `:1010`), never recomputed from codes+scales; live packs carry no payloads (`compiler.py:2071` `embed_payloads=False`). |
| `P1-7` full-rank 8-dir cone | `CLOSED` | `compiler.py:634-679`: SVD effective-rank check, QR re-orthonormalization, per-direction energy floor; `test_pcwsc_v2_cloud.py:715-729` rejects rank≤4. |
| `P1-8` dynamic residual on both projections, hybrid | `CLOSED` | `modal…:2001-2031` (attn then mlp, `res_err` from `block_in`/`block_mid`) and `compiler.py:1674-1721`; hybrid `out_proj` selected at `:546-563`. |
| `P1-9` AST / ancestor symlink / Lean static | `CLOSED` | AST `verifier.py:427-584` (aliases, `ast.Mod`, `JoinedStr.format_spec`, `json.loads` hooks, module rebinding); ancestor walk `:289-341`; Lean lexer/static `:609-820`. |

## 3. New or Remaining Findings

### P0

**P0-1 — Bit-budget check is structurally tautological (`P0-2` re-open).**
`compiler.py:1313-1314` computes `stored_bits` per projection via `exact_layer_bits(m,k,bits,16,0)`; `:1355` sums those into `total_compiled_bits`; `:2006`/`:1816` compute `expected_bit_budget` via `exact_target_bit_budget(layer_shapes, target_bits=bits, max_scale_bits=16)`, which `oracle.py:251-255` implements as the same per-shape `exact_layer_bits` sum. Therefore `bits_ok = tbits <= ebud` (`oracle.py:390`) is `X <= X` for every honestly emitted bundle. The Lean file inherits it: `cert_emitter.py:183-188` selects `cert_bits_within_budget : totalCompiledBits ≤ expectedBitBudget`, proved by `rfl` at `:455-456`; `artifacts/staged_cpu_bundle_safe/CompiledModelCert.lean` contains `theorem cert_bits_within_budget : totalCompiledBits ≤ expectedBitBudget`. The `test_08` “non-tautological” case only injects a hand-edited `total_compiled_bits=120000`, so it never exercises the generator.
Impact: the prereg-covered “independent bit budget / zero `X<=X`” claim is false; a bundle cannot fail this check.
Fix: derive the cap from the preregistered architecture (`d_model`, `k_mlp`, `num_layers`, per-model) and add a separate serialization-width term; make `expected_bit_budget` strictly greater than the honest emitted total by construction (or assert `total < expected`).

**P0-2 — Wall-clock model undercounts the dominant GPU-EF work by ≥2× and is not a bound.**
`modal…:382-384` charges `arm_ef_s = 3.1 * ((k/12288)**2.2) * (d/4096)` and `gpu_ef_s = 34 * 3.1 = 105.4s` per model. The executed kernel (`compiler.py:449-485`) runs, per projection, `3` scale candidates × `k/128` blocks × `128` columns of ~14 PyTorch ops, plus 3 `K×K` factorizations; per arm that is 8 attn + 8 down projections. Arithmetic: 5,505,024 dispatches/arm; at an optimistic 2 µs/launch that is 374 s/model (749 s for both models) before solves, captures, NVML, and Lean — versus the 105.4 s/model and 555.5 s total asserted at `STAGE1_REPORT.md:38`. At 3 µs/launch it is 562 s/model and >1,800 s total. The `555.5s / 0.3086` values are therefore a peak-throughput lower bound, not a budget. Additionally the same path retains `base_b/base_t/base_s` plus 48 fp64 `K×K` Grams (`:1923-1935`, `:1952`); at `N_cal=16384`, `K=12288`, 8 layers, that is ≈92.5 GiB host RAM before PyTorch overhead.
Impact: likely breach of the self-imposed `≤900s` cap, plausible `1800s` container kill or host OOM — spend incurred with zero usable cells.
Fix: measure `quantize_matrix_actgram_ef_torch` on a 1-layer 12288-dim slice on the H200 and fit the constant; count actual dispatches; add host-RAM accounting and a hard pre-flight `estimated_total_s <= 900` check based on measurements, not `0.05s/4096 tok` at 989 TFLOPS (`:375-377`).

### P1

**P1-1 — `eval_per_layer_rms` is computed over padded positions.**
`modal…:1624` appends `y.detach().reshape(-1, d)` for every position, with no `attention_mask` filter, whereas the calibration capture explicitly masks (`:1832-1837`). `evaluate_kg_cloud_4` uses this vector for `coverage` and `median_slack` (`:658-670`). Left-padded batches (`:1642-1643`) therefore dilute the denominator: drift at pad positions is small, so coverage is biased upward. Fix: apply `attn_m[:, 1:].reshape(-1).bool()` before the per-layer RMS, matching calibration.

**P1-2 — Certified cone bound and evaluated cone drift live in different representation spaces.**
The basis is built from post-final-norm states: `out_sc.hidden_states[-1]` at `:1806-1810`. The certificate projects `base_s["block_out"][last_li]` (pre-final-norm) at `:1952` and `:2102-2113`. The evaluator projects `out_s.hidden_states[-1]` at `:1676` and `:1730-1737`. The gate `beats_cone` compares `c3_cd` to `cone_bound_rel` (`:698-699`) across two different normalizations. Fix: build the basis and measure both cal/eval drift on the same tensor (either both `block_out` or both `hidden_states[-1]`), and record the space in the cert.

**P1-3 — Overfit cells are fully executed instead of short-circuited.**
`wish_def` is computed only after the per-layer solve/quantize loop (`:2086`), while `N_cal=512` C3 cells enter `solve_sequential_absorption_torch` at `:2001` with `ridge = 1e-5*mean_diag` for `alpha=0` (`compiler.py:359`) on a rank-≤512 Gram. The rejection is only evaluated later at `:2119-2133` (`oracle.py:396-402`). This runs an ill-posed `12288³` solve and then a bf16 forward with the adjusted weights. A non-finite result raises in `_to_scaled_ceil`/Cholesky (`compiler.py:67-69`, `:435`) and is caught per model (`:2268-2274`), producing `sweep=[]` → `sweep_truncated` → whole live run fails after spend. Fix: detect `n_cal < (1-alpha)*k_max` before any solve and emit the rejection row directly (`apriori_accepted=False`, `overfit_obstruction=True`, zero absorb).

**P1-4 — Bit accounting ignores the emitted serialization width.**
`compiler.py:1316` serializes codes as `int8` (1 byte/weight); `:1329`/`:1355` count only `bits` (3) plus 16 scale bits; `uncounted_metadata_bits` is set to `0` at `:1442`. `verifier.py:997` verifies `len(raw_codes) == m*k` but does not charge the 8 bits/weight. The staged pack therefore stores 8 bits/weight while certifying 3 (`stored_bits 25600` for a 64×128 projection whose `codes_b64` decodes to 8192 bytes = 65536 bits). Fix: either bit-pack codes to `bits` and verify the packed length, or charge `8` bits in `stored_bits` and set `uncounted_metadata_bits` accordingly.

**P1-5 — KG5 does not enforce the prereg’s `≥2.0s` non-primary window.**
`modal…:786` checks `duration_s >= min_win_s` only when `require_primary_window` is true; `:827` sets it only for `n_cal==16384 and alpha==0.15`. The amendment requires `>=2.0s` on all other arms (`PREREG_AMENDMENT_V2_1.md:57`). The producer uses `2.1` (`:1960`), but the evaluator would pass a 30-sample 0.2 s arm. Fix: pass a per-arm minimum (`5.0` primary, `2.0` secondary) into `_check_arm_telemetry`, and check `decode_s`/`decode_tokens`.

**P1-6 — The live producer is never exercised; KG4/5 are tested only on a hand-built payload.**
`test_pcwsc_v2_cloud.py:65-171` constructs `_make_synthetic_live_h200_payload`; `:731-738` asserts PASS/FAIL on it. No test calls `run_remote_h200` or a real `_run_one_model` (it is a nested closure inside `_execute_live_h200_sweep`, `:1356-2325`). Consequently the actual shape of `eval`, `computed_bounds_scaled`, `live_lean`, and `nvml` produced live is unvalidated; the only producer test is `remote_executor` returning that synthetic JSON (`:367-374`). Fix: factor `_run_one_model` into a testable function and run it against a mocked 2-layer CPU model, asserting the exact payload keys consumed by `evaluate_kg_cloud_4/5`.

### P2

**P2-1 — Hard-coded certificate slack multipliers; staged and live paths disagree.**
Live: `eps = loc*1.15*wish_mult` (`modal…:2096`), `lam = lam_cal*(1+0.05*wish_def)` (`:2095`), `cone = max_drift*(1.15+0.6*wish_def)` (`:2112-2113`). CPU/HF: `eps = loc*clamp(cv_margin,1.05,4.0)*wish_mult` (`compiler.py:1069`, `:1786`). The live path has no 4-fold CV and uses a fixed 15% instead. These are inflation factors, not derivations, and they move the accepted/rejected boundary in the overfit direction. Fix: use the same CV-margin construction in live, record the margin, and remove the fixed 1.15/0.05/0.6 constants from the certificate parameters.

**P2-2 — HF CLI `n_cal` is rounded up, which can cross the Wishart boundary.**
`compiler.py:1548-1562`: `n_seq_b = ceil(cal_tokens/seq_len)`, `actual_n_cal = n_seq_b*seq_len`; the cert uses `actual_n_cal`. A request just below `(1-alpha)K` can be accepted by a few tokens. Fix: reject or truncate to exactly `cal_tokens`, and record both requested and actual.

**P2-3 — `verify_bundle` does not bind the bundle to the preregistered architecture.**
`verifier.py:1015` recomputes the cap from `weights_pack` shapes; `:1102-1114` re-evaluates with `n_cal`/`k_max` from the cert; nothing checks `d_model`, `k_mlp`, `num_layers`, or `cone_directions` against `prereg`. A one-layer 64×64 bundle verifies with `0` axioms. Fix: add a `verify_bundle(..., prereg=...)` binding for model id, layer count, `d_model`, `k_mlp`, and `cone_directions == 8`.

**P2-4 — `dequant_f16_sha256` is never recomputed; live packs have no payloads.**
`verifier.py:986-992` only validates the 64-hex form; `:995-1002` checks `codes_b64`/`scales_f16_b64` hashes when present but never reconstructs `dequant_f16` from them. Live bundles use `embed_payloads=False` (`modal…:2071`), so no code/scale payload exists. The digest therefore binds nothing verifiable. Fix: decode codes+scales in the verifier and recompute `dequant_f16_sha256` (or embed a compact packed payload).

**P2-5 — `peak_vram_mib > 512` is trivially satisfied by model weights.**
`modal…:1718` uses `max_memory_allocated` after `reset_peak_memory_stats` (`:1612`), so it includes the 9B/4B model itself (tens of GiB). The gate at `:805` cannot detect a missing KV-cache/activation allocation. Fix: subtract the post-load baseline (`memory_allocated` after `mdl.eval()`) or measure `max_memory_allocated - baseline`.

### P3

**P3-1 — “Blocked PyTorch ActGram-EF parity” is not tested.** `modal…:1146-1155` checks only shape and `isfinite`; it never compares against `_quantize_matrix_actgram_ef` (`compiler.py:131-228`). The docstring at `:988` claims parity. Fix: run both on a small matrix and assert equal codes/scales/`w_q` within an exact tolerance.

**P3-2 — `required_r5_controls` is never programmatically cross-checked.** `prereg_pcwsc_v2_1_cloud.json:135-156` lists 20 IDs; `test_pcwsc_v2_cloud.py` covers them only via docstrings (`:190-778`). Add an assertion that every prereg control ID appears in a declared `IMPLEMENTED_R5` set.

**P3-3 — `KG-CLOUD-6` PASS does not execute the R5 suite.** `verify_pcwsc_v2_cloud.py:467-474` sets `kg6_pass` from AST + modal guards only; the summary at `:553-556` says “external 3x -I … required”. `STAGE1_VERDICT.json` nevertheless reports `KG-CLOUD-6: PASS`. Fix: require a signed R5 result artifact before PASS, or mark `PARTIAL_EXTERNAL`.

**P3-4 — Chunked CE does not prevent full `[B,S,V]` logits.** `modal…:1644-1650`: `out.logits` is materialized by the forward; `shift_logits` is a view, but `valid_logits = shift_logits.reshape(-1,V)[mask]` (`:1648`) copies ~1 GiB float32 for `B=8,S=128,V=262144`. This is safe on 141 GiB but does not implement the claimed “never materialize full `[B,S,V]`” (`:1588`). Fix: compute CE per sequence-chunk directly from `out.logits`, or use a fused CE that accepts hidden states.

## 4. Axis-by-Axis Evidence Matrix

| Axis | Verdict | Exact evidence |
|---|---|---|
| 1. Runtime feasibility / truncation | `PARTIAL` | `modal:2294-2320` truncation fail-closed; `modal:374-384` + `compiler:463-485` 5.5M dispatches/arm vs `3.1s` charge; `STAGE1_REPORT.md:38` 555.5 s unvalidated; `modal:1923-1952` ≈92.5 GiB host at `N=16384`. |
| 2. Tautological / hardcoded bounds | `OPEN` | `compiler:1313-1314,1355,2006`; `oracle:251-255,390`; artifacts `155648==155648`; `cert_emitter:455-456`; hardcoded `1.15/0.05/0.6` at `modal:2095-2096,2112-2113`. |
| 3. NVML prefill/decode | `CLOSED` (caveats) | `modal:1406-1412,1587-1599,1612,1629-1716,1704-1708`; `min_new_tokens=64`; `50ms`; `≥30`; teardown `2290-2292`; omissions `786`, `827`. |
| 4a. Cloud guards | `CLOSED` | `modal:116-189,192-257,260-275,278-343`. |
| 4b. Layer discovery / receipt | `CLOSED` | `compiler:511-631`; `modal:2358-2383`; residual `AutoModelForCausalLM` risk `modal:1772-1777`. |
| 4c. KG4/KG5 evaluators | `PARTIAL` | `modal:600-740,743-855`; pad contamination `1624`; missing secondary window `786,827`; tests synthetic `test:65-171,731-738`. |
| 5a. CLI/bundles/default live | `CLOSED` | `cli.py:71-84,95-131`; `test:779-815`; `verify_pcwsc:400-430`. |
| 5b. Digests / no `X_eval` peek | `PARTIAL` | `verifier:909-1030,892-906`; unverified dequant `986-992,1010`; live no payload `modal:2071`. |
| 5c. Rank-8 cone | `CLOSED` | `compiler:634-679`; `test:715-729`. |
| 5d. Dynamic residual both projections | `CLOSED` | `modal:1997-2031`; `compiler:1674-1721`; hybrid `546-563`. |
| 6a. AST audit | `CLOSED` | `verifier:427-584`; 7 exploit probes `test:618-654`. |
| 6b. Ancestor symlink / regular file | `CLOSED` | `verifier:289-341`; `test:664-679`. |
| 6c. Lean static / lexer | `CLOSED` | `verifier:609-820`; `test:681-713`. |
| 6d. Mid-riser / zero rows | `CLOSED` | `compiler:106-128,365-391`; `test:444-450`. |
| 7. Prereg / test parity | `PARTIAL` | Hashes match; 20 controls only docstring-mapped; `KG-CLOUD-6` PASS without R5 (`verify_pcwsc:467-474,553-556`); stager/live cert construction differs (`compiler:1069` vs `modal:2096`). |

Bottom line: the staging cryptographic chain and the Lean/proof plumbing are strong, but the two items that justify live spend — an independent bit budget and a credible H200 wall-clock bound — are not established. Do not spend until P0-1/P0-2 are fixed and re-audited.

session_id: local-0ac885de3255d0d84e6a39940c761b5097ad4b24b1fb7384c414bd2cb184d64a
````
