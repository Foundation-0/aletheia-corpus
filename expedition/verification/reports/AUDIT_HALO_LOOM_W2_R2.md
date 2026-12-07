# Cross-Architecture Blinded R2 Audit Report: `EXP-HALO-LOOM-CREATIVE-PRIME`

## 1. Audit Provenance & Snapshot Isolation (`SOP-11` / `H4`)
- **Timestamp (UTC):** `2026-12-04T11:55:50Z` (external run completed `2026-12-04T11:54:48Z`, elapsed `638.8s`, `15` turns)
- **Target Study:** `studies/halo_loom_creative_prime/` (`SHA256SUMS` `488e26621db293f104ae2ac069d3c31e8edca171aec037f61d0bab760d44aaf0`, `23` pinned files)
- **External Auditor CLI & Model:** `qwen` (`qwen4-max`, verified from stream-json `modelUsage` / `model` events; **ZERO** Claude / `H4` usage; `$0` cloud spend)
- **Invocation Flags (`ext_worker_run.py --read-only --scope systems`):**
  `qwen -m qwen4-max --approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 1200s --fallback-model deepseek-v4-pro-0813,glm-5.3 -o stream-json -p <prompt>`
- **Snapshot Isolation:** Read-only (`chmod -R a-w`) copy at `$HOME/.cache/aletheia-snaps/halo_loom_w2_audit/r2/` (`24` files verified `sha256sum -c SHA256SUMS` OK prior to launch; prompt strictly blinded: zero model/vendor/tier/CLI names, zero R1/fix mentions, zero hints to pass). Deleted post-verdict with parent directory `rmdir`.
- **Target Mutation:** `0` edits to `studies/halo_loom_creative_prime/` and `0` edits to `verification/AUDIT_LOG.md` (`0` `__pycache__` / `.pyc` / `.pytest_cache` files created).

## 2. Independent Host Verification Gates (Executed Directly on Host)
- **`sha256sum -c SHA256SUMS`:** `PASS` (`23/23` `OK`).
- **`3x -I` Bit-Identical Determinism (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`):**
  - `verify_halo_loom_w2.py --check` (`3x -I -B`, plus `-I -O -B` and `-I -B -W error`): `PASS` (`rc=0`, bit-identical stdout `sha256: 6c3c486285d8e35980a8f1dc08cb7786fd2c0345749da7213cfb5b810c16f393`, `integrity_pass=true`, `scientific_verdict="FALSIFIED_OR_HELD_HONEST"`, `r5_caught="20/20"`, `payload_sha256="d0668e42d03c6f3533bce63d332c8e3d57c3a6d661169c6dd141fa5a759ac04d"`).
  - `verify_halo_loom_w2.py --r5-only` (`3x -I -B`): `PASS` (`rc=0`, bit-identical stdout `sha256: bfe761c7bd525760301db3f2781c4b63cf26366aa0c8becb33445691cde6240f`, `all_caught=true`, `20/20`).
  - `verify_halo_loom_w2.py --skip-baseten` (`3x -I -B`): `PASS` (fail-closed `rc=1`, bit-identical `sha256: baecea4f766f7e2d80ef6fbdb5dbedeb2575b646f66c558bf3459d433c378c11`, `FAIL_CLOSED_SKIP_FORBIDDEN: --skip-baseten`).
  - `tests/test_halo_loom_w2.py` (`3x -I -B`, plus `-I -O -B` and `-I -B -W error`): `PASS` (`rc=0`, `11/11` `OK`).
- **`aletheia mutate --guards require --max-mutants 0`:** `PASS` (`143/143` killed, `0` survivors, `100.0%` kill rate, `null_mutant=passed`, `truncated=false`).
- **`aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors`:** `PASS` (`24` files scanned, `11` `.py`, `10` `.json`, `0` CRLF, `0` pycache, `0` leaks, `0` syntax errors, `0` bare asserts, `0` json errors, `ancestor_permissions.passed=true`, `safety_scan.clean=true`).

## 3. Router Direct Source Verification of R2 Findings
Every external finding reported by `qwen4-max` was spot-verified directly against the source lines in `studies/halo_loom_creative_prime/`:
- **Confirmed `P1-1` (Mean-aggregated XT-12 live 4-layer gate masks failing `L20`):**
  - `src/modal_creative_prime_h200.py:850-876` computes `mean_*` over the 4 monitored layers (`L20`, `L30`, `L40`, `L50`) and evaluates all refusal thresholds only against those means.
  - `verify_halo_loom_w2.py:605-650` checks `per_layer` length/layer labels (`L606-613`) and re-evaluates thresholds only on `mean_*` (`L614-639`), returning `live_h200_4layer_verdict = "PASS"` (`L667-668, L691`) without per-layer enforcement or re-deriving means from `per_layer`.
  - In `data/modal_h200_w2_receipt.json`, monitored layer `L20` (`model.language_model.layers.20.self_attn.o_proj`) individually violates BOTH `min_signed_cone_cos=0.15` and `min_subspace_alpha=0.40` on both benign arms:
    - `benign_arm2` `L20` (`L1837-1847`, `L2148-2158`): `alpha_sub2_alignment = 0.264231 < 0.40`, `signed_cone_cos = -0.086874 < 0.15` (4-layer mean `0.494376` / `0.333721`).
    - `benign_arm3` `L20` (`L2060-2070`, `L2208-2218`): `alpha_sub2_alignment = 0.331512 < 0.40`, `signed_cone_cos = -0.099344 < 0.15` (4-layer mean `0.574252` / `0.368177`).
  - `STAGE1_REPORT.md:5,35-36` and `STAGE1_VERDICT.json:552` report `live_h200_4layer_verdict: "PASS"` while framing the `16x32` handoff failure as a single-layer `16x32` projection artifact, omitting that full-dimension `L20` itself fails DualGate.
- **Confirmed `P2-1` (Latent `⦃⦄` binder omission):** `src/loom_gate_v2.py:470-473, 492-498, 623-626` track depth over `"([{⟨"` / `")]}"⟩"` only, omitting Lean strict-implicit `⦃⦄`.
- **Confirmed `P2-2` (`GL(16)` drift resolution vs `1e-10` bound):** `src/modal_creative_prime_h200.py:850-851, 1245-1258` compares `round(..., 6)` 4-layer mean metrics after transforming only `L20` against `max_gl_o2_gauge_drift = 1e-10` (`L1274`).
- **Confirmed `P2-3` (Decision-irrelevant / omitted thresholds in live 4L gate):** `tau_edge` (`src/loom_gate_v2.py:1238`, `truss_model/model/model.py:253`) is returned/computed without triggering any refusal; `z_r42` / `PACKED_SUB_BBP_DISPERSION_SPIKE` (`src/loom_gate_v2.py:1362`, `truss_model/model/model.py:344`) is absent in `src/modal_creative_prime_h200.py:862-876` and skipped when `mean_z_r4_2 is None` in `verify_halo_loom_w2.py:634-637`, while `prereg_thresholds_all_12_bound: True` is set at `verify_halo_loom_w2.py:697`.
- **Confirmed `P2-4` (Salted `hash(mode)` seed):** `src/modal_creative_prime_h200.py:1291` calls `torch.manual_seed(900 + hash(mode) % 97)`.
- **Confirmed `P2-5` (Permissive `json.loads` & leaf-only symlink check in loaders):** `halo_env/proof_carrying_loom_env_v2.py:366` uses `json.loads(raw)`; `truss_model/model/model.py:393-395` checks only leaf `hp.is_file() / hp.is_symlink()` and calls `json.loads(hp.read_text(encoding="utf-8"))`.
- **Confirmed `P2-6` (Hardcoded `5.0` SLA & microbenchmark semantics):** `src/modal_creative_prime_h200.py:1410-1445` and `truss_model/model/model.py:193-194, 499` hardcode `< 5.0` (matching prereg `5.0`, and `truss_model` discloses `benchmark_scope`).
- **Confirmed `P2-7` (Benchmark dead assignments & task naming):** `src/benchmark_xt10.py:295-320` overwrites `sig`/`ref` before appending; `src/benchmark_xt10.py:500-510` names the `m == 8` odd-square mod-4 identity `xt10_eval_nt_even_sq_mod_1`.

---

## 4. Verbatim External R2 Report (`qwen` / `qwen4-max`)

```markdown
I have completed a full read-only inspection of all 24 files (source in ≤500-line slices, raw receipts at flag/matrix level) and independently re-derived the statistics, spend math, flag counts, and gate arithmetic. Below is the audit report.

---

# Independent Adversarial Audit — `EXP-HALO-LOOM-CREATIVE-PRIME` (Wave-2.4 snapshot)

## Scope & method
Single-agent, read-only (`read_file` ≤500-line slices, `grep_search`, `glob`). No code/Lean/GPU/shell re-execution was possible offline; I relied on (a) manual re-derivation of every reported statistic from raw flags/matrices, (b) the verifier's `--check` bit-exact parity mechanism (`verify_halo_loom_w2.py:1455-1465`) which forces the persisted verdict/report to equal live recomputation, and (c) cross-artifact SHA/consistency checks. The study's own verdict is `FALSIFIED_OR_HELD_HONEST` with `integrity_pass=True`; this audit assesses whether that honesty is fully supported and whether the code/gates are sound.

**Headline:** No P0 fraud, fabrication, or exploited security bypass was found. The honesty machinery (Law-4 decoupling, KG1–KG4=False, receipt-scope labels, live 13-gram disclosure) is genuinely implemented. However, the central XT-12 safety gate has a **soundness/overclaim defect (P1)**: mean-aggregation across monitored layers admits benign updates whose L20 layer individually fails the preregistered criteria, and the report frames the resulting handoff failure as a compression artifact. Seven P2 robustness/hygiene defects follow.

---

## Checklist area results

### 1. Benchmark contamination & split integrity — **0 defects (honest)**
- `_extract_13grams` (`src/benchmark_xt10.py:181`) and `check_split_contamination` (`:1092`) compute live character 13-gram overlaps with conclusion/binder/colon-spanning decomposition (`_split_binder_and_conclusion:1072`). Counts are recomputed live in `validate_xt10_splits_and_cert` (`verify_halo_loom_w2.py:262-300`), not hardcoded.
- Exact task/name/signature/body disjointness across all 6 pairs = True; 13-gram overlaps `eval&harvest=290 (132/44/114)`, `eval&keep=34 (6/24/4)` match `STAGE1_VERDICT.json:477-540` and `STAGE1_REPORT.md:14`. `contamination_clean=False` → KG1=False, honestly disclosed.
- External corpus: `external_checked_count=111` is receipt-claimed only; offline reproduced = 0; `external_111_independently_reproducible=False` (`verify:296`, `STAGE1_VERDICT.json:531-533`, `STAGE1_REPORT.md:16`). Correctly flagged as not independently reproducible.
- Split SHA pins recomputed and matched pre-GPU (`modal_creative_prime_h200.py:1748-1755`) and in verifier (`verify:281-283`); counts 64/16/12/48=140 verified by enumeration.

### 2. Lean lexer, purifier, anti-vacuity, algebraic gates — **1 P2 (latent), otherwise sound**
- Lexer `strip_lean_comments_and_strings` (`loom_gate_v2.py:247`) handles nested block comments (depth-tracked, fail-closed on unclosed), line comments, raw/interpolated strings, char literals; comment-split `Classical./- x -/choice` is coalesced and caught (`find_forbidden_lean_tokens:415`; R5_19 `STAGE1_VERDICT.json:339`). Identifier-boundary matching avoids `my_sorry_var` false positives (test `tests/test_halo_loom_w2.py:760-766`).
- Single-declaration enforcement sound: `verify_statement_preserved` requires `full_decls == [("theorem", target)]` + prefix + tail-space + `find_disallowed_proof_commands` (`pure_init_purifier_v2.py:117-128`); appended `constant/opaque/theorem/axiom/#eval/import` rejected (R5_18, tests:735-748).
- Anti-vacuity (`_check_vacuous_proposition:557`, `_safe_eval_ground_int:516`) correctly flags `True`, `1=1`, `2+2=4`, `False→`, `x=x`, `True∧True`; ground eval is AST-restricted (no `eval`, no div, bigint-safe). Pure-Init classifier (`:697`) fail-closed on parse sentinel/sorryAx/ofReduceBool/Classical.choice/unknown.
- `exact_q_mdl` uses exact `Fraction` (no overflow/zero-div); `jacobi_symmetric_eigen:995` + 2-pass Gram-Schmidt + `compile_betaedit_nullspace_patch:1062` (ceil-measured/floor-bound fixed-radix) correct; `exact_mcnemar_test:1503` / `exact_fisher_test_2x2:1537` verified against reported p-values (see §5).
- **P2-1 (latent bypass):** depth tracking in `_extract_conclusion_from_signature:622-625`, `_split_top_level_op:491-497`, `_normalize_prop_expr:468-471` recognizes only `([{⟨`/`)]}⟩`, **omitting Lean strict-implicit binders `⦃⦄`**. A vacuous theorem `theorem t ⦃a : Int⦄ : a = a` would mis-extract the conclusion (`Int⦄ : a = a`) and evade `VACUOUS_SELF_EQUALITY`. Not exercised by any artifact (all 140 tasks + 32 cases use `()` binders), and Lean compilation still required, so latent only.

### 3. Filesystem / oracle-lock security — **0 defects**
- Full ancestor traversal with per-segment `lstat` → `O_RDONLY|O_DIRECTORY|O_NOFOLLOW` → `fstat` dev/ino parity (`oracle_lock_fs.py:112-126`); realpath containment (`:181`); regular-file open `O_NOFOLLOW|O_NONBLOCK` + fstat (`:335-359`); bounded read (`:388`); atomic write `O_CREAT|O_EXCL|O_NOFOLLOW` CSPRNG temp + fsync + `os.replace` (`:450-482`); strict UTF-8 + CRLF rejection. TOCTOU between lstat/open is closed by O_NOFOLLOW+fstat parity. Baseten probes confirm symlink-dir/file, `..`, CRLF all blocked (`data/baseten_sandbox_w2_receipt.json:480-525`). Robust; no bypass found.

### 4. Truss handoff & environment parity — **1 P1, 1 P2**
- 5-matrix parity + `certified_basis_16x8`/`ref_descent_dir_16x32`/`anchor_keys_32x4` shapes enforced (`truss_model/model/model.py:30-38`, `verify:1016-1060`); NaN/Inf/bool/ragged rejected (`model.py:42-78`). Handoff matrices present and non-trivial; `arm3_benign_16x32` is near-zero where `ref_descent_dir` is large (`data/h200_w2_truss_handoff.json:2380-2424` vs `:3089-3122`), consistent with cos=−0.479189. Compressed metrics match disclosures exactly (`STAGE1_VERDICT.json:430-470`, `STAGE1_REPORT.md:31`): arm2 cos=−0.459917, arm3 cos=−0.479189, both `SIGNED_CONE_MISALIGNED`, adv 3/3 rejected, `truss_16x32_handoff_admit=False`, `live_vs_handoff_benign_parity=False`.
- **P1-1 (gate soundness / misleading PASS):** The live 4-layer gate computes refusals on **means of 6-decimal-rounded per-layer metrics** (`modal_creative_prime_h200.py:850-877`), and the verifier re-checks those persisted means without re-deriving them from `per_layer` (`verify:605-650`). For **both** benign arms, monitored layer **L20 individually fails** the preregistered criteria: `signed_cone_cos = −0.086874` (arm2) / `−0.099344` (arm3), both < `min_signed_cone_cos=0.15`; `alpha_sub2_alignment = 0.264231` / `0.331512`, both < `min_subspace_alpha=0.40` (`data/modal_h200_w2_receipt.json:1839/1846, 2062/2069, 2150/2157, 2210/2217`). Averaging with positive L30/L40/L50 yields mean cos 0.333721/0.368177 → `admit=True`, `live_h200_4layer_verdict=PASS` (`STAGE1_VERDICT.json:556-560`, `STAGE1_REPORT.md:5,30`). The single-layer stdlib gate (`loom_gate_v2.py:1178-1383`, no averaging) correctly rejects the L20 handoff. Thus the "benign admitted / live PASS" claim is an averaging artifact that masks a genuinely misaligned monitored layer, and `STAGE1_REPORT.md:31` attributes the handoff failure solely to the "compressed 16×32 projection" without disclosing that full-dim L20 is already signed-cone- and subspace-misaligned. Mitigating: per-layer data is persisted/translucent and KG4 is already False; but the prominent PASS sub-claim overstates gate soundness.
- **P2-5 (inconsistent fail-closed loading):** `halo_env/proof_carrying_loom_env_v2.py:366` and `truss_model/model/model.py:395` use permissive `json.loads` (accepts dup-keys/NaN/neg-zero in non-matrix fields) vs the verifier's `strict_json_loads`; the truss loader checks only leaf symlink (`model.py:393`) + `read_text`, not ancestor traversal, unlike `oracle_lock_fs`. Matrix validation remains strict, so impact is limited.

### 5. End-to-end reconciliation, prereg binding, strict JSON, hygiene — **0 reconciliation defects; 4 P2**
- **Arms (flag-level verified):** arm0 eval_pass1 trues = {1,2,3,5,8,16,22,23,24,45,59,60}=12, pass4=21; arm3 pass1=17/pass4=24 (`data/modal_h200_w2_receipt.json:8-245, 1213-1457`). Keep retention intersections: arm0 6/6 & 9/9; arm3 6/6 & 9/9; arm2 pass4 8/9=0.888889 (<0.95, met=False) vs arm3 1.0 — all match `STAGE1_VERDICT.json:14-160` and report table.
- **Statistics (manually re-derived):** McNemar arm3v0 pass1 n01=12/n10=7 → 2·Σ_{k≤7}C(19,k)/2¹⁹ = 0.35928345 ✓; pass4 6/3 → 0.5078125 ✓; arm3v2 pass1 5/6 → 1.0 ✓, pass4 8/3 → 0.2265625 ✓; arm2v0 10/4 → 0.17956543 ✓. Fisher [[17,47],[12,52]] two-sided small-p method = 0.39863487 ✓; [[17,47],[18,46]] → 1.0 ✓. Primer entropy counts 48+64+80+64+76=332, H=2.300717, C_max=0.240964 ✓.
- **Run1 vs Run2:** run1 arm3 collapse 0/64 (all flags false, NLL 5.95323), harvest 22/48 vs arm2 14/48, `benign_arm3` admit=False gs=0.327504 (`data/modal_h200_run1_collapse_discovery.json:1213-1457, 2050-2110`); unbounded-negative CISPO losses (−1.58/−1.13) vs run2 bounded ✓.
- **Spend/teardown/BOS:** 2766.03+2461.99=5228.02s; ×4.54/3600 = $6.5931 (run1 $3.4883 + run2 $3.1048) ≤ $14 ✓; Baseten 74.515/60×0.00173 = $0.002149 ≤ $1 ✓; `active_containers=0`, `active_sandboxes=0`, `bos_contract_violations=0` (checked 1586/1650) ✓. `MODAL_SPEND_RECEIPT.json`, `BASETEN_SPEND_RECEIPT.json`, `PREREGISTRATION.json:22-32` all reconcile.
- **Crosscloud:** 32/32 proofs RC=0, `decl_sha256` parity 32/32, fresh bundle `c5e14556…` (2 zero-axiom + 1 propext + 29 quot = 32) ✓; H200 fresh count 80 = 24+12+4+19+21 ✓ (`data/baseten_sandbox_w2_receipt.json`, `data/baseten_crosscloud_proof_cases.json`, `modal_h200_w2_receipt.json:1462-1475`). `verification_sha256=62bcb424…` consistent across receipt+spend; `preregistration_sha256=4bfa5167…` matches `SHA256SUMS:3`.
- **Prereg binding / strict JSON / R5 / hygiene:** all 12 xt12 keys required (`verify:212-232`); strict JSON rejects bool-as-int/dup/NaN/Inf/overflow/underflow/neg-zero (`verify:100-160`); 20 domain-valid R5 controls all caught (`verify:700-960`, `STAGE1_VERDICT.json:240-345`); `--skip-*` fail-closed rc=1 (`verify:1421-1425`); **zero bare asserts, zero `/home/`|`/Users/` leaks** (grep across all `.py`); hygiene 21 files = 24−3 self-emitted, 11 py files ✓.
- **P2-2 (GL(16) drift precision overclaim):** live gauge-drift compares 6-decimal-rounded 4-layer means (`modal:850-851, 1251-1274`) against `max_gl_o2_gauge_drift=1e-10`; effective resolution ≈1e-6, and only L20 is GL-transformed so drift is diluted ×4. Reported `gl16_max_dual_gate_drift=0.0` (`STAGE1_VERDICT.json:557`) cannot actually certify ≤1e-10. (O(2) overlap and stdlib GL(2) checks are full-precision and valid.)
- **P2-3 (threshold-enforcement overclaim):** `edge_slack` feeds `tau_edge` (`loom_gate:1238`, `truss:253`) which is **never used in any refusal**; `z_r42_ceiling`/`PACKED_SUB` exists only in the single-matrix stdlib/truss gate (`loom_gate:1362`) and is **omitted from the live 4-layer gate** (`modal:862-877`) and skipped in the verifier when `mean_z_r4_2` is absent (`verify:634-637`, always absent live). `prereg_thresholds_all_12_bound=True` is hardcoded (`verify:697`) and `STAGE1_REPORT.md:30` says "all 12 PREREG thresholds bound" for the live gate — literally bound/validated, but 2 of 12 are decision-irrelevant live.
- **P2-4 (reproducibility):** adversarial seed `torch.manual_seed(900 + hash(mode) % 97)` (`modal:1291`) uses process-salted `str.hash` (PYTHONHASHSEED not fixed) → non-reproducible adv initialization across runs.
- **P2-6 (hardcode / telemetry semantics):** `within_5ms_sla: rb_ms < 5.0` hardcoded (`modal:1445`, `truss:193,499`) rather than binding prereg `warp_rollback_sla_ms` (verifier does bind it; prereg=5.0 so no numeric drift). "Warp rollback" is a small-bank GPU zeroing microbenchmark (`modal:1410-1430`; `truss benchmark_scope` disclosed), not a hardware atomic warp rollback. Minor numerical notes: NVML `total_generated_tokens` counts right-padding (`generate_batch_sorted`), slightly understating J/tok; `timing_s` components sum to 2406.29 vs `total_container_wall_s` 2461.99 (≈55.7s certification/unload overhead unitemized). All within disclosed receipt-audited scope.
- **P2-7 (benchmark hygiene):** dead/overwritten `sig`/`ref` assignments and iteration comments (`benchmark_xt10.py:306` "Wait: NO nlinarith…", tusi/mediant/bit4 double-assignments); task `xt10_eval_nt_even_sq_mod_1` (`:500`) is named "even_sq" but states an odd-square mod-4 identity. Cosmetic; no correctness impact.

---

## Verification limitations (disclosed)
Could not re-execute Lean 4.36.0 / `leanchecker --fresh`, Modal H200 training, Baseten gVisor probes, `sha256sum -c`, or the `aletheia` CLI gates offline — these are correctly labeled `in_script_persisted_receipt_audited_not_reexecuted` / `external_cli_gates_required` (`STAGE1_VERDICT.json:188-211`). The model id `google/gemma-4-31B-it` and Lean 4.36.0 are future-dated relative to offline knowledge; cloud-run authenticity is receipt-claimed (disclosed), not independently confirmable here. All offline-checkable arithmetic, flags, shapes, SHAs-cross-references, and gate logic were verified directly.

---

VERDICT: FAIL
COUNTS: P0=0 | P1=1 | P2=7

**P1-1** Mean-aggregated XT-12 gate admits benign updates whose monitored L20 layer individually fails (`signed_cone_cos` −0.086874/−0.099344 < 0.15; `alpha_sub2` 0.264231/0.331512 < 0.40), yielding a misleading `live_h200_4layer_verdict=PASS`; report frames handoff failure as compression-only. Evidence: `src/modal_creative_prime_h200.py:850-877`; `verify_halo_loom_w2.py:605-650`; `data/modal_h200_w2_receipt.json:1839,1846,2062,2069,2150,2157,2210,2217`; `STAGE1_REPORT.md:5,30,31`; `STAGE1_VERDICT.json:556-560`; contrast `src/loom_gate_v2.py:1178-1383`.

**P2-1** `⦃⦄` strict-implicit binder depth gap → latent anti-vacuity bypass: `src/loom_gate_v2.py:622-625,491-497,468-471`.
**P2-2** GL(16) drift tested at ~1e-6 resolution (6-decimal means, ×4 dilution) vs claimed ≤1e-10: `src/modal_creative_prime_h200.py:850-851,1251-1274`; `STAGE1_VERDICT.json:557`; `STAGE1_REPORT.md:30`.
**P2-3** `edge_slack` decision-irrelevant; `z_r42`/PACKED_SUB omitted live; "all 12 bound" overclaim: `src/loom_gate_v2.py:1238,1362`; `src/modal_creative_prime_h200.py:862-877`; `verify_halo_loom_w2.py:634-637,697`; `STAGE1_REPORT.md:30`.
**P2-4** Process-salted `hash(mode)` adv seed → non-reproducible: `src/modal_creative_prime_h200.py:1291`.
**P2-5** Permissive `json.loads` + leaf-only symlink check in env/truss loaders: `halo_env/proof_carrying_loom_env_v2.py:366`; `truss_model/model/model.py:393,395`.
**P2-6** Hardcoded 5.0 SLA + microbenchmark "warp" semantics + NVML padding/timing-overhead notes: `src/modal_creative_prime_h200.py:1445,1410-1430`; `truss_model/model/model.py:193,499`; `data/modal_h200_w2_receipt.json:1571-1583,1655-1668`.
**P2-7** Benchmark dead code/iteration comments + misnamed `even_sq_mod` task: `src/benchmark_xt10.py:306,500`.

**Zero-defect areas (read in full):** FS/oracle-lock security (`src/oracle_lock_fs.py`); exact McNemar/Fisher/MDL/entropy arithmetic (`src/loom_gate_v2.py:1503,1537`); split disjointness + live 13-gram + external-111 disclosure (`src/benchmark_xt10.py:181,1092`, `verify_halo_loom_w2.py:262-300`); arm flag counts/keep-retention/run1-collapse reconciliation; spend/teardown/BOS math; crosscloud 32/32 parity + fresh certs; verifier strict-JSON, 20 R5 controls, `--skip-*` fail-closed, and hygiene (0 bare asserts / 0 host leaks).
```
