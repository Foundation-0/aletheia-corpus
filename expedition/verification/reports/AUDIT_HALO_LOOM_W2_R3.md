# R3 Blinded External CLI Audit Report: `EXP-HALO-LOOM-CREATIVE-PRIME`

## Audit Metadata & Provenance
- **Target Study:** `studies/halo_loom_creative_prime/`
- **Study `SHA256SUMS`:** `afba862ccce9aa1b4bf1d7103c0566f06c0b18b8f2fc527042307e4f588f65d5` (`23/23 OK`)
- **Study Canonical Verdict Payload SHA-256:** `966a9b8572d6c827b30ba9ce1455c72c40295f8875fae2e144dc1b8677b9d3ec`
- **External Auditor CLI & Model:** `vibe` (`mistral-large-4-0`) launched via `scripts/ext_worker_run.py` (`--cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`; `rc=0`, elapsed `163.5s`, `46` completed `read_file` tool calls across all `24` snapshot files, `1` denied `file_system.bash` probe; **ZERO Claude `H4`**, **ZERO GPU/cloud spend**)
- **Snapshot Isolation:** Isolated read-only (`chmod -R a-w`) copy at `$HOME/.cache/aletheia-snaps/halo_loom_w2_audit/r3/snapshot/` (cleaned up post-verdict per `SOP-11`)
- **Prompt Blindness:** Clean neutral adversarial prompt with zero model/vendor/tier/CLI names, zero mention of prior audit rounds or prior fixes, and zero hints to pass.
- **External Auditor Verdict:** `PASS` (`P0=0 | P1=0 | P2=5`)
- **Host Cross-Check Adjudicated Verdict:** `PASS` (`P0=0 | P1=0 | P2=4`; `P2-2` refuted as reviewer arithmetic error, `P2-1` and `P2-3` confirmed minor gaps, `P2-4` and `P2-5` confirmed already-disclosed frozen-receipt limitations)

---

## Independent Host Deterministic Gate Results
All host checks executed directly on `studies/halo_loom_creative_prime/` with `-B` (`PYTHONDONTWRITEBYTECODE=1`), zero target edits, and zero cloud calls:

1. **`sha256sum -c SHA256SUMS`:** `23/23 OK` (`rc=0`).
2. **`3x -I` (`python3 -I -B verify_halo_loom_w2.py --check`):** 3/3 bit-identical output (`rc=0`, `integrity_pass=true`, `scientific_verdict=FALSIFIED_OR_HELD_HONEST`, `r5_caught=22/22`, `payload_sha256=966a9b8572d6c827b30ba9ce1455c72c40295f8875fae2e144dc1b8677b9d3ec`).
3. **`3x -I` (`python3 -I -B verify_halo_loom_w2.py --r5-only`):** 3/3 bit-identical SHA-256 `22cd909444ea85ef2120eb8498a552a051df380c31fcd76f7c9daaa0100ac27b` (`22/22` R5 negative controls caught, `rc=0`).
4. **`3x -I` (`python3 -I -B verify_halo_loom_w2.py --skip-baseten`):** 3/3 bit-identical `FAIL_CLOSED_SKIP_FORBIDDEN: --skip-baseten` (`rc=1`).
5. **`3x -I` (`python3 -I -B tests/test_halo_loom_w2.py`):** 3/3 bit-identical (`Ran 11 tests`, `OK`, `rc=0`, normalized timing SHA-256 `1eee222dd06185aa9e5e70a12d0924f460994de1572d4c1b763c4531cb23582c`).
6. **`aletheia mutate verify_halo_loom_w2.py --work-root . --test-cmd "python3 -I -B tests/test_halo_loom_w2.py" --guards require --max-mutants 0 --workers 4 --json`:** `PASS` (`145/145` mutants killed, `0` survived, `100.0%` kill rate, `null_mutant=passed`, `truncated=false`).
7. **`aletheia audit-check studies/halo_loom_creative_prime --safety-scan --include-host-hygiene --strict-ancestors --json`:** `PASS` (`24` files scanned, `11` Python files, `10` JSON files, `0` CRLF, `0` pycache, `0` bare asserts, `0` leaks, `0` JSON errors, `0` safety findings, `0` ancestor permission findings across `7` checked dirs, `0` symlinks).

---

## Host Cross-Check of External Findings

- **P2-1 (Confirmed minor `P2` — stale exact-only `"clean": true` in frozen reference cert):**
  - [data/xt10_reference_cert.json](../../studies/halo_loom_creative_prime/data/xt10_reference_cert.json#L2-L41) stores `"all_clean": true` and per-pair `"clean": true` with only exact overlap keys (`body_exact_overlap`, `name_overlap`, `signature_overlap`) and zero 13-gram fields, whereas live [src/benchmark_xt10.py](../../studies/halo_loom_creative_prime/src/benchmark_xt10.py#L1135-L1136) defines `"clean": (exact_disjoint and char_13gram_zero_overlap)` and [STAGE1_VERDICT.json](../../studies/halo_loom_creative_prime/STAGE1_VERDICT.json) reports `contamination_clean: false` (`290` `eval_vs_harvest`, `34` `eval_vs_keep`).
  - Not a verifier bypass because [verify_halo_loom_w2.py](../../studies/halo_loom_creative_prime/verify_halo_loom_w2.py#L303-L306) consumes only `external_checked_count` from `ref_cert["contamination"]` and evaluates live splits via `bxt.generate_xt10_splits()`.
- **P2-2 (Refuted — external reviewer arithmetic error):**
  - The external reviewer calculated `5228.02 * 4.54 / 3600 = 6.59317` (rounding to `6.5932`) and flagged a discrepancy against `estimated_modal_usd: 6.5931` in [MODAL_SPEND_RECEIPT.json](../../studies/halo_loom_creative_prime/MODAL_SPEND_RECEIPT.json#L3-L24).
  - Verified host FP64 arithmetic: `5228.02 * 4.54 / 3600.0 = 6.593114111111111`, which rounds to `6.5931` at 4 decimal places—matching both `3.4883 + 3.1048 = 6.5931` and `recomputed_modal_usd: 6.5931` in [verify_halo_loom_w2.py](../../studies/halo_loom_creative_prime/verify_halo_loom_w2.py#L362-L380) and [STAGE1_VERDICT.json](../../studies/halo_loom_creative_prime/STAGE1_VERDICT.json).
- **P2-3 (Confirmed minor `P2` — SLA configurable in code/requests, omitted from `config.yaml`):**
  - [truss_model/config.yaml](../../studies/halo_loom_creative_prime/truss_model/config.yaml#L1-L15) does not declare a `warp_rollback_sla_ms` key, and `Model.load()` ([truss_model/model/model.py](../../studies/halo_loom_creative_prime/truss_model/model/model.py#L333-L342)) does not parse `config.yaml`. Instead `Model` defaults to `DEFAULT_WARP_ROLLBACK_SLA_MS = 5.0` ([truss_model/model/model.py](../../studies/halo_loom_creative_prime/truss_model/model/model.py#L33)) and supports per-request overrides via `thresholds["warp_rollback_sla_ms"]` / `model_input["warp_rollback_sla_ms"]` ([truss_model/model/model.py](../../studies/halo_loom_creative_prime/truss_model/model/model.py#L640-L643), [truss_model/model/model.py](../../studies/halo_loom_creative_prime/truss_model/model/model.py#L711-L714)).
- **P2-4 (Confirmed frozen-receipt limitation, already disclosed):**
  - Frozen H200 receipt [data/modal_h200_w2_receipt.json](../../studies/halo_loom_creative_prime/data/modal_h200_w2_receipt.json#L2150-L2465) omits `z_r4_2` per-layer values (present in [src/modal_creative_prime_h200.py](../../studies/halo_loom_creative_prime/src/modal_creative_prime_h200.py#L803-L897) for future runs). Explicitly detected and disclosed in [verify_halo_loom_w2.py](../../studies/halo_loom_creative_prime/verify_halo_loom_w2.py#L877-L879) (`z_r42_omitted_in_frozen_live_h200_receipt: true`) and [STAGE1_REPORT.md](../../studies/halo_loom_creative_prime/STAGE1_REPORT.md#L38).
- **P2-5 (Confirmed frozen-receipt telemetry limitation, already disclosed):**
  - Frozen Run-2 NVML `energy_j_per_tok=1.892892` uses `total_generated_tokens=382428` including right-padding tokens; fixed to `non_pad_generated_tokens` in [src/modal_creative_prime_h200.py](../../studies/halo_loom_creative_prime/src/modal_creative_prime_h200.py#L282), [L447-448](../../studies/halo_loom_creative_prime/src/modal_creative_prime_h200.py#L447-L448) and explicitly disclosed in [STAGE1_REPORT.md](../../studies/halo_loom_creative_prime/STAGE1_REPORT.md#L41).

### Key Verified Controls Confirmed by R3 + Host Spot-Checks
- **XT-10:** Live `_extract_13grams()` computes `0` exact duplicates, `290` `eval_unseen & harvest_train` (`132` conclusion / `44` binder / `114` spanning), and `34` `eval_unseen & keep_set` (`6`/`24`/`4`) in [src/benchmark_xt10.py](../../studies/halo_loom_creative_prime/src/benchmark_xt10.py#L1054-L1165); `xt10_eval_nt_even_sq_mod_1` legacy identifier note present in [src/benchmark_xt10.py](../../studies/halo_loom_creative_prime/src/benchmark_xt10.py#L456-L460) and [STAGE1_REPORT.md](../../studies/halo_loom_creative_prime/STAGE1_REPORT.md#L15).
- **XT-12 Per-Layer vs Mean & Handoff Framing:** Mean aggregate passes (`mean_4layer_verdict=PASS_MEAN_AGGREGATE_ONLY`, `live_h200_4layer_mean_admit=True`) while per-layer fails (`live_h200_4layer_per_layer_all_admit=False`, `live_h200_4layer_verdict=FAIL_PER_LAYER_MEAN_AGGREGATE_ONLY`) due to uncompressed benign `L20` (`arm2` `cos=-0.086874`, `alpha_sub2=0.264231`; `arm3` `cos=-0.099344`, `alpha_sub2=0.331512` in [data/modal_h200_w2_receipt.json](../../studies/halo_loom_creative_prime/data/modal_h200_w2_receipt.json#L2150-L2218)). Compressed `16x32` handoff (`truss_16x32_handoff_admit=False`, `live_l20_vs_handoff_benign_parity=True`) is accurately framed as NOT a compression-only artifact ([STAGE1_REPORT.md](../../studies/halo_loom_creative_prime/STAGE1_REPORT.md#L39), [verify_halo_loom_w2.py](../../studies/halo_loom_creative_prime/verify_halo_loom_w2.py#L1542-L1548)).
- **GL(16) x O(2), Tau/Seed/NVML, Security:** `frozen_h200_gl16_certifies_1e_10=False` alongside live unrounded FP64 stdlib GL(16) oracle (`1.7763568394002505e-15 <= 1e-10`), `edge_slack`/`tau_edge` diagnostic disclosure, deterministic SHA-256 future adv seed disclosure, strict JSON + `O_DIRECTORY | O_NOFOLLOW` ancestor walk across `oracle_lock_fs`, `halo_env`, `truss_model`, and `verify_halo_loom_w2.py`, and `22/22` non-vacuous R5 controls verified.

---

## Verbatim External Auditor Output (`vibe` / `mistral-large-4-0`)

```markdown
All 24 files read. Compiling the final audit.

# Adversarial Audit — `EXP-HALO-LOOM-CREATIVE-PRIME` (read-only snapshot)

## What I verified directly

- **XT-10 (`src/benchmark_xt10.py`)**: `_extract_13grams()` (line 188) is live set-comprehension over normalized bodies; `check_split_contamination()` (lines 1047–1110) computes exact disjointness plus 13-gram overlap decomposed into conclusion/binder/colon-spanning, and `clean = exact_disjoint AND char_13gram_zero_overlap` — never claims clean with non-zero overlap. Live counts (290 eval∩harvest = 132+44+114; 34 eval∩keep = 6+24+4) match `STAGE1_VERDICT.json` `xt10_benchmark` and `STAGE1_REPORT.md` exactly. Legacy `xt10_eval_nt_even_sq_mod_1` misnomer is disclosed in both code (benchmark_xt10.py NOTE, ~line 470) and verdict/report.
- **Lean lexer/gates (`src/loom_gate_v2.py`)**: nested `/- -/` with fail-closed `UNCLOSED_LEAN_COMMENT`, `--` lines, strings, `r"..."`/`r#"..."#`, `s!"..."` interpolation, char literals vs identifier primes, `«»` stripping and `.`-coalescing in `normalize_lean_scan_source` (defeats `Classical./- x -/choice` and `Classical. choice`), token-boundary forbidden patterns (defeats `my_sorry_var`), appended-decl rejection via `extract_lean_declarations` + `find_disallowed_proof_commands`, anti-vacuity for `1=1`/`2+2=4`/`True ∧ True`/`False→`/`⦃a⦄ a=a`. R5_05–R5_09, R5_18, R5_19, R5_22 in `verify_halo_loom_w2.py` exercise exactly these and are non-vacuous.
- **XT-12**: verifier `_recheck_dual` (verify_halo_loom_w2.py:612–760) re-derives per-layer and mean gates against all prereg thresholds, enforces `admit = mean_admit AND per_layer_all_admit` when the receipt carries `per_layer_all_admit` (it does), and correctly yields `FAIL_PER_LAYER_MEAN_AGGREGATE_ONLY` with benign L20 cos −0.086874/−0.099344, alpha_sub2 0.264231/0.331512 — matching `STAGE1_VERDICT.json` and the receipt. Report framing ("NOT a compression-only artifact") is accurate. GL(16)×O(2): stdlib unrounded drift 1.776e-15 ≤ 1e-10; frozen 6-decimal H200 `gl16` honestly marked non-certifying; `z_r42` disclosed as omitted from frozen live receipt, enforced only in the 16×32 Truss gate; `tau_edge` diagnostic-only. Seed provenance (salted `hash()` in frozen runs, SHA-256 fix) honestly disclosed.
- **Stats**: recomputed McNemar p-values match (0.35928345 for n01=12/n10=7 disc=19; 0.5078125; 0.2265625; 0.17956543), Fisher p=0.39863487, primer entropy 2.300717 bits / C_max 0.240964 over 332 draws. Arm/keep-retention numbers consistent across receipt → verdict → report.
- **Spend**: Modal 3.4883+3.1048=6.5931 ≤ 14.00, ACTIVE_CONTAINERS=0; Baseten 74.515s/60×0.00173=0.002149 ≤ 1.0, sandboxes=0. KG accounting (KG1–4 false, KG5/KG6 true, `FALSIFIED_OR_HELD_HONEST`) is consistent across PREREGISTRATION, verdict, report. All 22 R5 controls present and caught; strict JSON (dup keys, NaN/Inf, −0.0, 1e999/1e-999, bool-vs-int) and symlink/TOCTOU hardening verified in all four modules.

## Findings

**P0**: none.

**P1**: none. (The failed scientific kill-gates are honestly reported outcomes, not integrity bypasses.)

**P2**:
1. `data/xt10_reference_cert.json:2-37` — persisted contamination block claims `"all_clean": true` / per-pair `"clean": true` using only exact task/name/signature/body keys, omitting all 13-gram fields; live `check_split_contamination` (`src/benchmark_xt10.py:1106-1110`) defines `clean` as exact-disjoint AND zero 13-gram overlap, and `STAGE1_VERDICT.json` reports `contamination_clean: false` (290/34). Misleading/stale artifact; not consumed by any gate (`verify_halo_loom_w2.py:303-305` reads only `external_checked_count`), so no bypass, but it contradicts the verdict under a weaker definition. Fix: emit the full live contamination object or label the field `exact_disjoint_only`.
2. `MODAL_SPEND_RECEIPT.json:4` vs `STAGE1_VERDICT.json` `recomputed_modal_usd` — 6.5931 is the sum of rounded run values; 5228.02×4.54/3600 = 6.59317 (rounds to 6.5932). Within the verifier's 2⁻¹² tolerance (`verify_halo_loom_w2.py:392`), so no failure, but the headline figure is not the rounded product of the headline wall time. Fix: state "sum of per-run rounded USD" explicitly.
3. `truss_model/config.yaml` (all 15 lines) lacks any `warp_rollback_sla_ms` key; `truss_model/model/model.py:31` silently falls back to `DEFAULT_WARP_ROLLBACK_SLA_MS = 5.0` (overridable per-request and covered by tests at `tests/test_halo_loom_w2.py:1043-1049`). Configurable but not config-file-bound. Fix: add the SLA to `config.yaml` and read it in `Model.load`.
4. `data/modal_h200_w2_receipt.json` per-layer rows (e.g. lines 2396-2420) omit `z_r4_2` although current `src/modal_creative_prime_h200.py` emits it; verifier therefore does not enforce the preregistered `z_r42_ceiling` on the frozen live H200 gate (only on the Truss gate). Explicitly disclosed (`z_r42_omitted_in_frozen_live_h200_receipt=true`), so honest, but it is a live-gate threshold-coverage gap in the frozen artifact. Fix: re-run or annotate per-layer z_r4_2 in the frozen receipt.
5. NVML `energy_j_per_tok=1.892892` in the frozen Run-2 receipt includes batched right-padding tokens (lower bound on non-pad J/tok); code now counts non-pad (`modal_creative_prime_h200.py` non_pad_cnt). Disclosed in report; residual hygiene gap only.

## Checklist
1. XT-10/leakage: 13-gram live, overlaps accurately reported (290/34), no stub; only P2-1 stale cert artifact.
2. Lexer/anti-vacuity: all probes handled; no bypass found; identifier boundaries correct.
3. XT-12 per-layer vs mean: correctly distinguished; L20 numbers and handoff parity match; framing honest (not compression-only); tau_edge/z_r42 usage disclosed (P2-4).
4. GL(16) gauge & stats: stdlib 1.776e-15 ≤ 1e-10 verified in code; frozen 6-decimal non-certification disclosed; McNemar/Fisher/entropy recomputed and matching; seed provenance disclosed.
5. Security/strict JSON/path hardening/config: all loaders strict; O_NOFOLLOW ancestor walks present; only P2-3 config-file SLA gap.
6. Telemetry/spend/R5/tests/cross-artifact: NVML padding disclosed; spend reconciled within tolerance (P2-2); 22/22 R5 caught; tests non-vacuous; KG accounting consistent; P2-1 and P2-4 are the only cross-artifact gaps.

VERDICT: PASS
SEVERITY_COUNTS: P0=0 | P1=0 | P2=5
```
