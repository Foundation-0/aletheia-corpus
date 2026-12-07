# Blinded External Panel Verbatim Critiques — `astra-ws-wave4` (`454/454` Pure-`Init` Lean `4.36.0`: `W7/W8`)

- **Audit Round:** `AUDIT-ASTRA-WS-WAVE4-DEC05` (`2026-12-06T05:23Z`, `$0.00` GPU/API spend, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.cache/aletheia-snaps/ws_wave4_audit/meta/PROMPT_BLIND_WAVE4.md` (`66` lines, `8,060 B`, `sha256:fbdf93e498cd531c64ace55cbb57823495f11781aed6e64637d46abd391369ad`, zero model/vendor/tier/CLI/host-path tokens)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/ws_wave4_audit/r1/` (`23` read-only `0444`/`0555` files matching `$HOME/Projects/expedition/studies/astra-ws-wave4/` (`22`) + `$HOME/Projects/expedition/scratch/ASTRA_WS_WAVE4_RECEIPT.md` (`1`) with `diff -rq` = 0; `aletheia audit-check` `PASS`, deleted post-verdict -> `SNAP_GONE=1`, `PYCACHE=0`, `0 .lake/`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `--enabled-tools read_file`, `--max-turns 48`, `route=PASS`, `h4=PASS`, `rc=0`, `245.5s`, `10` assistant turns / `14` reasoning entries, `36` completed `file_system.read_file` calls across all `23/23` files, `513,436 B` / `2,566` lines JSON log `sha256:cfc8a16538ceca037b13624eb9aff7cd567153c77ebb31188cf5d113cbaa1e79`, extracted `4,070 B` / `18` lines critique `sha256:f66cda30952cad892189dc43153355df96b8ee2d71981e1303210410a035c512`, `homing=ORBITING p_fail=0.19 score=+0.62` -> **`PASS`** `P0: 0 | P1: 0 | P2: 2`)
  2. **Panel B (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `route=PASS`, `h4=PASS`, `rc=0`, `225.4s`, read all `23/23` files in full/slices, `14,407 B` / `123` lines log `sha256:a7388db1ad811ce70910dfcf0da53d8f955308ca3c69428dd78b9d6657065072`, `homing=UNCERTAIN p_fail=0.39 score=+0.21` -> **`REVISE`** `W7 = REVISE | W8 = REVISE`, `P0: 0 | P1: 2 | P2: 11`)

---

## Panel A — `vibe` (`mistral-large-4-0`) Verbatim Critique

~~~~text
All 23 files have now been inspected. Every number I recomputed independently (PR fractions, margin flips, EKA-1 crossover `2355.2*(gamma+1)`, speedup fractions `1031/625`, `131/75`, tie ranks, Krein determinants, axiom totals 175+5+10=190 and 122+11+131=264) reconciles with the artifacts.

## Overall Verdict: **PASS**
## Per-Track: **W7: PASS** | **W8: PASS**
## Severity Counts: `P0: 0 | P1: 0 | P2: 2`

## Findings List

- **[P2]** `astra-ws-wave4/w8_pr_collapse_wwhite/PRCollapseWhiteningCert.lean:1` and `:1131` — two **global** `set_option maxRecDepth 10000` and `set_option maxHeartbeats 4000000` commands (no `in` scoping), unlike W7 which uses scoped `set_option ... in`. Not a soundness issue (both are kernel-safe limits, and receipts report 0 warnings), but the checklist asks for global `set_option` hygiene. Fix: scope them with `in` or move into the affected namespace block.
- **[P2]** Cross-artifact peak-RSS inconsistency: `ASTRA_WS_WAVE4_RECEIPT.md:4`, `STAGE1_REPORT.md:6`, and `STAGE1_VERDICT.json:18` all claim peak Python RSS **`24.89 MiB`**, but `W8_PY_RECEIPT.md:30` reports **`30.31 MiB`** for the W8 matrix and `W7_PY_RECEIPT.md:14` reports `24.82 MiB`. All values are far below the 350 MiB cap so no gate is affected, but the single headline number should be the max across tracks (30.31 MiB) or the per-track values should be cited. Fix: align the top-level figure with the per-track receipts.

## Verification Coverage Summary

- **All 23 files read in full or in guided slices** (W7 cert 2,246 lines in 5 slices; W8 cert 2,219 lines in 5 slices; both Python oracles and both test suites end-to-end; both results JSONs spot-checked at gates/R5/tie-rank/summary sections).
- **Lean hygiene:** Both projects are pure-`Init` (`lake-manifest.json` `packages: []`), toolchain `lean4:v4.36.0` identical across tracks. No `sorry`/`admit`/`axiom`/`native_decide`/`Classical.choice`/`partial`/`unsafe`/`opaque`/`noncomputable`/`private`/`lemma`/`example` tokens anywhere in the read slices; `decide` is used only on decidable concrete rational goals (allowed). `VerifyAxioms.lean` lists exactly 190 (W7) / 264 (W8) `#print axioms` entries, matching the claimed theorem counts 1-to-1 with declarations in the certs; axiom breakdowns sum correctly (W7: 175+5+10=190; W8: 122+11+131=264; total 454) with 0 disallowed.
- **W7 soundness:** `spec_unbiased` is non-vacuous — the `beta<1` reject path divides only by `1-beta` (so `q(x)=0` is safe) and the `beta=1` branch is handled by `beta_eq_one_imp_eq`; `invCDFClamped_tok0_iff`/`no_spurious_tok0` and the unclamped spurious-tok0 witness (p=[0,1/2,1/2], u=9995/10000) are correct; `ssm_rollback_impossible_of_collision` is a sound structural argument with three valid concrete witnesses; the disclosed caveat that `mla_rollback_attention_readout_exact` is `congrArg` transport (not numerical semantics) is accurate and honestly cross-referenced to the Python oracle. Python oracle is pure-stdlib, seeded, uses `require()` instead of bare asserts, and all 21 unit tests / 6 R5 controls / 7 gates reconcile with `w7_results.json`.
- **W8 soundness:** Universal PR theorems carry explicit positivity hypotheses (non-vacuous domain); all exact fractions independently recomputed and correct (`326199721/108000061`, `44521/7561`, `654481/112559`, `67081/8059`, `121/51 > 111/50`, `54/85 -> -9699/1053026`, `+3/25 -> -1/2 -> +3/25`); Krein obstruction theorems are sound, with `kreinPQ_no_spd_whitening` genuinely quantifying over arbitrary maps as disclosed. Python oracle is pure-stdlib with seeded RNGs, fail-closed `ValueError` on indefinite input, correct tie-aware AUROC and rank logic; 14 unit tests / 6 R5 controls reconcile with `w8_results.json`, and the SOP-22b `N_cal < d` shrinkage boundary is honestly disclosed rather than hidden.
- **Claim alignment:** Verdicts (`W7 PARTIAL`, `W8 STAGE1_PROMOTED`), theorem counts, axiom breakdowns, caveats, SHA-256 manifest entries, and key metrics are consistent across all ten receipt/report/verdict/results artifacts, with only the P2 items above.
~~~~

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Verbatim Critique

~~~~text
## Overall Verdict: **REVISE**

## Per-Track Verdicts: **W7 = REVISE** | **W8 = REVISE**

`P0: 0 | P1: 2 | P2: 11`

No unsound proof, no disallowed axiom, no false core theorem, and no broken exact arithmetic was found. Both Lean kernels are genuinely pure-core and the headline mathematics is real. The revisions are evidentiary and documentary: two W7 "R5 control" legs and the Python ring-recovery oracle are structurally incapable of failing, and one W8 promotion-record sentence attributes constants to Lean that Lean never proves.

---

## Findings List

### [P1] W7 — "exact ring-buffer recovery" oracle compares a value with an identical recomputation

`astra-ws-wave4/w7_mla_spec_obstruction/verify_w7_mla_spec.py:886-904`

```
ring      = run_exact_matrix_recurrence(initial, gamma, step_function)
reference = run_exact_matrix_recurrence(initial, gamma, step_function)
...
drift = max_abs_matrix_diff(ring[rollback_units], reference[rollback_units])
```

Both lists come from the same pure deterministic call with identical arguments, so `max_drift == 0` for every input; no rollback is ever performed. The same pattern repeats for the FP64 witness at `:1001` vs `:1027` (`exact_states` and `reference` are both `exact_decay_states(initial_exact, inputs_exact, alpha_exact)`), compared at `:1029-1031`.

Consequences:
- `ssm["all_exact_ring_recoveries_zero_drift"]` (`:1060-1065`) cannot be false.
- `R5_CTRL_4_SINGULAR_GDN_ZERO_CACHE_COLLISION.clean_pass` = `witness_a["ring_recovery"]["pass"]` (`:1273`) cannot be false.
- `R5_CTRL_5_FP64_DECAY_INVERSION_BLOWUP.clean_pass` = `witness_c["exact_ring_recovery"]["pass"]` (`:1285`) cannot be false.

So the "6/6 R5 controls" total includes two clean-pass legs with no discriminating power, and the headline contrast in `W7_PY_RECEIPT.md:11` / `ASTRA_WS_WAVE4_RECEIPT.md:24` ("22.48% drift vs 0 drift on the ring buffer") is a real measurement set against a tautology. The *Lean* claim survives: `MLASpecObstructionCert.lean:1706-1720` (`ssm_ring_buffer_exact_rollback`) is a genuine induction over `ssmRolloutTrace` using `listGetOpt`, not a self-comparison.

Required fix: make the ring leg reconstruct (store only checkpoint k-1 and replay one step, or reconstruct from a shuffled checkpoint index), or delete the leg and report 4/6 discriminating controls. Note this cuts the empirical support, not the theorem.

### [P1] W8 — promotion record attributes Python-only constants to Lean

`astra-ws-wave4/STAGE1_VERDICT.json:104` states that the "integer-norm 8D negative-margin flip & `W_white` recovery **(+3/25 -> -1/2 -> +3/25)**" is "Lean-certified".

It is not. The Lean witnesses are different vectors with different constants:
- `PRCollapseWhiteningCert.lean:745-747` — `cos(x8,cneg8;29,29) = 20/841 < cos(x8,cpos8;29,25) = 709/725`
- `PRCollapseWhiteningCert.lean:749-751` — `cos(spikex8,spikecpos8;104,32) = 13/16 < cos(spikex8,spikecneg8;104,85) = 200/221`
- margin after spike = `13/16 - 200/221 = -327/3536`, not `-1/2`.

The strings `3/25`, `-1/2`, `54/85`, `-9699/1053026` occur only in `verify_w8_pr_wwhite.py:100-112` and `w8_results.json:445-467`. `STAGE1_REPORT.md:56` (Python-oracle section) is correctly attributed; `STAGE1_VERDICT.json:104` is not.

Required fix: drop the parenthetical from the Lean scope note (or add the `t0=(1,4,24,4,4,0,0,0)` witness to the certificate). The qualitative claim (8D integer-norm margin sign flip, restored by `W_white`) is genuinely Lean-proved, so no W8 conclusion changes.

---

### [P2] W8 — global (unscoped) `set_option` in the certificate

`PRCollapseWhiteningCert.lean:1` `set_option maxRecDepth 10000`
`PRCollapseWhiteningCert.lean:1066` `set_option maxHeartbeats 4000000`

Both are file-scoped, leaking into every subsequent declaration. W7 scopes its two equivalents correctly (`MLASpecObstructionCert.lean:1030` and `:1763` use `... in`). Fix: convert to `set_option ... in theorem ...`.

### [P2] Peak-RSS numbers are mutually inconsistent across artifacts

`ASTRA_WS_WAVE4_RECEIPT.md:5` and `STAGE1_VERDICT.json:14` report peak Python RSS `24.89 MiB`; `W7_PY_RECEIPT.md:14` reports `24.82 MiB`; `W8_PY_RECEIPT.md:31` reports **`30.31 MiB`** — i.e. the global "peak" is below the W8 track's own measurement. Fix: report per-track values and state the true maximum (30.31 MiB, still far under the 350 MiB cap).

### [P2] `mla_kv_compression_ratio` is bare numeral arithmetic presented as a systems result

`MLASpecObstructionCert.lean:1652-1653`:
```
theorem mla_kv_compression_ratio : 320 * 32 = 2048 * 5 ∧ 256 * 8 = 2048
```
No MLA quantity, cache, layer count or byte size appears in the statement; the "6.4x total latent compression, 8x on `c_KV`" reading (`ASTRA_WS_WAVE4_RECEIPT.md:23`, `STAGE1_REPORT.md:28`) is an external interpretation. Fix: express it over `draftKVBytes`/latent widths and prove the ratio, or label it an arithmetic remark and exclude it from the "certified results" list.

### [P2] Two theorem names overstate their statements

- `MLASpecObstructionCert.lean:1815-1837` `split_attention_lse_merge_exact` proves `(dp/T)(np/dp) + (dd/T)(nd/dd) = (np+nd)/T` — a weighted-average arithmetic identity. No `exp`, `log` or softmax exists in either artifact; the Python kernel weight is `1/(1+score²)` (`verify_w7_mla_spec.py:687`). The "lse" label is a misnomer (the receipts do describe it accurately as numerator/denominator merging).
- `PRCollapseWhiteningCert.lean:2138` `orth2_preserves_dot_and_normSq` states `dot2` preservation only; `normSq` is not in the statement (disclosed at `STAGE1_VERDICT.json:124`).

Fix: rename to `split_attention_weighted_merge_exact` and `orth2_preserves_dot2`.

### [P2] "0 prefix recomputations" metric is zero by construction

`verify_w7_mla_spec.py:657-661` — `mla_rollback` is `list(cache[:length])`; `:749-751` samples `layer.projection_calls` immediately before and after that slice, so `recomputed = calls_after_rollback - calls_before` (`:771`) is structurally 0. It therefore measures nothing about cache efficiency (the claim at `ASTRA_WS_WAVE4_RECEIPT.md:24`). The `latent_drift` comparison at `:752-753` *is* a genuine replay-parity check (two independent projection passes). Fix: count projections inside a real rollback path, or drop the metric.

### [P2] `pr_scale_invariant` hypothesis omitted from the narrative claim

`PRCollapseWhiteningCert.lean:2008` requires `hc : 0 < c`. `STAGE1_REPORT.md:47` lists it among results that "hold universally for all `d > 0` and positive rational spectra", with no `c` hypothesis. Fix: add "and any positive scalar `c`".

### [P2] The `121/51 > 111/50` counterexample is described as refuting the wrong factor

`ASTRA_WS_WAVE4_RECEIPT.md:28` and `STAGE1_REPORT.md:48` say it proves "the factor `k` in the `2*(d-k)/alpha` numerator cannot be dropped". The refuted alternative (`PRCollapseWhiteningCert.lean:662-664`) is `111/50 = 2 + 1/5 + 1/50 = k + (d-k)/α + (d-k)²/(kα²)`, i.e. it drops the factor **2**, not `k`. (Dropping `k` from the third denominator gives `2.44 > 121/51` and is not refuted.) Fix: reword to "the factor 2 in the cross term cannot be dropped".

### [P2] `law4_stage1_kill_gate` is hard-wired to γ = 4, producing confusing JSON

`verify_w7_mla_spec.py:1116`: `"law4_stage1_kill_gate": gamma == 4 and alpha <= 3/5 and net_below`. Hence `w7_results.json:230-234` and `:1306-1314` show `"law4_stage1_kill_gate": false` alongside `"net_speedup_below_threshold": true` at γ = 8/16. Fix: rename to `kill_gate_at_gamma4`, or compute the gate per γ.

### [P2] Attestation fields are literals, and one Lean provenance claim is unverifiable

- `verify_w7_mla_spec.py:1347-1351` writes `third_party_imports: 0` and `copied_lines_from_apple_dstreamer: 0` as hard-coded constants, so `w7_results.json:2-5` is self-attestation, not a measurement. (I did independently confirm the four Python files import stdlib only and contain no bare `assert`.)
- `W8_LEAN_RECEIPT.md:3` cites a "59,246-byte certificate prefix" with SHA-256 `c405a4c3…`; the shipped file is 107,792 bytes (`ASTRA_WS_WAVE4_RECEIPT.md:71`) and no prefix hash appears in the manifest, so the claim cannot be checked.

Fix: derive the import audit programmatically and record the prefix boundary plus hash in the SHA manifest.

### [P2] Cosmetic / hygiene

- `w8_results.json:2059-2067`: `tie_ranks.average = ["2","2"]` (strings, from `rank()` returning a float at `verify_w8_pr_wwhite.py:305-308`) vs `.stable = [1,3]` (ints). Cast to int.
- `PRCollapseWhiteningCert.lean:2040`: `pr_k_spike_exact` carries two unused hypotheses (`_hk : 1 ≤ k`, `_ha : 0 < alpha`); the identity holds for `k = 0` too. Document or drop.
- `MLASpecObstructionCert.lean:1922-1938`: `hybrid_eka1_layer_stack_exact` conjoins three independent facts; `batch`, `tokens`, `bytesPerToken` occur only inside the trivial `zero_draft_kv_bytes` conjunct. Disclosed as a caveat (`STAGE1_VERDICT.json:68`), but the theorem has no compositional content and should not be cited as a "hybrid stack" result.

---

## Verification Coverage Summary

All 23 files were read in full (large files in ≤450-line slices): `ASTRA_WS_WAVE4_RECEIPT.md`, `STAGE1_REPORT.md`, `STAGE1_VERDICT.json`; both `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`; `W7_LEAN_RECEIPT.md`, `W7_PY_RECEIPT.md`, `W8_LEAN_RECEIPT.md`, `W8_PY_RECEIPT.md`; `MLASpecObstructionCert.lean` (all 2,246 lines), `PRCollapseWhiteningCert.lean` (all 2,219), both `VerifyAxioms.lean` (192 / 266), `verify_w7_mla_spec.py` (1,422), `verify_w8_pr_wwhite.py` (436), `test_w7_mla_spec.py` (264), `test_w8_pr_wwhite.py` (113), plus representative and boundary slices of `w7_results.json` and `w8_results.json` (gates, all R5 records, EKA rows at B = 1/512 and γ = 4/8/16, MLA/SSM sections, seeds 101-104, `tie_ranks`).

Lean hygiene — PASS. Both certificates are import-free (no `import` line at all; prelude only), manifests declare `"packages": []`. I found no `sorry`, `admit`, `axiom`, `native_decide`, `Classical.choice`, `partial`, `unsafe`, `opaque`, `noncomputable`, `implemented_by`, `macro`, `syntax`, `elab`, `private`, `lemma`, or `example` in either file. `VerifyAxioms.lean` contains exactly 190 (W7) and 264 `#print axioms` entries; every sampled name resolves to a declaration in its certificate, no duplicate entries were observed, and both lists are theorem-only (instances and defs are correctly excluded). Axiom arithmetic reconciles: 175+122 = 297, 5+11 = 16, 10+131 = 141, 190+264 = 454.

W7 soundness — the core is genuine, not vacuous. `spec_unbiased` proves `P_out(x) = p(x)` for all `V`, all probability distributions `p,q`, with no `beta < 1` side condition: the `beta = 1` branch is closed by `beta_eq_one_imp_eq` (acceptMass = p = q), and the reject branch divides by `1 - beta` only after `0 < 1 - beta` is derived from `beta < 1` (`MLASpecObstructionCert.lean:1550-1604`). `invCDFClamped_tok0_iff` is proved in both directions, including the `x.val ≠ 0` case via prefix monotonicity. `ssm_rollback_impossible_of_collision` is correctly stated over *structural* equality of next states and concludes non-existence of any `R`; I re-derived the tilted-key collision by hand (both components land in `<0, 15625>`, so the `rfl` witnesses are sound). `eos_trim_*`, `naive_eos_length_mismatch_witness` (`2 ≠ 3`), and `cdf_last_eq_one`/`cdf_mono`/`cdfScan_bracket` are sound. `split_attention_lse_merge_exact` is true but is an arithmetic merge (see P2).

W8 soundness — the core is genuine, not vacuous. `pr_ge_one`, `pr_le_dim`, `pr_eq_dim_iff_isotropic`, `pr_scale_invariant` are all stated with `0 < d` and strictly positive spectra, which is exactly what is needed because `PR` is totalized (`if t = 0 then 0`), so `PR(0,…,0) = 0 < 1` — the hypotheses are doing real work, not hiding a false universal. `lagrange_identity` is proved for all spectra via the quotient normalizer. `pr_k_spike_exact` / `_upper_bound` are true (I verified the bound algebra reduces to `kα² ≤ kα² + (d−k)`), and every witness constant reproduces exactly: `121/51`, `326199721/108000061`, `44521/7561`, `654481/112559`, `67081/8059`, `165649/160007`. `cos_lt_of_cross_mul`, `wwhite_spectrum_eq_one`, `wwhite_pr_eq_dim`, `perm_preserves_pr`, `orth2_preserves_dot_and_normSq` are sound. The Krein block is sound: `det(WᵀJW) = −(det W)²` excludes `I₂` by `0 ≤ det²` vs `−1 < 0`; `krein2_no_spd_whitening` evaluates at `(0,1)`; `kreinPQ_no_spd_whitening` evaluates at `(0, e₀)` and needs only `q > 0`; `krein2_congruence_preserves_null` is correct (if `v = 0` then `y = 0` forces `det W = 0`).

Python exactness and controls — the oracles are stdlib-only, seeded, free of bare `assert`s, and their exact values reconcile with the JSON: `0/16` vs `7` EOS mismatches, `3` legitimate unclamped `tok-0` hits confined to `(1−1/64, 1)`, `22.4786%` FP64 rollback drift at `α⁻¹² = 4.096e15`, EKA crossover `23·524288/5120 = 2355.2` per γ step, ring `30.87 GB` / `55.57 GB` vs `21.47 GB` at `B=512, L=8192`, τ = `1031/625`, `1441/625` and net `131/75`. The W8 synthetic ranges also reconcile (spiked PR `2.7615`, margin `−0.1940`, co-activation `53.87%`, isotropic PR `58.3795`, ZCA PR `53.7720`, ranks `12/13/16/18/29/64`, tiny gain `31622.78`, shrinkage gain `< 0.60`). W8's six R5 controls are non-vacuous; W7's are not (P1 above).

Claim-vs-proof reconciliation — every count, ratio, threshold and boundary in the six narrative artifacts matches the JSON except the five items above (P1-2 and P2s on `mla_kv_compression_ratio`, the "factor k" sentence, `pr_scale_invariant`, and the RSS figure). The EKA-1 memory/speedup arithmetic, the τ gate, the crossover inequalities, the 454-theorem total and its axiom split, the `105/105` unit-test total (`21×3 + 14×3`), and all twelve R5 counts are internally consistent.

Not independently re-executed: `lake build`, `leanchecker --fresh`, the three isolated Python modes, the unit suites, and the SHA-256 manifest. This audit was restricted to `read_file` (no shell, no writes, no hashing), so those receipts are verified for internal consistency and cross-artifact agreement rather than by re-running the toolchain. Two claims could not be checked at all and are flagged above: the W8 "unchanged 59,246-byte prefix" hash, and the hard-coded clean-room fields.

session_id: local-695556aa918cfcc65a438fd2bb0882ac2e98e4dcf3df728a080bf21f5eaa07ed
~~~~
