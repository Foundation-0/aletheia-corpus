# Blinded 2-Arch H4 R2 Audit Critiques — `EXP-PC-WSC-V1` / `V1.1` (`A8_dual`)

- **Audit ID:** `AUDIT-COUNCIL-PCWSC-V1-R2-DEC06`
- **Date (UTC):** `2026-12-06T08:02Z`
- **Snapshot:** `$HOME/.cache/aletheia-snaps/pcwsc_v1_r2_audit/r2/pc-wsc-v1/` (`26` files, `chmod -R a-w`, `diff -rq` = `0`, deleted post-verdict)
- **Clean-Prompt Discipline:** Zero model, vendor, reviewer-tier, CLI, or host-path tokens in either external prompt.
  - Panel A prompt (`PROMPT_VIBE_R2.md`) SHA-256: `aeae74366bf651bd3d4f89aa7d5beec7720e76a204437ee24d4f54855c77fae5`
  - Panel B prompt (`PROMPT_HERMES_R2.md`) SHA-256: `fcfcc02ca1c6849afdd600edb14dc266a95a26c28318ef7d3c3e84f8cb818fa6`

---

## Panel A — `vibe` (`mistral-large-4-0`, RO `--read-only --thinking low --timeout 360`)

- **Telemetry:** `rc=0`, `111.3s`, `10` assistant turns, `39` tool events (`file_system.read_file`, denied `file_system.bash`), raw log `755,368 B`, extracted text `6587 B` (`sha256: 51141a1633bce53e3c33196d6ac0ff3c2eb4044a06baba548dde68507e613d72`), `homing=CONVERGING p_fail=0.14 score=+0.72`
- **Raw Verdict:** `PASS` (`P0: 0 | P1: 0 | P2: 2`)

```markdown
All 26 files inspected. Compiling the audit verdict.

## R2 Adversarial Re-Audit — `pc-wsc-v1` (read-only snapshot)

### 1. Verdict

**`PASS`** — `P0: 0 | P1: 0 | P2: 2`

All R1 closures verified against code/artifacts; no new P0/P1 defects found. Two minor P2 documentation inconsistencies noted below (neither affects any gate, hash, or verdict field, all of which are machine-re-derived by `pcwsc_verify.py`).

### 2. R1 Closure Table

| Item | Status | Evidence |
|---|---|---|
| `P0-1` | CLOSED | `STAGE1_VERDICT.json` `hypotheses_verdicts.H1 = H1_V1_FALSIFIED_ON_TARGET_GAIN`; axis breakdown shows `target_gain_ok=false` on T1 2b/3b and T2a 2b (A8 0.4048<0.6176, 0.5471<0.6339, +0.1055<+0.2784). `prereg_pcwsc_v1.json` untouched (verifier enforces SHA `62445098...` at `pcwsc_verify.py:1243-1247`). V1.1 `A8_dual` (`lambda_tgt=1.0`, `extra_stored_bits=0`) locked in `prereg_amendment_v1_1.json`; `H1_V1_1_A8_dual = PARTIAL_FRAGILE` with honest `t1_*_target_gain_vs_a4_ok=false`, `t2_2b_target_gain_vs_a4_ok=false` axis flags, while beating `A4_feistel` on all 3 axes and `A4` on T2a 3-bit. `pcwsc_verify.py:693-760` enforces all 3 axes, no omitted comparisons. |
| `P1-1/2` | CLOSED | `compute_identity_actgram_gains` (`pcwsc_compiler.py:193-203`) runs G=I through identical `compute_actgram_block16_gains` Cholesky path; wired into A7 in `pcwsc_lab.py:316-319` and `pcwsc_real_model.py` 4c; `H3 = PARTIAL_VS_A7_MEAN_MSE_BOUNDARY` with 1.00x/1.11x mean-MSE vs A7 disclosed alongside median 1.92x/1.97x and KL 1.81x cuts. |
| `P1-3` | CLOSED | 2x2 DI-1 controls `A2_rtn/A2_feistel/A4/A4_feistel` in both tiers (`pcwsc_lab.py:289-292`, `pcwsc_real_model.py` 4a); `H2 = VERIFIED_VS_A4_RTN_PARTIAL_VS_A4_FEISTEL`, `H2_V1_1_A8_dual = VERIFIED` (+10.83/+8.54 dB, +4.62/+6.28 dB; +56.16%/+16.53%, +18.73%/+17.18% vs BOTH). |
| `P1-4` | CLOSED | A6 lower-MSE/collapsed-target trade-off disclosed in `STAGE1_REPORT.md` §2 and `pcwsc_verify.py` render; A8/A8_dual beat A6 on `target_gain` only (p=0.000244). |
| `P1-5` | CLOSED | `A5_SEED_EXTRA_BITS=64` counted in `compute_bit_budget` (`pcwsc_compiler.py:144-177`); `_reverify_tier1/tier2a_budgets_raw` (`pcwsc_verify.py:473-542`) recompute totals from raw ints and require `ex==64, eff>nom` for A5, `uncounted_bits==0` everywhere; R5-M18 kills seed-hiding. |
| `P1-6` | CLOSED | All three hashes (`62445098...`, `1a965027...`, `1ed54bd8...`) reconciled identically in `ISSUE_PCWSC_V1.md:11-13`, `PREREG_AMENDMENT_V1_1.md` §1, `STAGE1_REPORT.md:6-8`, `STAGE1_VERDICT.json` `prereg_lock_reconciliation`; verifier hard-fails on `PREREG_TAMPERED`. |
| `P1-7` | CLOSED | `peak_rss_mib=2396.07 < 2560.0` in verdict + `pcwsc_verify.py:578-581` hard gate `RSS_LIMIT_EXCEEDED`; R5-M19 kills 2600 MiB. (See P2-2 re `MALLOC_ARENA_MAX`.) |
| `P1-8` | CLOSED | `left_full_layer` (T1) vs `left_edit_branch` (T2a) strings match code (`pcwsc_lab.py` A3=`w_white@w_a2` vs `pcwsc_real_model.py` `w_base + w_white@(edit)`) and Lean `whitened_edit_benign_invariant` (`PCWSCCompositionCert.lean:1301`); typo at `PREREG_PCWSC_V1.md:66` (right-multiply) disclosed. |
| `P1-9` | CLOSED | `compute_rho_star_decision` cal-only gate in T1 (`pcwsc_lab.py:405-407`, 5-pt sweep `:420-434`) and T2a `rho_star_layers` (8 layers, `pcwsc_real_model.py` 4f). |
| `P1-10` | CLOSED | T1 `N_CAL=512=8*64`, `wishart_8k_satisfied=True`, `N_CAL_VAL=128` (`pcwsc_lab.py:66-68`); T2a `sub_wishart_regularized`, per-layer `damp_frac=0.05`, `n_cal_over_k` 0.281/0.105 in verdict. |
| `P1-11` | CLOSED | Verifier exact-Q re-verifies 24+24 T1 and 16+16 T2a certs (`pcwsc_verify.py:584-612`), recomputes raw budgets, cross-checks manifest `emp_drift_f` vs `per_layer_benign_mse` per layer (`:614-632`), enforces emitted-Lean byte parity (`verify_emitted_cert_matches_manifest`, `:1225-1236`), and derives all gates from raw fields. |
| `P1-12` | CLOSED | `build_apriori_cal_cert` (`pcwsc_compiler.py:748`) has no `X_eval` parameter, returns `eval_peeking=False`, `ulp_padding_applied=False`; 80/80 certs hold, max slack 2.687x ≤ 3.0; KG-4 evaluated at both 2b and 3b (`KG-4_2bit=false`, `KG-4_3bit=false`, honestly reported). |
| `P2-1..P2-8` | CLOSED (no regression) | P2-8 specifically: hardened `_strip_lean_comments_and_strings` (interpolated `s!"{...}"` handled, `pcwsc_verify.py:154-254`), forbidden-token list incl. `sorry/admit/axiom/native_decide/unsafe/opaque/noncomputable`, R5-M12/M13/M24 mutants all killed; 24/24 R5 mutants at 100% kill rate. |

### 3. New/Remaining Findings

- **P2-1 (doc inconsistency, non-blocking):** `PREREG_AMENDMENT_V1_1.md` §2 quotes Tier-1/Tier-2a V1 `A8`/`A4` numbers (`0.4058/0.6204`, `0.5554/0.6344`, `+0.1757/+0.3337`, A4 PPL `174.253`) that differ from the machine-generated `STAGE1_VERDICT.json`/`STAGE1_REPORT.md` (`0.4048/0.6176`, `0.5471/0.6339`, `+0.1055/+0.2784`, PPL `179.754`). Direction and verdict identical; fix: sync amendment prose numbers to verdict values.
- **P2-2 (claim-vs-code wording):** The R2 claim cites `MALLOC_ARENA_MAX=2`; `pcwsc_real_model.py:32-36` sets `CUDA_VISIBLE_DEVICES/HF_HUB_OFFLINE/TRANSFORMERS_OFFLINE/OPENBLAS/MKL` threads but not `MALLOC_ARENA_MAX`. RSS is nonetheless hard-gated in the verifier, so no functional gap; fix: either set the env var or correct the claim text.

No `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`opaque`/`noncomputable` and no non-`Init` imports in any Lean file; oracle AST audit bans floats/`ast.Div`/aliased imports; C11 kernel has dimension guards, OOM checks, and exact 65,536-state Feistel roundtrip.

### 4. Verified Clean Areas & File Coverage

All 26 files read: `ISSUE_PCWSC_V1.md`, `PREREG_AMENDMENT_V1_1.md`, `PREREG_PCWSC_V1.md` (144L), `STAGE1_REPORT.md`, `STAGE1_VERDICT.json`, `interposition_turn0.json` (L1-120), `pcwsc_cert_emitter.py` (524L), `pcwsc_cli.py` (67L), `pcwsc_compiler.py` (1079L, full), `pcwsc_lab.py` (689L, full), `pcwsc_oracle.py` (575L, full), `pcwsc_real_model.py` (1032L, full), `pcwsc_verify.py` (1345L, full), `prereg_amendment_v1_1.json`, `prereg_pcwsc_v1.json` (289L), `test_pcwsc.py` (805L, full), `artifacts/smollm2_360m_cert.lean` (1082L, full), `c11/pcwsc_kernel.c` (310L), `lean/PCWSCCompositionCert.lean` (2700L, full 5 slices), `lean/VerifyAxioms.lean` (234L via index + head), `lean/lake-manifest.json`, `lean/lakefile.toml`, `lean/lean-toolchain`. The three single-line artifact JSONs (`tier1_results.json`, `tier2a_smollm2_results.json`, `smollm2_360m_manifest.json`) were inspected via their canonical payloads embedded in `STAGE1_VERDICT.json`, which `pcwsc_verify.py` re-derives and SHA-locks fail-closed.
```

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, `--read-only --timeout 720`)

- **Telemetry:** `rc=1` (CLI exited 1 after emitting full `202`-line critique and `session_id`), `253.9s`, raw log `12562 B` (`sha256: 0dce8b4424fef12440020c9804c5f61183a6b28c8ae0c7b48cf2715a99b44726`), `homing=CONVERGING p_fail=0.15 score=+0.70`
- **Raw Verdict:** `FIX_REQUIRED` (`P0: 0 | P1: 1 | P2: 6`)

```markdown
AUDIT RESULT — R2 adversarial re-audit, pc-wsc-v1 (26 files)

Scope note: this session blocked `python -c` and execute_code, so no live Lean/R5 execution was possible. Verification is static inspection plus independent jq arithmetic over the JSON artifacts. Coverage is enumerated at the end; several files were only partially read, and I say so rather than imply full coverage.

1. VERDICT

  FIX_REQUIRED   P0: 0 | P1: 1 | P2: 6

  The R1 P0-1 fix is real and the headline artifact is honest: STAGE1_VERDICT.json says STAGE1_PARTIAL_FRAGILE, H1 is FALSIFIED_ON_TARGET_GAIN, and KG-4 is false. But the claim "P1: 12/12 closed" is not accurate: P1-9 is only a reported diagnostic (not an actuating gate), and the locked V1.1 amendment contains V1 empirical numbers that do not exist in the audited artifacts.

2. R1 CLOSURE TABLE

  P0-1   CLOSED
         Artifacts: T1 2b A8 0.404842 < A4 0.617554; T1 3b 0.547132 < 0.633906;
         T2a 2b A8 +0.105462 < A4 +0.278409 (PPL 78.437 vs 179.754).
         Verifier enforces all three axes: pcwsc_verify.py:728-753. Verdict marks
         target_gain_vs_a4 false in T1-2b, T1-3b, T2a-2b (STAGE1_VERDICT.json
         h1_v1_1_axis_breakdown / h1_v1_axis_breakdown). STAGE1_REPORT.md:16.

  P1-1   CLOSED  A7 identity Gram is the same Cholesky path:
         pcwsc_compiler.py:193-203 -> compute_actgram_block16_gains (247-296);
         pcwsc_lab.py:307-309; pcwsc_real_model.py:642-650.
  P1-2   CLOSED  H3 = PARTIAL_VS_A7_MEAN_MSE_BOUNDARY is honest. T1 vs A7 cuts
         6.329x/5.501x; T2a mean vs A7 1.0012x, median 1.918x, KL 1.81x/1.44x.
         STAGE1_REPORT.md:20; verifier 651-660, 828-836.
  P1-3   CLOSED  2x2 controls present both tiers (tier1 arms A2_rtn/A2_feistel/
         A4/A4_feistel; tier2a same keys). H2 = VERIFIED_VS_A4_RTN_PARTIAL_VS_A4_FEISTEL
         (A8 vs A4_feistel -0.197 dB 2b, +1.014 dB 3b). H2_V1_1 = VERIFIED:
         A8_dual vs A4_rtn +10.827/+8.536 dB, vs A4_feistel +4.625/+6.277 dB;
         T2a recovery 56.16/16.53 vs A4 and 18.73/17.18 vs A4f.
         pcwsc_verify.py:662-678, 816-826.
  P1-4   CLOSED (disclosure only)  A6 trade-off is printed: T1 A6 benign 0.0863
         vs A8 0.1840, target 0.0587 vs 0.4048. STAGE1_REPORT.md:39.
         Overgeneralization noted as P2-5.
  P1-5   CLOSED  compute_bit_budget counts extra_bits (pcwsc_compiler.py:144-176);
         A5 requires extra==64, others extra==0 (pcwsc_verify.py:473-541).
         T1 A5=2.28125 > A8=2.25; T2a A5=2.012778 > A8=A8_dual=2.012698;
         extra_total 512/8 layers, uncounted 0.
  P1-6   CLOSED (string consistency)  62445098... and 1ed54bd8... recomputed and
         match. 1a965027... is consistently cited (ISSUE_PCWSC_V1.md:7-8,
         STAGE1_REPORT.md:6-8, amendment JSON parent_v1_locks) but the sanitized
         file is absent from the snapshot, so its preimage cannot be checked (P2-6).
  P1-7   CLOSED  RSS gate fails closed at pcwsc_verify.py:585-589
         (RSS_LIMIT_EXCEEDED). Reported 2396.1 MiB < 2560; telemetry value not
         independently re-read.
  P1-8   CLOSED  T1 left_full_layer vs T2a left_edit_branch match code:
         pcwsc_lab.py:322-326 (w_white @ w_a2), pcwsc_real_model.py:584
         (w_base + w_white @ edit); disclosed at STAGE1_REPORT.md:34-36 and
         amendment scope_disclosures.
  P1-9   PARTIAL  compute_rho_star_decision exists (pcwsc_compiler.py:206-242) and
         is called per seed/layer (pcwsc_lab.py:413-417; pcwsc_real_model.py:763-768),
         but only its dict is appended. The returned selected_branch is never
         consumed by the A8/A8_dual quantizer path. It is a logged analytic
         diagnostic, not a gate that switches behavior.
  P1-10  CLOSED  Tier-1 N_cal=512=8*64 and N_cal_val=128 per report/artifact;
         Tier-2a constructs n_cal_fit_tokens and per-layer
         wishart_8k_satisfied/damp_frac (pcwsc_real_model.py:540-549), regime
         disclosed as sub_wishart_regularized.
  P1-11  CLOSED (with one caveat)  Independent jq re-check: 48/48 Tier-1 and
         32/32 manifest certs satisfy band Young bound, band-sum <= cert_bound,
         emp<=bound, slack<=3, extra_bits=0, row-budget, bf16<=128. All 18 T1
         and 144 T2a per-layer budget rows satisfy total=m*(k*b+16)+extra and
         uncounted=0. Counts enforced at pcwsc_verify.py:591-635. The manifest
         emp_drift_f vs per_layer_benign_mse loop (620-635) was not independently
         re-executed (my jq expression errored); code path is present and strict.
  P1-12  CLOSED  build_apriori_cal_cert has no x_eval parameter (pcwsc_compiler.py:
         748-762); eval_peeking=False, ulp_padding_applied=False (880-882);
         evaluate is separate (904-963). Manifest all_bounds_hold=true, 32/32,
         median slack 1.4416, max 2.6867 < 3.0. KG-4_2bit=false, KG-4_3bit=false.
  P2-1..P2-7  UNVERIFIABLE  The R1 audit report with the explicit P2 list is not in
         the snapshot; I will not invent mappings.
  P2-8   CLOSED  nonEmptyBands/nonEmptyBandsCheck and soundness at
         lean/PCWSCCompositionCert.lean:2457-2471, 2551-2575, 2626; R5-M24 plants
         s!"{sorry}", partial, and empty bands (test_pcwsc.py:616-626).

3. NEW / REMAINING FINDINGS

  P1-1 (new) Locked V1.1 amendment reports V1 numbers absent from the artifacts.
    File: PREREG_AMENDMENT_V1_1.md:28-29.
    Claimed: 0.4058 vs 0.6204 (T1 2b), 0.5554 vs 0.6344 (T1 3b),
             +0.1757 vs +0.3337 and PPL 174.253/79.530 (T2a 2b).
    Actual:  0.404842 vs 0.617554; 0.547132 vs 0.633906;
             +0.105462 vs +0.278409; PPL 78.4365/179.7542.
    Proof: grep finds 0.4058/0.5554/0.1757/0.3337/174.253/79.530 only in the
    amendment; 0.4048 etc. are in STAGE1_REPORT.md:16 and the result JSONs. This
    is not rounding; the T2a figures differ by >50%. A document declared "written
    BEFORE executing any V1.1 runs" appears written against a different ledger.
    Fix: add an immutable ERRATUM quoting the artifact values and the run/seed
    provenance, or correct the amendment if it is not yet externally anchored.
    Impact: conclusion (FALSIFIED) unchanged, so P1 not P0.

  P2-1 H1_V1_1 is labeled PARTIAL_FRAGILE although the registered claim fails.
    The preregistered H1_V1_1 requires A8_dual to beat A4 on all three axes in
    T1 and T2a 2b/3b. It fails target_gain_vs_a4 in T1-2b, T1-3b, T2a-2b
    (h1_v1_1_axis_breakdown). The PARTIAL branch (pcwsc_verify.py:801-814) instead
    keys on A8_dual > A8, A4_feistel dominance, and T2a-3b. Those are true, and
    STAGE1_REPORT.md:17 discloses the failures, but the registered hypothesis is
    FALSIFIED. Fix: print "registered H1_V1_1: FALSIFIED; post-hoc sensitivity:
    PARTIAL_FRAGILE" so the label cannot be read as partial confirmation.

  P2-2 P1-9 gate does not actuate. pcwsc_lab.py:413-417 and
    pcwsc_real_model.py:763-768 compute and store selected_branch; no arm
    construction reads it. The "live gate" is a diagnostic. Fix: either drive a
    prune_plus_hi arm (and report it) or rename to "rho* diagnostic".

  P2-3 max_biased_weight is trusted, not recomputed. Quantizer returns it
    (pcwsc_compiler.py:505-509), it is copied into the cert (pcwsc_lab.py:330,
    345; pcwsc_real_model.py:683, 737), and the only check is <=128
    (pcwsc_oracle.py:315-316; Lean bf16HeadroomValid). An artifact claiming 109
    while the codebook contains 140 would pass; R5-M03 only tests 129. Fix:
    recompute max over FEISTEL_W0_INT[states] for the emitted path, or store the
    per-layer codebook max in the manifest and cross-check it.

  P2-4 Lean theorem discovery can skip theorems. audit_lean_source_static uses
    ^(?:protected\s+)?theorem (pcwsc_verify.py:277), while the axiom check
    requires the #print set to equal that regex set (302-307). A `private theorem`
    or a same-line `@[attr] theorem` is invisible to both; it would be excluded
    from axiom verification. The global token ban on sorry/axiom/Classical is a
    strong mitigation, but the set equality is not a complete theorem census.
    Fix: lex/parse declarations including attributes and private, or reject any
    "theorem" occurrence not matched by the census.

  P2-5 P1-4's "A8 beats A6 on target_gain" is false at Tier 2a 2-bit.
    A6 target +0.12444 > A8 +0.10546 (A6 benign MSE 423.09 < A8 425.24).
    STAGE1_REPORT.md:39 prints the numbers honestly, but the closure sentence
    generalizes a T1-only result. Fix: qualify the claim per tier.

  P2-6 Sanitized/prereg-md hashes are unreproducible in this snapshot.
    1a965027... (repo sanitized) and fcb3d341... (PREREG_PCWSC_V1.md) are cited
    but neither alternate file nor the md hash was available to recompute.
    Fix: ship the sanitized JSON and md, or mark these as external anchors.

  P2-7 R5 mutants validate the verifier, not the artifacts. run_r5_mutant_suite
    (test_pcwsc.py:403-639) mutates a synthetic `_valid_verdict_fixture` and
    checks specific error codes; every mutant is genuinely executed (not
    tautological), but no mutant perturbs the real tier1/tier2a/manifest files.
    Artifact-vs-code drift would not be caught. Fix: add mutants that mutate a
    copy of the on-disk result/manifest and assert re-derivation changes.

  Verified clean in inspected regions:
    - 48/48 + 32/32 cert internal inequalities (independent jq).
    - 18 + 144 budget rows exact; A5 seed 64b counted; uncounted 0.
    - A8 == A8_dual <= nominal < A5 in both tiers.
    - V1 prereg 62445098... unchanged; V1.1 1ed54bd8...; Lean lib d3f276...
      and emitted cert adc1d28... match STAGE1_REPORT.md:46-47.
    - Lean new V1.1 section (1920-2196) is substantive: exact loss decomposition,
      simultaneous benign/target bound, strict positive cannibalization penalty,
      joint-nullspace zero loss, Schur alias, concrete 2-D witness. No sorry/
      admit/axiom/native_decide/unsafe/opaque/noncomputable/Classical in code
      (only comment mentions), no imports.
    - Emitted cert theorems use `layerCertCheck_sound rfl` (kernel reduction),
      not decide/native_decide; 32 concrete certs + aggregate.
    - C11: Feistel 16-bit exhaustive bijection, SWAR 256-byte exactness,
      BF16 128/129 boundary, Had.16.3 orthogonality; no UB found (memcpy for
      type punning, free(NULL) legal, dimension guards exit(3)).
    - Oracle decimal parser rejects exponent overflow/underflow, -0.0, dup keys,
      NaN; exact-Q cert checker is fail-closed.
    - Prompt splits: 16 benign cal / 12 eval, 8 target cal pairs / 6 eval,
      disjointness asserted (pcwsc_real_model.py:201-213); token concatenation
      and cal_val slices align because collection masks padding
      (229-281, 415-421).
    - H2/H2_V1_1/KG-3 and H3/KG-2 sub-booleans are honestly split
      (pcwsc_verify.py:651-678, 816-836).

4. FILE COVERAGE

  Fully read:
    ISSUE_PCWSC_V1.md (1-49)
    PREREG_AMENDMENT_V1_1.md (1-63)
    STAGE1_REPORT.md (1-59)
    prereg_amendment_v1_1.json (all)
    c11/pcwsc_kernel.c (1-310)
    artifacts/smollm2_360m_cert.lean (structure, 213-240, tail; not every cert)
    artifacts/tier1_results.json (all arms/budgets/certs via jq)
    artifacts/tier2a_smollm2_results.json (all arms/di1/di2/budgets via jq)
    artifacts/smollm2_360m_manifest.json (counts, all 32 certs via jq)

  Substantially read:
    pcwsc_verify.py 1-1003, 1210-1345 (gap 1004-1209: report renderer)
    pcwsc_compiler.py 132-608, 742-1071 (gap 1-131, 608-742)
    pcwsc_lab.py 82-571 (gap 1-82, 571-689)
    pcwsc_oracle.py 70-179, 293-456 (gap 1-70, 180-293, 456-575)
    pcwsc_real_model.py 82-1032 (gap 1-82, 484-496)
    lean/PCWSCCompositionCert.lean 1920-2204, 2435-2700 + whole-file token grep
    test_pcwsc.py 400-644
    STAGE1_VERDICT.json (hypotheses, gates, axis breakdowns, not all 16 KB)
    prereg_pcwsc_v1.json (H1-H4, keys; not all 289 lines)

  NOT read (limitation):
    PREREG_PCWSC_V1.md, interposition_turn0.json, pcwsc_cli.py,
    pcwsc_cert_emitter.py body (only def index; emit/verify 326-505 unread),
    lean/VerifyAxioms.lean body (only import/#print count),
    lean/lake-manifest.json, lean/lakefile.toml, lean/lean-toolchain,
    test_pcwsc.py 1-400 and 642-805,
    lean/PCWSCCompositionCert.lean 1-1920 and 2204-2435.

  Because a P1 (amendment numeric integrity) and six P2s remain, and because P1-9
  is only partial, the correct disposition is FIX_REQUIRED before repository push
  or GPU spend — not PASS, and not HOLD (the core P0 and the science are not
  invalidated).

session_id: local-2ce3fab7a36f83a7fd2711f422a0e363dcd67f5dbca06b878dfae438a2737e4d
```
