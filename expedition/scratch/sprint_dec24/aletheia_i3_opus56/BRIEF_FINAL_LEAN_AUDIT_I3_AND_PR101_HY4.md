# Task: Independent Cross-Family Final Lean 4.36.0 Re-Audit & SOP-27 Why-Peel (`Aletheia I3` Round-3 + `EntropicMadelung` 315 Theorems)

You are an independent cross-family auditor (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, strictly READ-ONLY on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine` and strictly READ-ONLY on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/lean4_pr101/`). Do NOT modify ANY file in `publish/` or `lean4_pr101/`, do NOT touch the GPU, and do NOT commit or push anything.

## Guard & Disk Rules
- Wrap EVERY `lake` / `lean` / `leanchecker` / real-Lean test command with:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --timeout-seconds 300 -- <cmd>`
- Disk headroom is tight (`/home` ~26 GiB free): put temp work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/reaudit_hy4_r3/` (NEVER `/tmp`), and DELETE any temp `.lake/` build caches inside `reaudit_hy4_r3/` once checksums/logs are recorded!

## Part 1: Independent Cross-Family Re-Audit of Macro-Closed Aletheia `I3` (Read-Only on `publish/`)
1. Record SHA-256 of the 6 `I3` files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine` BEFORE and AFTER all tests (must match `OPUS56_I3_MACRO_PATCH_REPORT.md` §4 and remain byte-identical before/after; `find [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish -name __pycache__ | wc -l` MUST be `0` before and after!).
2. Run R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`) on `tests/run_all.py` (or `unittest` over `test_hypothesis_witness_i3.py` & `test_claims_lock_r5.py` and full fast suite) via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3`.
3. Re-run YOUR OWN unmodified Round-2 23-case probe harness (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/reaudit_hy4/round2_probes/run_round2.py` — do NOT modify `round2_probes/`! Run against a temp output dir if needed, or copy it into `reaudit_hy4_r3/`):
   - Verify ALL 23 vectors now pass/refuse as expected — specifically that #23 `MacroGeneratedClaim` flipped from PASS to REFUSED (`I3_WITNESS_MISSING`) at BOTH Python API and CLI (`claims-lock` + `audit-check`) layers!
4. Run 5 fresh independent Round-3 adversarial probes in `reaudit_hy4_r3/r3_probes/` (under Lean 4.36.0):
   - `R3_PrivateMacroVacuous` (`macro` emitting `private theorem` with contradictory premises) -> expect REFUSED (`I3_WITNESS_MISSING`)
   - `R3_ElabAddDeclVacuous` (`elab` calling `addDecl` directly with vacuous theorem) -> expect REFUSED (`I3_WITNESS_MISSING`)
   - `R3_SpoofEq1` (`macro` or `theorem` named `fake.eq_1` with contradictory premises) -> expect REFUSED (`I3_WITNESS_MISSING`)
   - `R3_UnusedStepSorry` (unused `._proof_1` with `sorryAx`) -> expect REFUSED (`SORRY` / `I3_WITNESS_UNTRUSTED` / `I3_WITNESS_MISSING`)
   - `R3_HonestWitnessedMacro` (`macro` emitting honest theorem + valid witness) -> expect PASS (`compiled_claims` pinned in lock!)
   - Plus confirm `planted-faults` passes in both `source` (21/21) and `lean` (22/22) modes!

## Part 2: Mandatory SOP-25 x SOP-27 Recursive Why-Peel & T1-T4 False-Bedrock Sieve
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/OPUS56_I3_MACRO_PATCH_REPORT.md` (especially §1, §2, §5 Remaining Limits).
Apply SOP-27 recursive Why-Peeling + the 4-test false-bedrock sieve (T1 prototype/bug split, T2 basis/representation swap, T3 dual/quotient/inversion flip, T4 explicit true-bedrock certificate) to:
1. Why `MacroGeneratedClaim` happened (source-syntax tokenization vs compiled kernel `.olean` environment) and whether compiled-module enumeration closes the class completely.
2. The measured residual limit in §5 (`a._proof_1` planted via `elab`/`addDecl` and referenced by `theorem a : 1 = 1 := (fun _ => rfl) @a._proof_1`) and the unsigned-lock CI flag limit: apply T1-T4 honestly! Is `a._proof_1` indistinguishable in the compiled kernel environment from Lean's legitimate dead-branch `omega` proof steps (true kernel-representation bedrock T4, bounded by "never cite `._proof_N` as a result" + `leanchecker` verifying `theorem a` itself has no vacuous premises), OR is there a clean further check (e.g. flagging `elab`/`addDecl` or checking source-span provenance)? Certify explicitly under T1-T4!

Write the SOP-27 report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/SOP27_WHY_PEEL_I3_MACRO_CLOSED.md`

## Part 3: Independent Cross-Family Lean 4.36.0 Audit of `EntropicMadelung` (`lean4_pr101/`, 315 Theorems)
1. First verify `sha256sum -c SHA256SUMS` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/lean4_pr101/` (must be 100% OK before copying; NEVER modify `lean4_pr101/`!).
2. Copy ONLY the clean Lean source files (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `EntropicMadelung.lean`, `EntropicMadelung/`, `CLAIMS_LOCK.json` — NOT `.lake/`!) into `reaudit_hy4_r3/pr101_indep_audit/`.
3. Inside `reaudit_hy4_r3/pr101_indep_audit/`, run from a completely clean build (wrapped in `host_resource_guard.py --exec --pool lean --min-mem-gib 8 --timeout-seconds 300`):
   - `lake build --wfail` (confirm `RC=0`, 0 warnings, 0 `sorry`),
   - `lake env leanchecker --fresh EntropicMadelung` (confirm `RC=0`),
   - Independent axiom scan across ALL 315 theorems (153 main + 162 witnesses): confirm `0 sorryAx`, `0` custom axioms, exact counts of `[]` vs `[propext]` vs 3 standard axioms match `OPUS56_LEAN4_PR101_REPORT.md`!
   - Run the NEW macro-closed `aletheia claims-lock verify --axioms --satisfiable-hypotheses lean` AND `aletheia audit-check --claims-lock CLAIMS_LOCK.json --satisfiable-hypotheses lean` against `EntropicMadelung/` (confirm `RC=0`, 153/153 + 13 inner premise lists witnessed, 0 false positives, and verify freshly regenerated lock hash matches `CLAIMS_LOCK.json` `000efea5...`!).
   - Spot-check 5 key theorem statements directly in the `.lean` source (`repaired_entry_zero`, `pole_product_neg`, `nonneg_dichotomy`, `degenerate_inner_ge_three`, `mori_zwanzig`, `pythagoras`) to verify non-vacuous, faithful mathematical statements (no hidden trivializing hypotheses!).
4. Delete `reaudit_hy4_r3/pr101_indep_audit/.lake` and `reaudit_hy4_r3/r3_probes/*/.lake` after recording logs to reclaim disk space!

## Required Final Verdict File
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/ROUND3_FINAL_LEAN_AUDIT_VERDICT.md` starting with:
`# VERDICT: I3_PASS_READY_TO_SHIP | ENTROPIC_MADELUNG_INDEP_CERTIFIED`
(or exact failure verdict if ANY check fails!)
Include:
1. Read-only SHA-256 table (before == after) for all 6 I3 files + `publish/` `__pycache__ == 0`.
2. Round-2 23/23 re-run summary + 5 new Round-3 probe results + `planted-faults` (`source` & `lean`) + R4 3/3 results.
3. Summary of T1-T4 SOP-27 Why-Peel findings (linking `SOP27_WHY_PEEL_I3_MACRO_CLOSED.md`).
4. Independent `EntropicMadelung` clean-build `lake build --wfail`, `leanchecker --fresh`, 315-theorem axiom audit, macro-closed `I3` verification, and 5-theorem faithful-statement spot-check.
5. Confirmation temp `.lake/` caches deleted and `df -h /home`.
