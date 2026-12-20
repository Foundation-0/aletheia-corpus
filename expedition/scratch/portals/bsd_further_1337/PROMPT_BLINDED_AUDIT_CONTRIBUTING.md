# Blinded Independent Audit & `CONTRIBUTING.md` CI Verification for Two `bsd-further` Patch Branches

You are an independent reviewer auditing two candidate patch branches in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo` against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo/CONTRIBUTING.md`.

**CRITICAL BUILD RULES:**
- **NEVER run `lake clean`, `lake update`, `lake exe cache get`, or bare `lake build`!** Preserve the 9,590 warmed `.olean`s in `.lake/`!
- ONLY run targeted `lake build <Module>`, `scripts/check-imports.sh main`, `lean --run checks/Closure.lean`, and lightweight `#print axioms` checks.
- Do NOT push or open PRs. Keep commit author/committer as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.

## Audit Checklist (Execute on BOTH Branches)

First inspect:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo/CONTRIBUTING.md`
2. Top 20 lines of `OAI/NumberTheory/HeckeWeil/Flats/Induction.lean` (for the exact upstream-modification notice comment format required by `CONTRIBUTING.md`: *"Preserve upstream notices and mark changes to upstream files. You can copy the first comment from `OAI/NumberTheory/HeckeWeil/Flats/Induction.lean`."*)
3. Inspect the diffs of:
   - Branch 1: `refactor/c15-small-polynomial-mass` (Issue #1: `OAI/NumberTheory/BSD/RADCOM/C15/SmallPolynomial.lean`)
   - Branch 2: `refactor/tensor-rate-triangle-behrend` (Issue #2: `OAI/NumberTheory/Transcendence/TensorRate/Triangle.lean`)
   *(Note: Branch 3 `feat/bsd-algebraic-leading-term-and-sym2-bridges` adds standalone modules outside the Weak BSD closure and would fail `scripts/check-imports.sh` unreachable-module CI, so DO NOT target Branch 3 for upstream PR — audit Branches 1 and 2 only!)*

For **each** of Branch 1 and Branch 2:
1. Checkout the branch cleanly (do not touch `.lake/`).
2. Read the exact diff against `main` (`git diff main`).
3. Verify:
   - Mathematical & Lean correctness (no proof holes, no `sorry`, no `admit`, no `axiom`, no `native_decide`, public theorem signatures and direct callers 100% preserved!).
   - **Upstream notice requirement:** check if the modified file preserves upstream copyright/notice and includes the exact change-marker comment style from `OAI/NumberTheory/HeckeWeil/Flats/Induction.lean`. If missing, add it cleanly!
   - **Line / Byte delta check:** run `scripts/check-imports.sh main`! Does the branch cleanly **shorten** (or clarify without bloat) the proof AND pass `scripts/check-imports.sh main` with **RC=0**, zero unreachable tracked modules, zero missing imports, and zero comparator changes?
   - If the proof can be tightened further cleanly (e.g., shorter/cleaner lines while staying 100% idiomatic and clear), tighten it and re-run targeted `lake build <Module>` + direct callers!
   - Verify targeted `lake build` (`RC=0`, 0 warnings) + direct callers (`git grep -F 'import <Module>' -- OAI`) + `#print axioms` (ONLY `propext`, `Classical.choice`, `Quot.sound`).
   - Amend/update the branch commit if any compliance fix (like the upstream notice comment) was needed, keeping author/committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, and re-export the updated patch into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/ready_prs/01_issue1_small_polynomial.patch` and `02_issue2_triangle_behrend.patch`.
4. Return checkout cleanly to `main` (preserving `.lake/`).
5. Run a leak scan (`rg`) over both `.patch` files confirming zero `/home/`, zero internal IDs, zero `Co-Authored-By`, zero `sorry`.

## Deliverable
Write a crisp `<= 30`-line blinded audit verdict to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/RECEIPT_BLINDED_AUDIT.md` reporting for Branch 1 and Branch 2:
- `VERDICT=PASS` or `FAIL`,
- Exact commit SHA,
- Exact `scripts/check-imports.sh main` output (modules / lines / bytes before & after, RC),
- Targeted `lake build` + direct callers RC & elapsed time,
- `#print axioms` exact list,
- Confirmation of upstream notice compliance, zero overlap with `shared-costs`, and `RG_EXIT=1`.
