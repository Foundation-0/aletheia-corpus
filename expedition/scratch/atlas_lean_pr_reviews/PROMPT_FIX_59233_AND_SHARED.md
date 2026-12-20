# Main Fixer Task: `facebookresearch/atlas-lean` PR `#59233` + Canonical Shared `abc` Bridge Across All 3 PRs

You are the **Main Fixer (`claude-opus-5-5`)** for `facebookresearch/atlas-lean` **PR `#59233`** (`feat/fermat-catalan-beal-from-abc`, worktree `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59233`), AND you are responsible for designing, implementing, and compiling the **single shared `abc` hypothesis bridge module** that ALL THREE of our open PRs (`#59233`, `#59231`, `#59229`) will share byte-for-byte!

## Critical Fast-Build Hint (ZERO Mathlib Recompile!)
`atlas-lean` pins **the EXACT same Mathlib rev (`fc4f59e577fe`, `leanprover/lean4:v4.36.0`)** that is ALREADY prebuilt locally at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/.lake/build/lib/lean`
(and check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/.lake/packages/mathlib/.lake/build/lib/lean` or all `.lake/packages/*/.lake/build/lib/lean` dirs!).
Use Lean `v4.36.0` (`$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`) with `LEAN_PATH` pointing to those prebuilt Mathlib/dependency `.olean` dirs + a temporary `/tmp/atlas_59233_olean` dir to compile `WantedExt.NumberTheory.AbcConjectureWanted` (if needed), the shared `abc` bridge, `FermatCatalanBealFromAbc.lean`, and any test file in **seconds**! Do NOT run `lake build` on Mathlib from scratch and do NOT commit `.lake/` or `.olean` files!

## Mandatory Inputs to Read Thoroughly First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/PR_59233_CONTEXT.md` (FULL verbatim review feedback from `zibo-yang`!)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/PR_59231_CONTEXT.md` and `PR_59229_CONTEXT.md` (ONLY to make sure your shared `abc` bridge satisfies EVERY `abc`-hypothesis requirement across ALL 3 PRs!)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/REPO_RULES.md`, `[REDACTED_SECRET:unix_home_path]/Projects/atlas-lean-work/AGENTS.md`, relevant sections of `[REDACTED_SECRET:unix_home_path]/Projects/atlas-lean-work/CONTRIBUTING.md`, and `.github/workflows/*.yml` (check exact CI linters, copyright header, `public`/`module` visibility rules in Lean 4.36, `Graph:`, `Place:`, `Source:` format, test requirements in `library/tests/MathlibExtTest/...`, `formalization.yaml` rules — NEVER edit generated graph files!).
4. Existing upstream files in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-lean-work/` (and check whether `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59233` needs rebasing/merging or already has them):
   - `library/WantedExt/NumberTheory/AbcConjectureWanted.lean`
   - `library/MathlibExt/NumberTheory/UnboundedAbcRadicalRatio.lean`
   - `library/MathlibExt/NumberTheory/KFull.lean` (so `SHARED_CONTRACT.md` documents exact `Nat.IsKFull` and `Nat.powerfulPart` signatures for `#59231` and `#59229` too!)
   - `library/MathlibExt/NumberTheory/FermatCatalanBealFromAbc.lean` (current file in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59233`)
   - Check `formalization.yaml` / `docs/` / `blueprint/` / `Atlas/` for **EXACT verified planned page names** for `Graph:` and `Place:` across all 3 PRs!

## Exact Deliverables
### 1. Canonical Shared `abc` Bridge Module (Shared Across `#59233`, `#59231`, `#59229`)
- Read `library/WantedExt/NumberTheory/AbcConjectureWanted.lean` carefully!
- Build ONE clean module under `library/MathlibExt/NumberTheory/` (e.g. `library/MathlibExt/NumberTheory/AbcConjecture.lean` — check naming conventions in `library/MathlibExt/NumberTheory/` and `CONTRIBUTING.md`!) that:
  - Preserves the existing `WantedExt` abc conjecture target untouched as a **hypothesis** (NEVER imports an external proof, NEVER proves the `WantedExt` target, NEVER touches generated graph files!).
  - Defines the canonical shared `abc` proposition(s) needed across all 3 PRs AND proves the exact equivalences / implications bridging:
    1. The existing `WantedExt` signed-integer / constant-form `abc` formulation (import or state the exact bridge against `WantedExt.NumberTheory.AbcConjectureWanted` — check if `MathlibExt` is allowed to import `WantedExt` in `atlas-lean`'s `lakefile.toml` / `CONTRIBUTING.md`!! **CHECK THIS RULE CAREFULLY!** If `MathlibExt` CANNOT import `WantedExt`, define the exact matching signed-integer constant-form / positive-natural / finite-exception formulations cleanly in `MathlibExt` and prove the exact equivalence / implication bridges between ALL of them, documenting the exact definitional/logical match to `WantedExt.NumberTheory.AbcConjectureWanted`!).
    2. Positive-natural constant form (`∀ ε > 0, ∃ C > 0, ∀ a b c : ℕ, ...`)
    3. Positive-natural finite-exception form (`∀ ε > 0, Set.Finite { ... }`)
    4. Signed-integer constant form (`∀ ε > 0, ∃ C > 0, ∀ a b c : ℤ, ...` matching `WantedExt`)
  - Includes exact Meta copyright header, proper `module` / `public` annotations if `atlas-lean` uses Lean 4.36 `module` system (check `UnboundedAbcRadicalRatio.lean` and `KFull.lean`!), `Source:` citations, and valid `Graph:` / `Place:` metadata (verified against `upstream/main` planned pages, preserving the existing `abc` graph node!).
  - Copy this exact verified file verbatim to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/SHARED_ABC_BRIDGE.lean` so `#59231` and `#59229` can copy it byte-for-byte!

### 2. Complete Fix of PR `#59233` in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59233`
Address **EVERY SINGLE point** raised by `zibo-yang` in `PR_59233_CONTEXT.md`:
- Import and use the shared `abc` bridge module (eliminating any ad-hoc local `abc` definition).
- Ensure all docstrings, module docstring, and drafted PR description (`PR_59233_BODY.md` in scratch) **match the exact proof Lean actually uses** (e.g., Beal triples lying inside the Fermat–Catalan set, exact `ε = 1/84` route, NOT `ε = 1/12`, exact theorem names!).
- Add exact, verified `Source:` citations with precise locators (and check `google-deepmind/formal-conjectures` exact commit SHA & file path if adapted, OR use the repo's exact original-file header convention per `CONTRIBUTING.md`!).
- Add verified `Graph:` and `Place:` metadata (ONLY verified planned pages present in `upstream/main`; explicitly ensure `abc` stays a hypothesis and does NOT claim to prove the `abc` target; zero generated graph files modified!).
- Check if `library/tests/MathlibExtTest/NumberTheory/` requires a corresponding test file (check `UnboundedAbcRadicalRatio.lean` and CI workflows!). If required or standard, add a clean matching test file!
- Check if the branch should stay on its current base or if any files on `upstream/main` (like `KFull.lean` or `AbcConjectureWanted.lean`) are missing from `90a31f4930` — verify `git ls-files` in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59233`! (If `AbcConjectureWanted.lean` is already in `atlas-wt-59233`, no rebase needed; if only on newer `upstream/main`, note that explicitly in `SHARED_CONTRACT.md`!).

### 3. Full Verification & Hygiene
- Compile BOTH the shared `abc` bridge module AND `FermatCatalanBealFromAbc.lean` (plus test file if added) with Lean `v4.36.0` -> exit `0`, ZERO warnings/errors!
- Run `timeout 45 $HOME/.local/bin/leanchecker -v` on both compiled modules -> exit `0`!
- Verify `#print axioms` on every public theorem -> ONLY subset of `[propext, Classical.choice, Quot.sound]`, `0` `sorry`/`admit`/`axiom `/`native_decide`/`unsafe`!
- Run ALL repo CI/lint checks from `.github/workflows/` that apply to modified files (check copyright headers, line lengths, `Graph:`/`Place:` validation scripts if present in repo!).
- Run strict zero-leak scan (`0` hits for `[REDACTED_SECRET:unix_home_path]`, `LPI-`, `SOP-`, `CS-`, `W2-`, `EXP-`, model/CLI names, `aletheia`).
- **Commit** your clean changes locally on branch `feat/fermat-catalan-beal-from-abc` inside `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59233` (DO NOT `git push` yet! Two independent peer reviewers — Astra 6.3 and Mistral 5 Flash — must review and sign off first!).

### 4. Output Files to Write
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/SHARED_ABC_BRIDGE.lean` — byte-identical copy of the compiled shared `abc` bridge module.
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/SHARED_CONTRACT_FULL.md` — full cross-PR contract (exact module path, exact `abc` proposition & bridge lemma signatures, `MathlibExt` vs `WantedExt` import rule, exact `Nat.IsKFull` / `Nat.powerfulPart` signatures from `KFull.lean`, exact verified `Graph:`/`Place:` planned pages for all 3 PRs, exact Formal Conjectures commit SHA & file locators, exact fast `LEAN_PATH` compile command!).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/SHARED_CONTRACT.md` — compact `<= 38 lines` (<= 150 chars/line) summary of the shared contract for coordinator & peer fixers.
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/PR_59233_BODY.md` — updated `apros`-clean PR description matching the exact Lean proof (`ε = 1/84`, shared `abc` bridge, exact `Graph:`/`Place:`/`Source:`).
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/FIX_59233_SUMMARY.md` — compact `<= 35 lines` fixer receipt (commit SHA in `atlas-wt-59233`, exact checklist mapping every `zibo-yang` comment -> how addressed, Lean/leanchecker/axiom/CI check verdicts).
