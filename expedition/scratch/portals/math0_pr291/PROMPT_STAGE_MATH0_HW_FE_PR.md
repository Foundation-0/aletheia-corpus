# Stage `Foundation-0/math0` PR: Hasse–Weil Functional Equation & Formal Refutation of `ModularityConjecture` (`qExpansion N` Bug)

Do NOT push to GitHub or run `gh`. NEVER modify anything inside `$HOME/Projects/expedition/scratch/portals/bsd_further_1337/repo`.

## Context
Two Lean 4.34.1 proofs have ALREADY been written and verified (`leanchecker` PASS, `#print axioms = [propext, Classical.choice, Quot.sound]`, zero sorries) in `$HOME/Projects/expedition/scratch/portals/math0_pr291/`:
1. `HasseWeilFEDraft.lean` — proves:
   - `Math0.HasseWeilFE.functionalEquation`: for EVERY `(E : WeierstrassCurve ℚ) [E.IsElliptic]` (ZERO external modularity premise!), `∃ N : ℕ, 0 < N ∧ ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ (∀ s : ℂ, 3/2 < s.re → L s = E.LSeries s) ∧ (∀ s, Lambda N L (2 - s) = w * Lambda N L s)`,
   - `certified` (`N > 1`, exact bad-prime support, entire `L` and `Λ`, `1/3 ≤ ‖L 4‖`, `Λ(4) ≠ 0`),
   - All four width-1 modularity coefficient laws (`HasseWeilFEDraft.lean:254–286`),
   - Explicit negative proof that the naive totalized `Complex.Gamma` product fails at `s = -2` (`HasseWeilFEDraft.lean:233–249`).
   - Uses 1,378 of the 1,405 `bsd-further` modules pinned in `math0#291` (`pr291_repo/studies/bsd-further-transfers/hasse-weil/`).
2. `ModularityObstruction.lean` — proves:
   - `ModularityConjecture.refute`: `∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ ModularityConjecture.modularityConjecture E` against the verbatim `Wikipedia/ModularityConjecture.lean` (`formal-conjectures` `main`) definitions, because `qExpansion N` forces `a_1 = 0` for all `N > 1` while `CuspForm (Gamma0 1) 2 = 0` at `N = 1`,
   - Plus proof that raw `E.ap p` changes under `ℚ`-rescaling at `p = 2, 3`.

## Exact Staging Steps
1. Inspect `$HOME/Projects/expedition/scratch/portals/math0_pr291/pr291_repo` (its git remote, branch, commit `cd2afeb9`, `studies/bsd-further-transfers/hasse-weil/`, and `.github/workflows/`).
2. Create a fresh staging clone of `Foundation-0/math0` at `$HOME/Projects/expedition/scratch/pr_stage/pr_math0_hw_fe_and_modularity_refute/repo` (cloning from `https://github.com/Foundation-0/math0.git`, fetching `pull/291/head:pr291-base` so we can stack cleanly on `cd2afeb9` — OR verify `origin/main` vs `pr291-base`).
   - **IMPORTANT:** Check if `math0#291` (`cd2afeb9`) is still open (not yet merged into `main`). If still open, create branch `feat/hasse-weil-fe-and-modularity-refutation` directly from `cd2afeb9` (so the diff cleanly shows ONLY our new files/CI additions on top of `#291`, and our PR can target `main` or `#291`'s head branch cleanly!). Note the base commit SHA clearly in the receipt!
3. Add cleanly into `studies/bsd-further-transfers/hasse-weil/` (matching `#291`'s layout, `lakefile.toml`, `Check.lean`, and CI workflow):
   - `HasseWeilFE.lean` (adapted cleanly from `HasseWeilFEDraft.lean` — zero internal IDs, zero `/home/` paths, clean docstrings),
   - `ModularityObstruction.lean` (adapted cleanly from `ModularityObstruction.lean` — clearly pinning the exact upstream `formal-conjectures` commit SHA from `scout_fc/` / `PR291_MODULARITY_FE_REPORT.md`),
   - `CheckFE.lean` (verifying `#print axioms` on `Math0.HasseWeilFE.functionalEquation`, `Math0.HasseWeilFE.certified`, and `ModularityConjecture.refute`!),
   - Update `studies/bsd-further-transfers/hasse-weil/lakefile.toml`, `README.md`, and `.github/workflows/` (if `#291` has a dedicated workflow for `hasse-weil`, extend it cleanly so CI builds and verifies `HasseWeilFE`, `ModularityObstruction`, and `CheckFE` too!).
4. Reuse the existing read-only `.lake` dependency cache from `$HOME/Projects/expedition/scratch/portals/math0_pr291/pr291_repo/studies/bsd-further-transfers/hasse-weil/.lake` via `cp -a --reflink=auto` inside the staging clone ONLY (so we don't rebuild Mathlib/bsd-further from scratch, and `.lake/` stays gitignored!).
5. Run inside the staged `studies/bsd-further-transfers/hasse-weil/`:
   - `lake build HasseWeilFE ModularityObstruction CheckFE` (must exit 0, 0 warnings on our new files),
   - `lake env "$HOME/.local/bin/leanchecker" --fresh HasseWeilFE` and `ModularityObstruction` (must exit 0),
   - Verify `#print axioms` on `Math0.HasseWeilFE.functionalEquation`, `Math0.HasseWeilFE.certified`, and `ModularityConjecture.refute` = `[propext, Classical.choice, Quot.sound]` only!
   - Verify zero `sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by` in all added files.
6. Check hygiene (`RG_EXIT=1` for internal IDs `LPI-|SOP-|EXP-|CS-|KG-|AUDIT-|Track S`, `/home/` paths, model/CLI names, `Co-Authored-By`; `.lake/` gitignored & untracked; `git diff --check` exit 0).
7. Commit cleanly on `feat/hasse-weil-fe-and-modularity-refutation` as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
8. Write a crisp `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_STAGE_HW_FE_PR.md` with commit SHA, base SHA, exact files added/changed, build/`leanchecker`/`#print axioms` results, and hygiene status.
