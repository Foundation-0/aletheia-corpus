You are doing a fast, read-only PR-anatomy & collision check (NO forks/PRs created yet!) so our upcoming PRs to `lsernau/abc-lean`, `google-deepmind/formal-conjectures`, and `facebookresearch/atlas-lean` pass CI on the very first shot.

Tasks:
1. **`google-deepmind/formal-conjectures` exact collision & style check:**
   - Check our own PR `#10780` (`gh pr view 10780 -R google-deepmind/formal-conjectures --json statusCheckRollup,labels,comments` — confirm whether Google CLA passed!).
   - Inspect PR `#10594` (`gh pr diff 10594 -R google-deepmind/formal-conjectures | head -n 80`) to see EXACTLY which theorems in `936.lean` it touches (`2^n±1` vs `n!±1`) and how it formats `of_abc` + `@[category]` tags!
   - Check open/merged PRs touching `364.lean`, `398.lean`, `208.lean`, `616.lean`, `644.lean`, `FermatCatalan`, `Hall.lean` (`gh pr list -R google-deepmind/formal-conjectures --search ... --state all --limit 5`).
   - Read local `_sources/formal-conjectures/FormalConjectures/ErdosProblems/{364,398,208}.lean` (if present) to note exact statement names & `sorry` status.
2. **`facebookresearch/atlas-lean` exact Erdős PR anatomy:**
   - List 3 recently MERGED external Erdős PRs (`gh pr list -R facebookresearch/atlas-lean --state merged --search "erdos" --limit 5 --json number,title,author,files`) and inspect 1 small merged Erdős PR diff (`head -n 100`) + `docs/contributing/code-style.md` (first 40 lines) so we know the EXACT file paths, copyright header, Lakefile/import registration, and CI checks required!
3. **`lsernau/abc-lean` exact in-place diff blueprint:**
   - Compare `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/Astra/*.lean` against `repo/src/New/WittVanishing/` & `repo/src/New/Abc/` (just list which upstream files correspond to each of the 9 `Astra/*` files, plus `repo/src/Theorems/Abc.lean`, `Fermat.lean`, `FermatEquation.lean`, `Szpiro/Rational.lean` where `12*n+89` or `2^2^89` appears).

Write TWO files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/`:
- `PR_ANATOMY_BLUEPRINT.md` (full exact diffs/headers/file mappings)
- `PR_ANATOMY_SUMMARY.md` (STRICTLY `<=30` lines executive cheat sheet for all 3 upstream repos!).
