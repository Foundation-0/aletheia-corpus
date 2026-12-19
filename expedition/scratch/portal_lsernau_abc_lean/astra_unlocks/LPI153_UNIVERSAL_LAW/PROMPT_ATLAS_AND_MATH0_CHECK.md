# Quick Check (20s): Atlas-Lean #977 Wanted Status + Formal-Conjectures #977 + Foundation-0/math0 Pages Structure

Run fast read-only checks and write a STRICTLY <= 25-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/ATLAS_AND_MATH0_CHECK.md`:

1. **`facebookresearch/atlas-lean` `#977` Wanted check:**
   - Fetch/inspect `library/WantedExt/NumberTheory/MersenneGreatestPrimeFactorErdosProblem977Wanted.lean` on `facebookresearch/atlas-lean` (`gh api repos/facebookresearch/atlas-lean/contents/library/WantedExt/NumberTheory/MersenneGreatestPrimeFactorErdosProblem977Wanted.lean --jq '.content' | base64 -d` or check local clone under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/`).
   - Explicitly answer: **Is `mersenneGreatestPrimeFactorOverN_holds` UNSOLVED (`sorry` / `Wanted` / open problem they are trying to solve), OR already proved on `main`?** Also check if ANY open PR (other than our own PR #59229) attempts `MersenneGreatestPrimeFactorErdosProblem977Wanted.lean`!
2. **`google-deepmind/formal-conjectures` `#977` check:**
   - Check `FormalConjectures/ErdosProblems/977.lean` (`category research solved` vs `open`, and what proof it links — Stewart 2013 or Lean proof?).
3. **`Foundation-0/math0` GitHub Pages layout check:**
   - Check `gh api repos/Foundation-0/math0/pages` and `gh api repos/Foundation-0/math0/branches --jq '.[].name'` and `gh api repos/Foundation-0/math0/contents --jq '.[].name'` (plus check if `docs/` or `site/` or `index.html` exists, and whether a local clone exists under `[REDACTED_SECRET:unix_home_path]/Projects/`).
   - Report the exact site URL, branch, folder, tech stack (HTML/CSS/JS, Astro, Jekyll, etc.) so Claude Opus 5.5 can build the new blog subpage cleanly matching the existing site design!
