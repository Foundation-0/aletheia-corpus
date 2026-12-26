You are applying `bocowgill`'s non-blocking strengthening suggestion on `google-deepmind/formal-conjectures#10924` (`fix/modularity-conjecture-qexpansion-width-one`), which is already approved by both `codrut3` and `bocowgill`.

Read the verbatim review dossier first:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/fc_10924.md`

Exact non-blocking suggestion from `bocowgill` (`2026-12-21T05:12:26Z`):
> "Nonblocking suggestion: with `E.LFunction` now available even at bad primes, a future strengthening could compare every prime coefficient (or every positive-index coefficient), as in the full L-series version of modularity, while leaving the level existential."

### Exact Tasks
1. Reuse `[REDACTED_SECRET:unix_home_path]/Projects/fc-pr-fixes` (or clean worktree off `[REDACTED_SECRET:unix_home_path]/.cache/0thernes-mirror/formal-conjectures`) and checkout branch `fix/modularity-conjecture-qexpansion-width-one` (PR #10924, head `2eee24abb7d1debc7316d96f23457a52899b7866`).
2. Inspect `FormalConjectures/Wikipedia/ModularityConjecture.lean` (and Mathlib's `E.LFunction` definition in this pinned Lean `v4.34.1` toolchain!) carefully:
   - Check the exact type and mathematical semantics of `E.LFunction` at ALL positive indices `n : ℕ` (`0 < n`) and at ALL primes `p : ℕ` (`p.Prime`), including bad primes (multiplicative & additive reduction).
   - Verify mathematically whether `modularFormAn f n = E.LFunction n` for ALL `n > 0` (the full L-series equality `L(f, s) = L(E, s)` for the normalized newform `f` of level `N = conductor(E)`) OR for ALL primes `p.Prime` is the exact cleanest idiomatic statement in `ModularityConjecture.lean`! (Wait: check whether `E.LFunction` is defined as an `LSeries` coefficient function `ℕ → ℂ` on ALL `n : ℕ` via `LSeries.term` / `ArithmeticFunction` or only at primes `p` — inspect the actual Mathlib file! If `E.LFunction` gives the full L-series Dirichlet coefficients for every `n : ℕ` with `n > 0` [with `a_1 = 1` and Euler product multiplicativity], then `∀ n : ℕ, 0 < n → modularFormAn f n = E.LFunction n` is the full L-series version of modularity; if `E.LFunction` is defined at primes or `n` is cleaner with primes, match its exact Mathlib definition accurately and prove/preserve any sanity tests!)
   - Keep `SatoTateConjecture` intact and untouched in semantics; keep the level `N` existential; keep `modularFormAn_hasSum` sanity check intact; update docstrings accurately!
3. Run `lake --wfail build FormalConjectures.Wikipedia.ModularityConjecture` (and any dependent files like `SatoTateConjecture` if imported!) with ZERO warnings and ZERO errors.
4. Follow `apros` + `clean-writing` v1.9.2 (`[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `references/clean-writing.md`): ZERO em dashes, ZERO internal IDs, ZERO `/home/` paths; verify PR comment and any updated description with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes <file>` (`rc=0`).
5. Set git author/committer:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
6. Push to `fix/modularity-conjecture-qexpansion-width-one` on the fork (`ahrazzle/formal-conjectures`), update the PR description if needed, and post a short polite comment to `bocowgill` on `#10924` noting we applied the non-blocking full-coefficient strengthening and verified `lake --wfail build`.

### Output Report
Write a concise report (`<= 45` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_FC_10924_FIX.md`
containing: old/new head SHA, exact updated Lean statement, `E.LFunction` Mathlib semantics check, `lake --wfail build` result, and posted comment URL.
