# Task (RO Fetch): Cache Verbatim `#3494` Proof & Review for Huang–Rao `#3519` Pure-Math Strike

Strictly read-only (ZERO repo edits, ZERO GitHub comments/PRs). Use `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`. Keep output 100% `H4`-clean (pure combinatorics / extremal set theory ONLY).

1. From `1337isnot1337/solved-conjectures` (`main`), fetch verbatim via `gh api`:
   - `results/intersecting-family-degree/PROOF.md` -> save to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hr3519_sources/HR3494_PROOF.md`
   - `results/intersecting-family-degree/REVIEW.md` -> save to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hr3519_sources/HR3494_REVIEW.md`
   - Also check `ls` of `results/intersecting-family-degree/` via `gh api` and save any other `.md`/`.py`/`.lean` files in that directory into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hr3519_sources/`.
2. Check exact SHA-256 of `HR3494_PROOF.md` (compare against `129f1aa72250c2258a23e9f33f04ce406975b4319e97877850cbd61c49feab7c` from `#3494`).
3. Analyze `HR3494_PROOF.md` concisely (under 40 lines) to list:
   - Every place in `#3494`'s proof where "sufficiently large `k`" is invoked (exact lemma/inequality & asymptotic constant!),
   - Whether `n >= 2k + 3` makes any constant drastically smaller than `n >= 2k + 2`,
   - Whether Frankl–Wang Theorem 1.9 (`arXiv:2511.15508v1`, `n >= 3k^2`) or any tighter explicit bound from `arXiv:2602.01692v3` is cited inside `PROOF.md`.
4. Also check quickly via `gh pr view` if `orda-aska` pushed any new commit or comment on `Foundation-0/continuum#102` after `19:09Z` (our last reply).
5. Write summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hr3519_sources/HR3494_FETCH_SUMMARY.md`.
