# Formal Conjectures modularity preparation — 2026-12-20

- **Local only.** No push, issue creation or PR creation. Human/blinded review pending.
- Live `main` at initial and final check (08:08 UTC): `e688457d92e4b8e29c5b1d9929df72c01d00191a`.
- Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`; all nine dependency revisions matched cached copies. Available memory exceeded 12 GiB before builds.
- **Collision BLOCKED:** [#10567](https://github.com/google-deepmind/formal-conjectures/pull/10567) and [#5519](https://github.com/google-deepmind/formal-conjectures/pull/5519) are open, both fix width and touch the same file. #5519 already provides a Lean refutation and a denominator-docstring review suggestion.
- Requested preflight exited 1, `FAIL_ERROR`, “open PR list incomplete or too large” (1,554 open PRs at reconnaissance, script cap 1,000). Direct paginated file checks confirm at least two collisions. Zero collision is impossible to certify.
- Baseline `lake --wfail build FormalConjectures.Wikipedia.ModularityConjecture` PASS (9,217 jobs, zero warnings).
- Live [refutation](fc_live_refutation_repro.lean) imports the real upstream module. `refute_upstream` proves `¬ ModularityConjecture.modularityConjecture E` for every elliptic `E : WeierstrassCurve ℚ`.
- `#print axioms refute_upstream` = `[propext, Classical.choice, Quot.sound]`. Same for `ap_of_smooth_raw`, `smallPrimes`, `goodExamples`, `ratRed_of_dvd`; all five verified, zero warnings.
- `smallPrimes` certifies raw `ap` values −2 and −3 on the discriminant-37 curve, both rescaled values zero at each corresponding prime.
- Local branch `fix/modularity-conjecture-qexpansion-width-one`; commit `f9eea086bb17b66c5168012dfdf1b8b2ad4aaeb5`, Ahraz Arifuddin, clean tree. One file, +17/−10; reproducer outside checkout.
- Fix uses `qExpansion 1` and `E.LFunction p` (Mathlib local minimal models); corrects raw-count documentation and retains the solved theorem's `sorry`.
- Plain target build PASS (9,217 jobs); `lake --wfail build FormalConjectures.Wikipedia.ModularityConjecture FormalConjectures.Wikipedia.SatoTateConjecture` PASS (9,218 jobs), zero warnings including configured Lean linters.
- `modularFormAn_hasSum` axiom audit PASS `[propext, Classical.choice, Quot.sound]`.
- CI shared libraries build PASS (9,223 jobs); `lake --wfail test` PASS (9,228 jobs), zero warnings. Python tests 48+6 PASS; pinned workflow linter PASS; copyright 2,648 tracked Lean files PASS; `git diff --check` PASS.
- Full problem-library and documentation workflows are outside the single-file local scope in upstream AGENTS.md.
- CONTRIBUTING.md welcomes statement fixes and requires CLA/review. For `HasseWeil.exists_hasAnalyticContinuation_rat` (`research solved`), long proofs belong in an external Lean repo with accepted Palomar entry and `formal_proof` link; short proofs may be included. Mathlib-only hosting is not required. Human-authored visible issue/PR and AI disclosure are required before submission.
- [Issue notes](FC_MODULARITY_ISSUE_NOTES.md) · [PR notes](FC_MODULARITY_PR_NOTES.md) · [Preflight JSON](../../pr_stage/pr_fc_modularity_bugfix/preflight.json) · [Build receipts](../../pr_stage/pr_fc_modularity_bugfix/).
