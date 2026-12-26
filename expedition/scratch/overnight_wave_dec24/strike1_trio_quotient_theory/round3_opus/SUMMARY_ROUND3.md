# Trio quotient dichotomy: shipped

- PR: https://github.com/Foundation-0/quotient-lp-bounds/pull/22 (OPEN, MERGEABLE, all 16 CI checks pass)
- Branch `feat/trio-quotient-dichotomy-lean`, one commit on `origin/main` (0b490a4), independent of #19, #20, #21
- Commit: `e72a6d697c65851fdf22eec8794f99249095ed05` (19 files, all under `certificates/trio_quotient_dichotomy/`)
- Note on issue #13: https://github.com/Foundation-0/quotient-lp-bounds/issues/13#issuecomment-8016331038
- Theorems: 225 written, 297 audited (counting ones Lean generates), 12 modules, Lean 4.37.1, core only
- Clean `lake build`: exit 0, 0 warnings, 0 `sorry`, 0 `native_decide`
- `leanchecker --fresh QuotientDichotomy`: exit 0 (about 38 s)
- `Audit.lean`: exit 0, only `propext`, `Classical.choice`, `Quot.sound`; planted `sorry` in a copy: exit 1, copy deleted
- Not proved: the SVD step from factor excess to the real trace norm; quadratic growth itself is N0 (Fadili-Nghia-Phan Thm 5.2)
- The PR's CI does not build this Lean project (no workflow added); the Lean checks above are local runs
- README changed after the Lean checks (two wording fixes); no Lean file changed
- `/tmp/wt_trio_quotient_dichotomy` deleted after confirming the push

SHA-256:
- `ed36fc6a17af974f59c1099c959996d8278c12ccbf1af4eb4c431a5fac8c20c0` all 19 files (`git ls-files | LC_ALL=C sort | xargs sha256sum | sha256sum`, run in the project folder)
- `2a2ce382ed1930dc2e70bf57c43e3182718c7f32a30b7897b9d769ebc171e88f` README.md
- `5997ff9ad6add6c71207665ff663b3cfde6367cecabbb008c8a07db264954e4e` Audit.lean
- `6e926b26a3670d73c0c51324d412e94f57c4e68da51d5ae2122341a3cc35081a` QuotientDichotomy/PathBound.lean
- `bd6e8c2655b4b45df96f2a852f4809bca2cf09ed38a42b0b7bfc316108d8688e` QuotientDichotomy/Dichotomy.lean
