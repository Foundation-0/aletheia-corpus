# S245 R3 Peer-C fixes (no Lean files changed)
- F1 (M): `check_herm_cholesky_dd_zi` now requires square `M` and `check_gauss_int` on every `M` entry before `qi_is_hermitian`; `check_cholesky_dd_int` requires `len(row)==n` for all `Z` rows and `check_int`s all of `Z` upfront.
- F1 tests: refusals for `QI(1/2)`, `QI(0,1/2)`, `"bad"`, `FLOAT_PROBE`, int `M` entries; ragged/overlong `M` and `Z` (`[[2,0],[0]]`, `[[2,0,FLOAT_PROBE],[0,2]]`) rejected.
- F2 (L): receipt §4 + verifier docstring scope the `ok_*`-inside-`require` claim to the verifier file; tests use `expect`/`expect_refusal`.
- Receipt §1 mutation 155 -> 157/157; §6 SHA-256/line counts refreshed for both .py files.
- Gates: lake build 14/14, 0 warnings; VerifyAxioms 266/266 {propext, Quot.sound}; 3x `-I` modes PASS on both .py files.
- aletheia mutate: 157 killed, 0 survivors (100%); clean-copy audit-check PASS (0 findings), /tmp copy deleted.
