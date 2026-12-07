# S245 R3B receipt: AUDIT-S245-R3-PEER-C fixes (1M/3L), Lean files unchanged (SHA manifest matches)
- F1 (M): check_cholesky_dd_int runs check_int on every L[i][k], including entries multiplied by D_k=0; check_herm_cholesky_dd_zi requires every L entry to be a Gaussian-integer QI (new check_gauss_int). Added refusal tests for [[2]],[[Fraction(1)]],[0],1 and for FLOAT_PROBE/bool/non-QI/half-integer QI. These tests fail on the old verifier.
- F2 (L): removed the dead ok_true and renamed ok_ldlt_exact to is_ldlt_exact. Also fixed a nesting the audit missed: ok_eigvec called ok_vec_eq, so both now use the new helper qi_vec_eq. An AST check now shows all 28 ok_* are called only directly inside require(...); GATE_MANIFEST is unchanged.
- F3 (L): rational_ldlt_cleared_int already checked squareness; it now also requires exact symmetry up front (LDLT_NOT_SYMMETRIC, VerificationError). Added 4 refusal tests plus is_ldlt_exact tests.
- F4 (L): VERIFICATION_RECEIPT.md L15, §4, §5 updated (single FLOAT_PROBE refusal input, zero float arithmetic); §1 mutation 155/155; §6 SHA-256 manifest updated (all 14 rows re-verified).
- Gates: lake build 0 warnings; VerifyAxioms 266/266; both .py PASS under -I -B, -I -O -B, -I -B -W error.
- aletheia mutate (--max-mutants 0): 155/155 killed, 100%, 0 survivors, null mutant passes.
- Clean copy /tmp/check_s245_clean (no .lake/__pycache__) audit-check PASS, 0 findings; copy removed.
