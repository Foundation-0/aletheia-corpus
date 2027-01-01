# SkewMajoritySignedTribonacci verification

Both source files retain their original hashes.

- Lean 4.37.1 compiled with warnings as errors in a fresh directory. The guarded fresh kernel check returned 0.
- The file declares 81 theorems (4 Dynamics, 34 Skew, 43 Signed) and 0 lemmas.
- All 81 axiom reports used only propext, Classical.choice and Quot.sound or no axioms. The source has 0 sorry, 0 admit and 0 custom axioms.

- Python returned 0 with each of `-I -B`, `-I -O -B` and `-I -B -W error`. All three outputs matched byte for byte (1,978 bytes).
- Standard output SHA256 was `861cf787b0fbf5a4c599ad3ec005bff0af72e87fb27a065094d83d4e6eff00d5`.
- The syntax tree contained 0 floats, 0 true divisions and 0 assert statements.

- README.md and PR_BODY.md each passed the strict prose and duplicate checks with 0 failures and 0 warnings.
- SHA256SUMS.txt verified 3/3 files. The leak scan found 0 hits across the six staged files.
