# PR Ship Receipt: cyclic CSS qLDPC frontier
- PR: https://github.com/Foundation-0/math0/pull/366 (number 366)
- Head SHA: ca80a2b30a767e6e3d7c0cdf561e97f90df0a948
- Branch: study/cyclic-css-qldpc-frontier; study at studies/cyclic-css-qldpc-frontier/
## Independent zero-shared-code verification (/tmp/check_v3_qldpc.py, stdlib only)
- P14 [[168,28,9]] w=6: ranks 70/70 give k=28; P17 [[204,34,10]] w=6: 85/85 give k=34
- P24 [[288,48,11]] w=6: 120/120 give k=48; Q20 [[160,44,10]] w=8: 58/58 give k=44
- Gross [[144,12,12]] w=6: 66/66 give k=12; all rows exactly w in all five codes
- CSS orthogonality H_X H_Z^T = 0 mod 2: zero odd overlaps in every row pair
- Witnesses (data/X/support, data/Z/support): exact weight d, zero syndrome vs
  the opposite check matrix, and NOT in the same-type stabilizer rowspace
  (own GF(2) Gaussian elimination); all passed for all five codes
- Lower-bound exclusion searches not re-run (multi-hour B&B); stated [d,d]
  bounds and call counts are consistent in every certificate
## Hygiene and packaging
- Deliverable originals carried 75 bare asserts plus an __debug__ guard that
  blocked -O mode; shipped copies use explicit raises, and the refactored code
  rebuilt all 16 code matrices bit-for-bit against the shipped certificates
- Zero /home/ paths, internal IDs, __pycache__ and ELF binaries in committed files
- SHA256SUMS: 56 entries, sha256sum -c 100% OK in the study folder
## Gates and CI
- apros gate --dupes --strict local: README.md 0/0, FINDINGS.md 0/0, PR body 0/0
- apros gate on live PR body fetched via gh pr view: 0/0 PASS
- verify_certificates.py: 15/15 certificates OK under -I -B, -I -O -B, -I -B -W error
- CI on PR 366: all 7 checks pass (certificate replay on 3.11/3.12/3.13,
  C++17 strict build, CodeQL Analyze actions/python, CodeQL)
