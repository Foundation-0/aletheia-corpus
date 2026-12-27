# QUANT222 REVIEW RECEIPT (wave8 orda response)

- PR: https://github.com/Moissanite-Labs/quant/pull/222 (commit 94cc130, studies/m1max-dory-23layer-ane-peel/)
- Comment posted: https://github.com/Moissanite-Labs/quant/pull/222#issuecomment-8107127553
- Automated-posting footer: omitted (PR body already carries it; once per thread)
- Env: Linux x86-64, CUDA_VISIBLE_DEVICES="", WEIGHTS=0, throwaway clone /tmp/verify_quant222 (deleted after use)
- SHA256SUMS: 14/14 OK via sha256sum -c
- 3x R4 verifier stdout SHA-256 (byte-identical across -I -B, -I -O -B, -I -B -W error; exit 0, zero stderr, 14/14 checks):
  d77dbbd48f8fba4bba3abee2532f12173509f37004b53a9121852596ec2826c8
- fault-test stdout SHA-256 (25/25 caught, identical in 3 modes): fa9f18400ab85ce73476b2917260ac1d96db4f2b49848dee9cd02af1eea62366
- r4.sh full stdout SHA-256: c75d01e482eb8398f4facb48a0da7cfd6185e59cef27e13704aa2eba4b9b9afb (matches PR body byte for byte)
- Independent zero-shared-code check (indep_check.py, stdlib Fraction/int only, not committed): 37/39 checks pass
- Issue 1: PR-body absolute energy ranges (44.44-54.24 -> 20.34-21.80 mJ/layer, PSVR 6.84-7.14 mJ) do not match committed receipts (medians 42.07-45.26 -> 18.32-19.39 mJ SoC, LUT4 PSVR 6.43-7.04 mJ); ratios 2.17x-2.47x / 2.03x-2.15x reproduce exactly
- Issue 2: 46/46 sweep and 787/787 re-derivation counts appear only in the PR body (separate cross-family run, raw weights not committed, WEIGHTS=0); not confirmable from receipts
- Hygiene scan, all 17 PR files: clean (zero host paths, secrets, internal IDs, bare asserts, CRLF, binaries)
- Hardware-only, not run on x86-64: live M1 Max ANE statuses (E1 23/23 +inf, E2 5 +inf / 2 -inf / 16 finite, E3 23/23 finite 5,352-10,888), measured RMSE, PHPC+PMVR/PSVR energy
- apros gate --dupes --strict: staged file 0 failure / 0 warning PASS; live read-back (comment 8107127553) 0 failure / 0 warning PASS
