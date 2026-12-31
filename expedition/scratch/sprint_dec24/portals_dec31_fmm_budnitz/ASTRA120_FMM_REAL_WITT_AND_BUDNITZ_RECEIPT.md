# ASTRA120 | Exact replay receipt
[Report](astra120_fmm_real_witt_and_budnitz_audit/ASTRA120_FMM_REAL_WITT_AND_BUDNITZ_REPORT.md) · [Verifier](astra120_fmm_real_witt_and_budnitz_audit/verify_fmm_witt_budnitz.py)
- All 20 AlphaTensor F₂ points passed mod 2. The curated snapshot had no additional native Z2 files.
- 17 lift modulo 4 and 8 with verified integer signings. Three fail even unrestricted mod 4.
- ⟨4,4,4⟩ R47 fails with derivative rank 2117, defect 1979 and carry weight 396.
- ⟨4,4,5⟩ R63 and ⟨5,5,5⟩ R96 also fail. The inclusion-minimal detector sizes for R47, R63 and R96 are 272, 320 and 541.
- All three classic dyadic identities verified over ℤ. For ranks 702, 949, 1224 the clearing exponents are 8, 6, 3 and leading-sum valuations 4, 6, 1.
- All four main proofs pass. The missing A₄ labeling and unspecified rank-five extension were independently resolved. Lean provenance was not tested.
- Quadratic Walsh formula confirmed. The known cubic Patt rule is proper and diameter 4 is minimal.
- Binary correlation reproduced 76,944 cases and 48 negative linear terms. Intersection thresholds are 2q−3, 3, 1 in the stated regimes.
- All 37 nonabelian types through order 24 covered. First weak pair at 6, first strong binary motif at 12 in A₄.
- All 21,504 strong A₄ pairs lift freely mod 4. Exactly 1,728 fail sign lifting there and 12,288 admit integer signs.
- First free mod-4 obstruction among strong pairs at 24 in A₄ × C₂. Odd-kernel transport preserves it.
- Strong F₃ motifs begin at 6 with coefficients and 12 for subsets. A dihedral construction works for every odd prime.
- Python 3.14.8 stdlib, PYTHONDONTWRITEBYTECODE=1, PYCACHE=0, three successful exits and 0 B stderr each.
- Wall times in ms were 26285 (-I -B), 64641 (-I -O -B), 48707 (-I -B -W error).
- Identical 2965-byte stdout, SHA-256 `6f0325be84c1e6fc22e802ebdaa57f4e1f283eca1d42c32a81b63a6f1e49d151`.
