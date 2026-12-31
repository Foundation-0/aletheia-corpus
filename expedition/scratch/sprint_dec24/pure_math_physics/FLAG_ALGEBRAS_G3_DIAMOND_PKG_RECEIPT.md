# Verification receipt for quantitative diamond stability

- The nine files are README.md, MANUSCRIPT.md, verify_flag_diamond.py, independent_oracle.py, mutate_flag_diamond.py, verify_bundle.py, CERTIFICATES.json, BUNDLE_RECEIPT.json, and SHA256SUMS.txt.

- Each engine checked 456 canonical tournaments, 5,040 relabelings per tournament, all 2,097,152 labelled words, and 16 positive semidefinite matrices.

- The fixed-matrix minimum is $66534694309/829440000000>2/25$. The sole minimizing mask is $34961$, with four diamonds and normalized slack $66534694309/7257600000000$.

- The conditional contrast yields $\frac{144}{1000n}\sum_v(p_v-1/2)^4$. The upper bound is $7/64+O(n^{-1})$ with a uniform error.

- Full checks took 37,440 ms isolated, 30,154 ms optimized, and 30,448 ms with warnings treated as errors, on Python 3.14.8.

- The engines rejected 32 source mutants by live mathematical checks and rejected all 13 certificate variants in both engines. All 12 crash controls were detected, with zero counted as kills. The exactness scanner rejected all 20 inexact or disallowed controls.

- All three modes exited zero with empty stderr and unchanged files. Their stdout SHA-256 was `4dd6570ec31ce47634be7b994a4099e93a014cea1ed261e5fc31e065cea72281`.

- The read-only copy passed with absolute and relative roots and was removed. All 26 boundary cases were refused.

- The manifest verified 8/8 entries. The prose gate reported 0 failures and 0 warnings. PYCACHE=0. The nine files passed the path and tracking identifier scan.
