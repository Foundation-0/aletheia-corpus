# Exact AME purity gap verification

- Proof and guide in `MANUSCRIPT.md`, `README.md`.
- Verification in `verify_robust_ame.py`, `independent_oracle.py`, `mutate_robust_ame.py`, `verify_bundle.py`.
- Data and file checks in `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`.

Both engines reproduced all 28 positive bounds, ranging from `1461/5671021969408` to `9/14752`.
For `(12,3,12)`, slack `-480` and positive interior mass `2046` give a lower bound of `80/248589`.
The rank-three projector has 12 terms of `-1/27` among 216 ordered pairs, giving the mean `-1/486`.

- All 32 source mutants in 16 pairs failed live mathematical checks. Both engines refused all 16 altered certificates, for 32 refusals.
- All 12 injected exceptions across six classes were classified as crashes. `crash_as_kill=0`. All 22 exactness controls passed.

- The isolated, optimized, and warnings-as-errors checks exited 0 with empty stderr and unchanged files.
- Shared stdout SHA-256 `93237c0a706f2baf1e01488169d25828653ff35052453882f2374bd5e85fbb2e`.

- The read-only copy passed with absolute and relative roots and was deleted. Root symlinks, temporary directories inside the root, unexpected entries, and CRLF files were refused.
- SHA-256 file check 8/8. Apros 0 failures and 0 warnings. `PYCACHE=0`. No host paths or internal identifiers in the nine bundle files.
