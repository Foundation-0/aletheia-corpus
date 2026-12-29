# FIX_LUBELL_DELIVERABLE_RECEIPT
- `.lake/` deleted completely (120 build files removed); 0 `__pycache__`, 0 `.pyc`, 0 symlinks.
- `20/20` non-README core payload files byte-identical before/after; `verify/check_multicolour.py` also unchanged (`21/21` non-README files).
- All 5 README items fixed: positive k >= 1 and `Splits 0 F` uninhabited via `c : Sub n → Fin k`; exhaustive search scope k = 1..n-1 for n = 4, 5 plus higher-k witnesses; equality limits for k = n - 2, n >= 5 alongside classified n = 4, k = 2; standalone `pair_gap` scope and prior-art status with `anti_gap`; full prior-art credit including `LyLyTM/lubellposet-lab` and source Ramsey bound R_k = k + 2 for k >= 2.
- `apros --dupes --strict deliverable/README.md`: PASS, `0/0` (0 failures, 0 warnings), RC=0.
- Full-tree leak scan over all 23 remaining files: `0` hits for `/home/`, `/Users/`, `/tmp/`, `shahid`, `sprint_dec24`, `play2_open_frontier`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`.
- `sha256sum -c SHA256SUMS`: `22/22 OK`, RC=0; `0` stray files (23 files total = 22 payload + SHA256SUMS).
- New `SHA256SUMS` SHA-256: `dbb514791a4ff8451bf6af0fc8d23b0a8d8bbe06a29ebc87ffc25bef8f1908d8`.
