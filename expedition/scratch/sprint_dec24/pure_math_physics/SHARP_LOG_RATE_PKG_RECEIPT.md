# Sharp logarithmic rate verification receipt

The nine-file bundle contains `README.md`, `MANUSCRIPT.md`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, and `SHA256SUMS.txt`.

The four programs are `verify_sharp_log_rate.py`, `independent_oracle.py`, `mutate_sharp_log_rate.py`, and `verify_bundle.py`.

- Exact checks passed in the primary verifier (8,521) and independent oracle (9,583).
- Both verifiers refused all 35 `semantic_mutants` and all 14 `certificate_mutants`.
- Six exception controls ran in both verifiers (12 crashes). `crash_as_kill=0`.

- `--write` and all three `--check` modes exited 0. Checks under `-I -B`, `-I -O -B`, and `-I -B -W error` had identical stdout, empty stderr, and unchanged file inventory, mtimes, and hashes.
- Stdout SHA-256 in all three modes was `aca0a876c1259c04fd9cfefb7431cdf9ba27444427612f53383eda7456ae3a5f`.

- The `0444` files and `0555` directory passed read-only verification. A relative `--root` passed and a symlinked `--root` was refused.

- CRLF edits, unlisted files and directories, dangling symlinks, and an in-tree `TMPDIR` were refused. The AST scan refused all 11 inexact arithmetic probes.
- The strict apros gate reported 0 failures and 0 warnings. All eight manifest entries passed `sha256sum -c SHA256SUMS.txt`. `PYCACHE=0`.
