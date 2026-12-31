# Greedy metallic clock verification receipt

The nine files in the sealed proof and verification bundle are

- `README.md`, `MANUSCRIPT.md`
- `verify_eim1_smith.py`, `independent_oracle.py`, `mutate_eim1_smith.py`, `verify_bundle.py`
- `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`

- Each verifier checked 78 domain grids, 33,280 periodic states, 1,872 return triples, 144 Smith matrices, and four larger moduli by group counts.
- The primary ran 1,818 edge checks and 1,860 transient starts. The oracle ran 3,378 edge checks and 2,220 transient starts.

- Both rejected 34 of 34 paired `semantic_mutants` through failed mathematical checks and 15 of 15 `certificate_mutants` through certificate refusal.
- Each verifier reported six injected crashes as crashes, with `crash_as_kill=0`.

- `--write` sealed the bundle. `--check` passed under `-I -B`, `-I -O -B`, and `-I -B -W error` with byte-identical stdout, empty stderr, and identical file, mtime, and hash snapshots.
- Stdout SHA-256 `81f15bcc24c3ba2780e15651e7005a3b0b0caab93dfa2df07d82fbdc8db544a6`.

- Absolute and relative roots passed on a copy with `0444` files and a `0555` directory. Symlinked roots and an in-root `TMPDIR` were refused.
- The manifest verified all eight listed files. CRLF changes, unlisted files and directories, and dangling symlinks were refused.

- The AST scan rejected 14 inexact or unsafe source controls. The apros gate passed with 0 failures and 0 warnings. `PYCACHE=0`.
