# CHSH guessing certificate verification

- Proof and data files are `README.md`, `MANUSCRIPT.md` and `CERTIFICATES.json`.
- Replay files are `verify_bell_sos.py`, `independent_oracle.py`, `mutate_bell_sos.py` and `verify_bundle.py`.
- Seal files are `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt`.

- Both engines verified $(1+u)^2-R^2=X^2(1-u)^2+(1-X^2)(Y-u)^2$, $[X,Y]=0$ and $1-X^2=Z^\dagger Z$.
- The two-qubit construction proves equality on the entire curve. Both engines checked nine exact witnesses and the three Hardy zero projectors.

- All 34 source mutations were rejected by live mathematics across 17 pairs. Both engines rejected all 14 certificate edits.
- All 12 crash controls were classified as crashes. Zero counted as mathematical rejections. All 27 exactness controls passed.

- The `-I -B`, `-I -O -B` and `-I -B -W error` checks exited zero with identical stdout, empty stderr and unchanged files.
- Stdout SHA-256 is `24db8ea3d5d27267ae956a1c6a0dde19462ea706b503ad466116370694ac3e35`.
- Both absolute and relative root checks passed on the read-only copy, which was removed. All 27 filesystem and receipt tampering probes were rejected.

- SHA-256 checks passed 8/8. The prose gate passed with 0 failures and 0 warnings. `PYCACHE=0`. The nine public files passed the path and tracking identifier scan.
