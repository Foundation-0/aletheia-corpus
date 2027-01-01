# Shipment receipt

- Repository: `Moissanite-Labs/kernels`
- Branch: `studies/nonerasing-ski-reversible-graph-conservation`
- Commit: `596d3d4850c4baabe820d617a253d5714e99bcdd`

- PR: https://github.com/Moissanite-Labs/kernels/pull/121
- Files: 8 shipped with strict `NO_FORCED_LINK` preserved.
- Verifiers: 6/6 runs passed with RC=0, byte-identical stdout per script, 0 B stderr and `PYCACHE=0`.

- Stdout: primary 775 B and independent 655 B; recorded SHA-256 values match.
- Manifest: `sha256sum -c SHA256SUMS.txt` passed 7/7 entries.
- Prose gate: 0 failures and 0 warnings locally and on the live PR body.

- Leak scan: 0 hits locally and on the live PR body.
- Live PR: body matched the gated local body byte-for-byte; remote head matched the tested commit.
- Cleanup: temporary clone, PR body and verification captures removed.
