# Spherical-code verification receipt

Nine files in [the bundle](quotient_lp_spherical_tightenings/README.md). `README.md`, `MANUSCRIPT.md`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`, `verify_spherical_tightenings.py`, `independent_oracle.py`, `mutate_spherical_tightenings.py`, and `verify_bundle.py`.

Both verifiers confirmed 11 strict real LP separations over all degrees and replayed all 11 companion three-point certificates. Every LP witness gained more than `1/250` over its certified integer floor lower bound.

Dimension 5 at `s = 12/25` has at most 15 neighbors at radial square at least `3/16` on the positive side. The two verifiers checked equality at the projection boundary.

13 paired source mutations gave 26 live algebraic rejections. Both verifiers rejected each of 12 certificate edits. All 12 crash controls ran and `crash_as_kill = 0`.

Four scripts passed the exact arithmetic scan and 18 scanner controls. Sixteen filesystem and digest controls passed. A rehashed false receipt was rejected after mathematical replay.

The seal regenerated successfully. Isolated, optimized, and warnings-as-errors check modes exited 0 with empty stderr and unchanged files.

All three modes produced 317 bytes with stdout SHA-256 `f9c871172c5a73d93272a2261c45d8c9354add439b0f4b4475c9582089786fba`.

The `/dev/shm` copy passed with files at `0444` and its directory at `0555`. Stdout matched and the copy was removed.

SHA-256 8/8. Prose gate 0 failures and 0 warnings. Leak scan 9/9 clean. `PYCACHE=0`.
