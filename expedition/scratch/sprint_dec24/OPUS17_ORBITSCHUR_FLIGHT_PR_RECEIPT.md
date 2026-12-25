# OrbitSchur-Flight PR receipt

- [aska-physical/works PR #50](https://github.com/aska-physical/works/pull/50), `feat/orbitschur-flight` into `main`.
- Head `28ed62e28d5cb2de662d79121157a239fd7fbd7a` matched locally, on the remote branch and in the PR.
- CI reported no checks or workflow runs during the 120-second wait.

- `SHA256SUMS` passed strict verification for 24/24 files. Manifest SHA-256 `affcae4432305c9d28ccc763a17d21d233d038ceb02a8c840bb1817eae0b60d7`.

- CPU-only verification passed 29,228/29,228 checks in each of `-I -B`, `-I -O -B` and `-I -B -W error`. Zero bare asserts across 13 Python files.
- Four deterministic JSON files matched byte for byte in each run. The recorded timing snapshot passed its checksum.

- C99 compiled with warnings treated as errors. The source archive passed all 24 checksums and the installed wheel passed the C99/Python smoke test. Packaging explicitly includes the checksummed dotfile and C99 source.

- `apros` exit 0 for the README, commit message, PR title and PR body before publishing. Live title and body matched exactly. Live readback exit 0. All runs had zero errors and warnings.

## Recorded benchmark highlights

- Attitude over 100,000 steps had bit-identical C99 and Python results and a final pointing error of 2.37e-10 arcseconds. The C99 kernel took 15.72 ns per step on prepared buffers, 85.9 times faster than Python.

- Correlated fusion gave normalised squared errors of 0.995 and 1.004 against 1.372 and 1.271 for the diagonal model. Moderate-scenario decision gains were small. The 24-row station blackout update took 13.31 µs against 299.1 µs for the dense rebuild.

- For the order-64 recovery table with an eight-event window, three protected symbols were necessary and the three-symbol code had zero collisions.
