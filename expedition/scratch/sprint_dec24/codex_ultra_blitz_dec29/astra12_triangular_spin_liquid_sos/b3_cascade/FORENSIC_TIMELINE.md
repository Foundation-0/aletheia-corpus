# Forensic Timeline

## Triangular J1-J2 Heisenberg 2D exact lower bounds

### Certificate construction

The certificate uses integer Cholesky factorisation over 32 binary factor files, one per
spin sector per coupling value (g = 0, 1/16, 1/8, 3/16). Each file stores the columns of
an upper triangular integer matrix U. The witness is W = 2^-k U U^t read in reverse
coordinate order.

All arithmetic is exact rational.

### Verification chain

`verify_handoff.py` replays a compact 7-spin integer SOS handoff standalone. Three
interpreter modes produce byte-identical stdout (SHA-256 `a0c80c44...`) with zero
stderr bytes.

`verify_triangular_exact.py` replays the full 318 MB certificate from the Hugging
Face dataset. Three modes produce byte-identical stdout (SHA-256 `b4eeb742...`).

`mutations.py` applies 51 adversarial corruptions. All 51 rejected.

`test_exact.py` runs static and dimensional cross-checks. 16,092 signed packed lanes
match scalar dot products. Periodic embeddings L = 4 through 14 verified.

`check_ceilings.py` computes exact ceiling values at three trial points, confirming
the bounds are not reachable by the auxiliary comparison.

### Ship sequence

Certificate frozen and uploaded to Hugging Face dataset
`ahrazzle/triangular-j1j2-heisenberg-2d-exact-cert` at commit `ff96b218...`.

Lightweight study directory (352 KB, zero `.bin` files) assembled.

Three-mode R4 parity replay confirmed byte-identical output.

SHA256SUMS generated over all 17 tracked files. `sha256sum -c` passes.

Prose gate (`--dupes --strict`) returns 0 failures, 0 warnings on README.

Branch pushed to `Foundation-0/physics0`. PR #37 opened.

Live PR body re-fetched and re-gated: 0 failures.

Fresh clone verified: SHA256SUMS pass, `verify_handoff.py` passes, git status clean.

Both staging directories deleted.