# Flash polish receipt: physics0 quantum magnetism tightenings

All 11 P2 findings from the R1 audit are confirmed fixed in the sealed bundle; SHA256SUMS was already 8/8 OK, so no `--write` re-run was needed.

1. Kill typing: group-law check added to the oracle; digest mismatches raise their own exception; expected (status, reason) pinned per mutant per engine.
2. Soundness coverage: mutants now delete the upper tail, the rounding error charge (slack and tail), the Schur shift and the character sign; 3 input mutants and a results.patch certificate case added.
3. Patch control: unmodified witnesses, patch, magnets and kitaev controls run before the mutation suite.
4. Crash controls: 6 sites x 6 exceptions = 36, covering the kitaev, witness, patch and magnet entries, the indefinite-matrix controls and the JSON decoder.
5. Shared code: `integer_power` and `input_types` now differ between the engines (bit-string vs binary loop; iterative vs recursive).
6. Symlinks: lstat guards in all four entrypoints plus a `--write` inventory guard.
7. TMPDIR/TEMP/TMP must be absolute and outside the bundle.
8. Exactness scanner: INEXACT extended (vars, __float__, getattr and kin) with negative tests.
9. Thresholds raised to 38 semantic, 14 certificate, 3 input, 36 crash.
10. Provenance labels removed from MANUSCRIPT.md and README.md.
11. Scope: rounding fraction labelled as a test case; Kitaev conditionality stated in the abstract and README.

Verification: all 3 modes (-I -B, -I -O -B, -I -B -W error) exit 0 with empty stderr and identical stdout SHA-256 6f0dccfd4471a214fac967a80cb977c1f665b388ea107d2368ddaf54c7cac630.
Manifest `sha256sum -c`: 8/8 OK. Read-only 0444/0555 copy: `--check` exit 0, same digest, empty stderr.
apros gate `--dupes --strict` on README.md and MANUSCRIPT.md: 0 failures, 0 warnings. PYCACHE=0. Zero /home/ paths and tracking IDs across all 9 files.
Mutants: 38 semantic, 14 certificate, 3 input, 36 crash controls; crash_as_kill 0.
