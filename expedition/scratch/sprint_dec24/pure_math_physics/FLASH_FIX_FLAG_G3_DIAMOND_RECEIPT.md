# Flash Fix Receipt — flag_algebras_g3_diamond_stability

Date: 2025-12-31. Scope: P1-1, P2-1..P2-4 from AUDIT_OPUS102_FLAG_G3_DIAMOND_R1_VERDICT.md.
State on inspection: all 5 findings already cleanly fixed in the sealed bundle (10:23 run);
sha256sum -c SHA256SUMS.txt passed 8/8 OK, so --write was NOT re-run.

## Confirmed fixes
- P1-1: scanner bans eval/exec/compile/getattr/__import__/globals/__builtins__ (loader
  exec(compile(...,'exec')) exempted), allowlists math.<attr> via MATH_EXACT, requires exact
  parse_float/parse_constant on json.loads, with negative controls for every audit case.
- P2-1: tautological WITNESSES literal check deleted; "missing witness declaration" mutant now
  dies on "minimizer census" / "full minimizer enumeration" (live exhaustive census).
- P2-2: every certificate tamper now demands an exact per-engine rejection reason, plus a
  re-serialized clean-certificate round-trip control that must be accepted by both engines.
- P2-3: new "zero pivot live cross term" tamper reaches "PSD live zero pivot" /
  "zero pivot with nonzero cross term" in both engines.
- P2-4: README.md and MANUSCRIPT.md cite *Exact flag certificates for small tournaments*
  (research record, 30 December 2026) with certificate SHA-256 4346c0b2...29757e3.

## Final verification (all inside the bundle)
- sha256sum -c SHA256SUMS.txt: 8/8 OK (before and after all runs).
- 3 modes (plain, -O, -W error): all exit 0, empty stderr, byte-identical stdout.
- 3-mode + read-only stdout SHA-256: 95c18b0ae0d3252ae5d4b41372c5f1ce18b4a68f990c3f92a77dfd79426fd100
- Read-only tree (0444 files / 0555 dir): exit 0, identical digest, empty stderr. PASS.
- apros gate --dupes --strict README.md MANUSCRIPT.md: 0 failures, 0 warnings.
- __pycache__/*.pyc count: 0. /home/ paths: 0. Internal tracking IDs: 0.
- /dev/shm/flag_m* and /dev/shm/flag_ro_test cleaned up.
