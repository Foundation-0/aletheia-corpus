# WITT CARRY 16-28 PKG RECEIPT
Package: binary_and_ternary_witt_carry_thresholds. Date: 2026-12-31.
Seal: `verify_bundle.py --seal` exit 0, wall 276.642 s, no fixes needed.

## Theorem highlights (exact int/Fraction arithmetic, zero floats)
1. Binary unrestricted: 16 <= L_2^* <= 28 (lengths 16-27 open).
2. Binary, both factor spans dim <= 4: zero carry at every length and third dimension.
3. Binary five-cube, simultaneous order-five action: exact minimum 36 (invariant lists and detectors).
4. Ternary unrestricted: 12 <= L_3^* <= 32 (lengths 12-31 open).
5. Ternary plane-diagonal detectors: exact minimum 32.
Census: 537,555 binary + 130,899 earlier + 81,368 ternary systems pass.

## Seal, integrity, controls
sha256sum -c: 8/8 OK. Files: 9. PYCACHE=0. apros --dupes --strict: 0/0.
Cert SHA-256: 053da839fd50ead852a97904fbed11e56180509e2577bc0166d10aa93711c4d9.
Zero /home/ paths; zero internal IDs or model/vendor names.
Mutation counts: semantic_baselines=14 semantic_mutants=14 crash_as_kill=0
crash_controls=1 wrong_scorer_crash_as_kill=1 certificate_tampers=3
manifest_tampers=2 symlink_rejections=4 temp_rejections=12
timeouts=1 sleeper_pids_dead=2 group_pids_dead=3

## 4-mode replay parity (all exit 0, 0 B stderr)
Shared stdout SHA-256 (639 B, byte-identical across all 4):
dbb298d37cc159b44ea48761797b7ddac12d7a9374230c77bbaeda7b91a9ccb2
Wall: -I -B 154.539 s | -I -O -B 137.012 s | -I -B -W error 144.839 s |
read-only /dev/shm copy (0444/0555) 144.533 s, removed after check.
