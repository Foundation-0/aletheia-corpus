# Polish receipt: robust AME purity gaps bundle

All four audit findings fixed, bundle re-sealed, 9 public filenames intact.

1. Scanner hardened (mutate_robust_ame.py): rejects eval, exec, getattr, __import__, importlib, operator and dunder methods; math members limited to isqrt, gcd, comb; attribute pow rejected; abs exponents limited to integer expressions. 12 new bypass controls, 34 total.

2. Certificate-stage crash separation (both engines): only intended input errors exit 3, every other exception exits 4. Added 6 stage crash controls and 12 stage rejection controls with exact messages.

3. Selection rule disclosed (MANUSCRIPT.md): rows follow t = 4*floor(n/4) for 12 <= n <= 25 with D in {2,3,4}; the table lists 28 of 32 strict contradictions and names the 4 omitted triples; "by at least" wording fixed.

4. Guard controls added (mutate_robust_ame.py): symlinked root, symlinked parent, TMPDIR inside the bundle, CRLF manifest, wrong digest (15 controls), plus one full-mode run per engine; verify_bundle.py pins the new suite counts.

Verification after re-seal:
- 3-mode check: exits 0/0/0, identical stdout SHA-256 d7eaf2c593ae1c931d9add4de3aa1fbb55e53392cc607f06b5da8cd8b2c1c5ad, empty stderr.
- sha256sum -c SHA256SUMS.txt: 8/8 OK.
- Read-only copy check: PASS (exit 0, same hash).
- apros gate --dupes --strict: 0 failures, 0 warnings.
- PYCACHE=0; zero host paths, zero em or en dashes, zero tracking IDs in the 9 files.
