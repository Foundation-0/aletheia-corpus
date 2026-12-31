# Flash fix receipt: Bell DI operator SOS curve bundle

Audit verdict PASS_WITH_FIXES (P0:0, P1:1, P2:4). All five findings fixed, bundle re-sealed, 9 clean filenames intact.

- P1-1: scanner rebuilt as an allowlist. math enters only via from math import isqrt/gcd/lcm/comb/perm/factorial (import math, star imports, and aliased or attribute math.* otherwise rejected); blocked names now cover eval, exec, compile, getattr, setattr, delattr, __import__, importlib, builtins, vars, globals, locals, float, complex, pow, from_float, decimal, numpy, scipy, sympy, statistics and reflective dunders (__dict__, __builtins__, __globals__, __class__, __float__ and kin); true division / blocked while floor division // stays exact; exponents checked in BinOp and AugAssign; float and complex literals and json.loads on literal strings blocked. 46 negative + 4 positive live controls prove blocked patterns fail.
- P2-1: crash_as_kill computed as crash_controls minus crash_classified from classified replay outcomes (was literal 0); certificate_rejections counted from outcomes (was 2*count); verify_bundle cross-checks the reported components.
- P2-2: TMPDIR, TEMP and TMP validated by pure path containment (unresolved normpath plus resolved) before any temp directory is created; gettempdir is never called, so no probe file can appear inside the root, even briefly.
- P2-3: 20 new semantic mutants cover cross-party, Eve, factor and matrix commutation, field parameters, Pythagorean relations, state norm, correlations, tilted value, Hardy projectors and Hardy success; 19 live guard controls cover symlinked root, symlinked parent component (all 4 entrypoints, os.lstat walk), symlinked certificate, TMPDIR/TEMP/TMP inside root (probe dir verified empty), CRLF manifest, CRLF source and a live AST violation, all built outside the root.
- P2-4: MANUSCRIPT.md cites Pironio et al. 2010, Masanes, Pironio and Acín 2011, Acín, Massar and Pironio 2012, Bamps and Pironio 2015, Navascués, Pironio and Acín 2008 and Hardy 1993 inline where used, names the Cauchy-Schwarz step, states the relation to the Bamps and Pironio decompositions, and closes with one sentence separating known results from the new rational identity.

Counts: 26 semantic pairs + 2 singles = 54 mutants, 14 certificate edits (28 rejections), 12 crash controls (12 classified, 0 counted as kills), 50 exactness controls, 19 guard controls.
3-mode stdout SHA-256 (all byte-identical): 81b20be099096e4830fa0165f240be4ace04a77dd36c84c3a74dbb7df87cabe4
sha256sum -c SHA256SUMS.txt: 8/8 OK
Read-only run (0444 files, 0555 dir): exit 0, same stdout digest, empty stderr
apros gate --dupes --strict on README.md and MANUSCRIPT.md: 0 failures, 0 warnings
__pycache__ and .pyc count: 0
