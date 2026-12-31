# Fix receipt: binary matroid circuit splitting bundle, R1 findings closed

All 13 findings (P1-1..P1-6, P2-1..P2-7) closed; bundle resealed and re-verified.

- P1-1: scanner rejects ast.Pow (shipped `**` replaced by shifts), all `pow` (modular inverse is now an exact Euclidean loop), and chained module attributes via nested allowlists (os.path, os.environ, sys.stdout, sys.flags); 7 new live negative controls, 76 AST controls total.
- P1-2: math-stage SyntaxError control injects `raise SyntaxError("control")` inside probes() and confirms the traceback reached probes.
- P1-3: crash controls loop all 6 exception classes x 2 engines x 2 stages = 24 (12 math + 12 certificate), each confirming stage entry; crash_as_kill=0.
- P1-4: TIMEOUT label with exit code 25 in verifier and mutator; margins raised (probe 30s, engines 240s, suite 600s, RO child 900s); timed-out children killed and reaped.
- P1-5: internal label deny-list removed from public verify_bundle.py; only generic hygiene remains (host home paths including /Users/ and drive letters, non-ASCII dashes, spaced double hyphens).
- P1-6: four mismatched pairs realigned to the same conceptual fault in both engines (stored basis vector, complete term enumeration, finite-field coefficient sign, geometric extension count); 48/48 killed, 0 survivors, 0 crashes.
- P2-1/P2-2: F3/F7 contrasts computed directly over F_q (flats, kernel, filtration all enumerated; no hardcoded s or b); positive_unshifted_bound removed; certificate records split_step showing the recombined piece independent over F3/F7; manuscript field-contrast section rewritten.
- P2-3: Whitney 1935, Tutte's binary-matroid characterization, and Oxley's Matroid Theory referenced in README and MANUSCRIPT.
- P2-4: new live controls: -O/-OO stdout parity for both engines (6), read-only 0444/0555 copy re-check with stdout comparison, root no-write signature.
- P2-5: python_cache_entries measured live (rglob count), no longer a literal.
- P2-6: crash accounting self-check proves crash_as_kill can report nonzero (wrong_classifier_count=1) and the suite fails closed (suite_rejected=true).
- P2-7: primary verifier and independent oracle defined on first use in README and MANUSCRIPT.

Counts: semantic 48/48 kills; certificates 34 rejections in 17 paired cases, 4 acceptances; crash controls 24, crash_as_kill=0; guards 36 path, 9 manifest, 80 AST negative, 6 optimization.

Verification: modes -I -B, -I -O -B, -I -B -W error all exit 0 with empty stderr and byte-identical stdout SHA-256 a26f4445ac209617fadb558ccf94df19602e1e088961d2cf2a8f4ff2b7c08a86; a fresh 0444/0555 read-only copy produced the same stdout SHA-256 and empty stderr, then was deleted; SHA256SUMS 8/8 OK, LF-only; apros gate 0 failures / 0 warnings on README.md and MANUSCRIPT.md; PYCACHE=0; exactly 9 public files; no host paths, internal IDs, or vendor names in any bundle file.
