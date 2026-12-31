# Fix receipt: octonionic Glennie mixing-slot bundle, R1 findings closed

All four P1 and seven P2 findings from the independent R1 audit are closed and the bundle is resealed.

- P1-1: README.md and MANUSCRIPT.md now carry a Scope and references section (Glennie 1966, Journal of Algebra 4; McCrimmon; Springer-Veldkamp; convention {X,Y}=2X circ Y), state the exact bundle scope, limit 4/27 to this 14-parameter family, and note the classical specialness reason for G8 vanishing on quaternionic H. No page numbers invented.
- P1-2: temporary_guard validates TMPDIR/TEMP/TMP purely (lexical + resolved containment + unresolved-component lstat walk, no probe file ever); fallbacks and cwd checked only when reachable. Live controls: tmpdir/temp/tmp inside root, a read-only root with TMPDIR inside it, and a before/after listing check proving no file is left inside root.
- P1-3: AST scanner hardened with per-module member allowlists, module-alias tracking, forbidden conversion/division dunders, float_info/from_float, round/pow/Decimal, nonnegative-integer-constant exponents only, and mandatory rejecting parse_float/parse_constant hooks on every json.load(s). 24 live AST negative controls, one per closed bypass, all rejected.
- P1-4: all receipt counts are computed live inside the loops (3654 polarizations counted in both engines; the oracle now runs the polarised Jordan check itself; 144/920/8/27/6/3/5 counted from computed data). Witnesses described honestly as verified input witnesses.
- P2-1: classify-first tallying; crash_as_kill counted from outcomes and asserted zero; a live detector probe (injected MathFailure) proves misclassification is counted and that the suite fails on crash_as_kill != 0.
- P2-2: all 6 exception classes injected at both math and certificate stages: 24 crash controls, 12 certificate-stage, crash_as_kill=0.
- P2-3: GUARD REJECT exit 4 vs ENGINE REJECT exit 5 (relays the engine's own MATH/CERTIFICATE/CRASH label and timeouts); verified live both ways.
- P2-4: each entrypoint runs the guard next to itself and passes the audited root as data; verify_bundle's children run with --guard-skip after the parent guarded. Verified live with a tampered root.
- P2-5: 6 new paired mutants (polarised Jordan, Moufang, alternativity, triple product, SOS square coefficient, slice correction); 21 pairs / 42 mutants, all killed with the expected MATH REJECT claim asserted.
- P2-6: both engines now verify exact polynomial decompositions reducing each summand's nonnegativity on the slice to sums of squares plus slice equations; README/manuscript state precisely what remains prose.
- P2-7: mixing slot, unit slice, Q, H defined; cubic deficit renamed Delta(v) (D keeps only the A circ B meaning); polarisation variables renamed X,Y,Z (u keeps only the 4c^2d^2 meaning).

Final counts: 42/42 semantic kills, 24 certificate rejections, 24 crash controls (crash_as_kill=0), 160 guard rejections (40 cases x 4 entrypoints), 1 crash detector probe.

Reseal: 3 modes (plain, -O, -W error) exit 0, empty stderr, byte-identical stdout SHA-256 8a8f24b6530c9d05fd254ee4f75b290de167de0726071061b98d2e973a7d7758 (matches BUNDLE_RECEIPT.json). Read-only 0444/0555 copy in /dev/shm: same stdout SHA-256, empty stderr. SHA256SUMS 8/8 OK, LF-only. Prose gate: 0 failures, 0 warnings on README.md and MANUSCRIPT.md. PYCACHE=0. Exactly 9 files; zero host paths, internal IDs, or vendor names.
