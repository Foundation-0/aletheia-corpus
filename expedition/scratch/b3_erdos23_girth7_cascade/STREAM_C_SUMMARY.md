# Stream C Summary (Erdos #23 odd-girth-7 cascade)

Deliverables written in this directory:
1. ERDOS23_SESSION_TIMELINE.md: 9-stage T^0 table, turns, models, referee findings.
2. ERDOS23_DEPENDENCY_MAP.md: SHA-256 table (commit 1b0c483), Rule #5 nodes, Rule #4 boundary.
3. ERDOS23_PALOMAR_SPEC.md: yaml, comparator, catalog entry, verbatim Lean signatures, repro.

Key facts:
- Parsed 9 logs: 5 Claude (4 Opus 5.6, 1 Sonnet 5.5, CLI 2.1.354), 3 codex Astra, all in 2026-12-21T23:42Z to 12-22T01:26Z.
- Astra logs have no in-log timestamps; only file mtimes are available.
- Theorems A, A-sharpness, B are kernel-checked Pure-Init Lean 4 (4.36.0 and 4.37.1).
- Order-6 SDP obstruction is exact Python plus written proof only.
- Theorem A is k = 3 of FS Conj 14.12; Erdos #23 (k = 2) is still open.

Caveats (not resolved here):
- Audit2 verdict FAIL for report text: two P1 errors (section 6 lines 145 to 147) remain unfixed.
- Per-error Lean build messages were not extracted; only counts per stage.
- PINGPONG_R1_PEER1.md was not re-read; EGS 1992 full text never obtained.
- Palomar yaml/catalog are drafts modelled on the template; the lean_file path and upstream/date fields need registry confirmation.
