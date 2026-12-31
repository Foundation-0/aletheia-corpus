# SOL48 Metallic Clocks Receipt

Bundle: `metallic_clocks_norm_plus_one_higher_degree_and_witt_carry/` (9 files, 8 manifest entries, PYCACHE=0)

P1-1 closed: periodic-states table (19,571 rows) regenerated from scratch by both verifiers, SHA-256 pinned in CERTIFICATES.json. Zero external TSV dependency.
P2-1 closed: Rouché inequality given one-line unimodality proof via `f(r)=r^k(2-r)` in MANUSCRIPT.md section 3.1.
P2-2 closed: pruning sizes stated as "26,16,10,8, stable at 8" in MANUSCRIPT.md section 3.2, matching code `[26,16,10,8]`.
P2-3 closed: runtime metadata confirmed by execution across 4 modes with byte-identical stdout.

CERTIFICATES.json: `4eeb1fb21a1df473f45f697387ab3a0bd2c4974801e100e7d634dabc9b74683a`
Periodic states: `9f01cf227fb0c7dba0f471d32bc3e5234f2c0f0d25bdc9bc0a2efa261c8351a1`
Bundle stdout (4 modes identical): `c68624fe5fb45137f133bf3f79b8f974535d6f75007600ea74a6611429fbb93a`
verify_metallic_clocks.py: `85ae17cb8c8e7585e0ac33a5cf587d06bf647f9a370bafc0e48586f3acc8357a`
independent_oracle.py: `8b99f357c0515eeb603b79f21705d70a4ce4dea42fcea620dd715b803d0266ad`

Mutants: 14 semantic, 28 baselines (14x2 modes), 28/28 caught. crash_as_kill=0, wrong_scorer=14, crash_controls=14. Tampers: 2 cert + 2 manifest. Path guards: 4 symlink + 12 temp. Timeouts: 1, group_pids_dead=3, sigterm_ignored_dead=1.

Gates: apros 0/0, leak clean, sha256 8/8 OK, verify_bundle 4/4 modes exit 0 with 0 stderr and identical stdout.
