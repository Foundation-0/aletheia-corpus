# Audit Flash Verdict V19 — Packing, Golden-Ratio, Gyroscopes & Fabrication

**Verdict: PASS (7/7). Defects found: 0.**

Blinded verification run from scratch in an SSD copy (since removed); source never modified.

| # | Check | Result | Key exact counts |
|---|---|---|---|
| 1 | Manifest & hygiene | PASS | sha256 34/34 OK in source AND copy, 0 failures, 35 files; 0 .lake/.html/__pycache__/.pyc/host paths/em-dashes/tracking IDs |
| 2 | Lean build & axioms | PASS | lake build rc=0 (47 jobs, 0 warnings); leanchecker --fresh rc=0; check.sh rc=0; 0 sorry/admit/axiom/native_decide/unsafe/partial/opaque; 706 theorems = 454 + 252; 58 axiom-free; 107 w/o Classical.choice; 4,794 constants; independent re-audit of 3,276 env theorems + 4,819 constants: only propext, Quot.sound, Classical.choice (25 flagged = documented _unsafe_rec/_impl compiler copies) |
| 3 | Python determinism | PASS | rc=0 in all 3 modes (-I -B, -I -O -B, -I -B -W error); byte-identical stdout sha256 4995f9aa…701c matching receipt.json; 0 bare asserts (AST); checker rc=0, 0 unexpected verdicts |
| 4 | Independent exact math | PASS | 91/91 zero-shared-code stdlib checks: Z[φ] norm/Cassini/units; golden floor q\|qφ−p\| ≥ 2−φ (q≤300, equality 2/1), 9/25 & 11/25 bounds, 577/408 < 9/25 and < 1/√8; Steinhaus gaps N=8 {3,5}, N=9 {4,1,4}, ratios φ/φ+1; lattice contacts/densities from Gram matrices (4/3, 32/27, D₄=24); bearing no-slip speeds, ring maxima exact; Euler/Poinsot bounds, Dzhanibekov saddle sign, Explorer-1 law, flip conservation (L²=25, 2T=5), friction −2k\|L×w\|², loss 20/3; corner counts [1,3,5,8,10,14,19,23], 4r²/49, jack unbuildable all 6 dirs, vault void enclosed + buildable, hybrid 38/44, channel rays, short-elbow witness exact |
| 5 | Claims & anchors | PASS | ~120 file:line anchors all exact (incl. 20 sound lines); 706/454/252, 58, 107, 4,794 confirmed; 74/104/53 certs, 77 tags, 20 kinds, 98 pairs (86 alone), 17 reasons, 2,000 mutants (150/1,850, sha f5d4c353…57e), 76,988 scans; Suite = 178 certs (74+104); lean_replay.txt identical to fresh run; N0/N1 novelty honest (no literature search, no new principle) |
| 6 | Writing gate | PASS | verify_apros_gate.py --dupes --strict: all 3 docs 0 failures, 0 warnings |
| 7 | Cross-refs & cleanup | PASS | 0 broken references; audit dir rm -rf confirmed absent; source re-verified: 34/34 OK, 35 files, untouched |

Note: 9 initial spot-check discrepancies were bugs in the auditor's own script
(sign convention, off-by-one, coefficient, multiset order, hardcoded guess);
after correction all 91 independent checks pass. No defect in the deliverable.
