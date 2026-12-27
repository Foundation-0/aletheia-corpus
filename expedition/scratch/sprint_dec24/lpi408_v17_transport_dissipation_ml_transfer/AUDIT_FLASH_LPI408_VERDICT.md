VERDICT: PASS

Blinded independent audit of lpi408_v17 transport/dissipation ML-transfer deliverable.
Audited from an isolated copy (source deliverable untouched); 7/7 gates pass, 0 defects.

| # | Gate | Result | Exact counts |
|---|---|---|---|
| 1 | Manifest & artifact integrity | PASS | sha256sum -c: 54/54 OK (SHA256SUMS itself excluded); PREREGISTRATION.sha256 matches; 0 .html, 0 __pycache__, 0 /home/ in shipped files |
| 2 | Clean-room Lean build + axiom audit | PASS | lake build --wfail RC=0, 0 warnings/errors (47 jobs); check.sh all checks passed, output byte-identical to shipped lean_replay.txt; leanchecker --fresh exit 0; independent #print axioms sweep: 392/392 reports, RC=0, 0 sorry/admit/sorryAx/custom axioms; only propext, Classical.choice, Quot.sound; 20 new + 372 reused = 392 total; 2 axiom-free, 20 without Classical.choice (all match FINDINGS.md/lean_replay.txt) |
| 3 | Zero-shared-code statistical recomputation | PASS | replay.py, check_modes.py, verify_exact_oracle.py, test_oracle.py: RC=0 in all 3 modes (-I -B, -I -O -B, -I -B -W error), 0 stderr bytes, outputs byte-identical to archive; 0 bare asserts; own indep_check.py (stdlib only): 255/255 checks match — all 20 contrasts W/T/R, exact sign-test p, exact Holm p, domain totals 57/39/0, 17/34/13, 48/0/64, 48/0/0, grand 170/73/77; 48/48 variance drop; 23/24/1 mixing slower/tied/faster; mixing 1/2/13 with p=15/8192, Holm 45/4096; 15/16 2-swap optimality; 3-cycle savings in 1..7; -2 -> -1/2; 18/25; 9/5; -1/3 vs -2/3 and -7/9 both ways; oracle 1039 records / 11241 fields recomputed |
| 4 | Claim-to-evidence & anchor audit | PASS | All 46 Lean theorem names cited in prose exist in sources; every numerical claim in FINDINGS.md/REPORT/README recomputed from raw CSVs (0 mismatches, 0 swapped directions); all 20 preregistered expectations consistent with outcomes; provenance verified against v17 source: 616 = 372 + 244 theorems, 17 modules differ by import prefix only, all module/manifest/replay/findings hashes match |
| 5 | External prose & hygiene (apros) | PASS | verify_apros_gate.py --dupes --strict: 0 failures, 0 warnings on FINDINGS.md, REPORT, README; 0 tracking IDs (V1..V20, LPI-, SOP-, CS-, Track S, AUDIT-, WHY_PEEL), 0 em-dashes (U+2014), 0 /home/ paths in shipped files |
| 6 | Honest scope, novelty, boundaries | PASS | Negative/reversed results honestly reported: mixing reversals 13/16 (23/48 graphs slower despite 48/48 variance win), extragradient 0/16 on pure quadratic, concave implicit root raises energy -2 -> -1/2 (root is a maximum), below/orthogonal 16/16 losses, tree kernel lock (all ties), discrete step < 2 TUR bypass with domain caveat, 2-terminal reciprocity camouflage (-7/9 both ways, balanced 14/9 reproduces driven matrix), finite-problem scope and N0/N1 tags accurate |
| 7 | Cleanup & verdict | PASS | Isolated work directory removed; this verdict written |

Notes (non-defect observations):
- source_provenance.json findings_sha256 refers to the v17 source library's FINDINGS.md (hash verified against that file), not this deliverable's; semantics consistent with the file's source-provenance scope.
- Shipped lean_replay.txt is a genuine replay: a fresh check.sh run in the isolated copy reproduced it byte-for-byte (38125 bytes).
- Audit hygiene: TMPDIR pointed at the isolated SSD work dir throughout; python3 -I -B with PYTHONDONTWRITEBYTECODE=1; leanchecker never passed --help; no pkill/killall used.
