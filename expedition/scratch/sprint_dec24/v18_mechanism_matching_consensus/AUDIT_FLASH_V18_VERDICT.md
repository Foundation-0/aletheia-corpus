# Independent Blinded Verification Audit — V18 Mechanism/Matching/Consensus

VERDICT: PASS

Audit performed on an isolated copy at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v18`
(source `deliverable/` never modified; re-verified intact afterwards, manifest RC=0).
All seven gates executed independently; zero defects found.

| # | Gate | Result | Key evidence (exact counts) |
|---|---|---|---|
| 1 | Manifest & artifact integrity | PASS | `sha256sum -c SHA256SUMS`: 35/35 OK, RC=0; 36 files total (35 + SHA256SUMS); 0 `.html`, 0 `__pycache__`, 0 `/home/` paths, 0 em-dashes (U+2014), 0 tracking IDs in shipped files |
| 2 | Clean-room Lean build, leanchecker, axiom audit | PASS | `lake build --wfail` RC=0, 0 warnings/errors (49 jobs); `check.sh` full replay RC=0 ("all checks passed"), byte-identical to shipped `lean_replay.txt`; `leanchecker --fresh` ok; independent `#print axioms` audit: 560 named theorems, 9 axiom-free, 0 sorry/admit/sorryAx/custom axioms (only propext, Classical.choice, Quot.sound); verdict theorems 62 accepted / 103 rejected / 60 refused = 225; 1200/1200 mutant verdicts kernel-confirmed |
| 3 | Zero-shared-code recomputation (R4 parity) | PASS | Both Python scripts RC=0 in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`), 0 stderr bytes, identical stdout hashes matching `receipt.json` (checker `126d78…`, harness `23f9b0…`); regenerated `receipt.json` byte-identical to shipped; 0 bare `assert` in production scripts; own `indep_check.py` (stdlib only): 34/34 checks pass — trade deficit 1/6, rebate gain 1/2, Clarke revenue 5→0, two losers 2→6 both gain, small auction {1,3}v{2,4} Works verified, larger auction {0,2,4}v{1,3,5} coefficient-cancellation with constant sum −1, n=5/f=1/q=3 double-vote witness vs `2q>n+f`, all certificate/receipt counts |
| 4 | Claim-to-evidence & line-anchor audit | PASS | 93 `file:line` anchors extracted from FINDINGS.md/REPORT/README: all resolve to the cited theorem at the exact line; all 63 cited theorem names declared; 21/21 numerical claims in report match `receipt.json` scans; FINDINGS counts (560/9/225, 62/103/60, 1200, 377,585) match `lean_replay.txt` and direct recount |
| 5 | External prose & hygiene (apros) | PASS | `verify_apros_gate.py --dupes --strict`: 0 failures, 0 warnings on all three markdown files; hygiene re-scan: 0 tracking IDs, 0 em-dashes, 0 `/home/` paths in shipped files (only self-generated `.lake/` build artifacts contain binary/path coincidences; not shipped, excluded from manifest) |
| 6 | Honest scope, novelty, limits | PASS | N0/N1 tags present and self-disclaiming ("No literature search stands behind the N1 tag"); all four required limits explicit: one-to-one matching, deterministic synchronous rounds, signatures not modeled, Python checker tested-not-verified |
| 7 | Cleanup & verdict | PASS | Work directory removed after this file was written; source tree verified unmodified |

Notes: (a) The 560-theorem count is of source-declared theorems; the environment
contains 2065 theorem constants including compiler-generated ones — all 2065 were
axiom-audited with 0 violations. (b) `check.sh` exit status inferred from
`set -euo pipefail` plus final "all checks passed" line and zero FAILED lines;
its output was byte-identical to the shipped `lean_replay.txt` modulo
hashes/timings. (c) No defects to report.
