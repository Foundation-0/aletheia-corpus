# Blinded Independent Verification Audit - Verdict

Deliverable: `v20_control_stability_waterbed/deliverable`. All verification ran
from scratch inside a SSD copy; the source tree was never modified.

## Verdict: PASS (7/7 checks)

| # | Check | Result | Exact counts |
|---|---|---|---|
| 1 | Manifest & hygiene | PASS | `sha256sum -c` 46/46 OK in source and copy, 0 failures, 47 files; 0 `.lake`/`.html`/`__pycache__`/`.pyc`; 0 `/home/` paths; 0 em-dashes (U+2014); 0 tracking IDs |
| 2 | Lean build & axioms | PASS | `lake build --wfail` rc=0 (71 jobs, 0 warnings); `leanchecker --fresh` rc=0; `check.sh` rc=0 ("all checks passed"); 0 forbidden words in 34 modules; 796 theorems = 516 theory + 280 verdict; 18 axiom-free; only `propext`, `Classical.choice`, `Quot.sound` (independently re-audited: 796/18/0 bad; all 2814 env thmInfo constants also clean) |
| 3 | Python determinism | PASS | 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) all rc=0, byte-identical; stdout sha256 matches sealed receipt (`bd1bc575...` checker, `a14ca1c0...` summary); 0 bare `assert` (AST); 87/87 accepted, 132/132 rejected, 65/65 refused |
| 4 | Independent exact math | PASS | 76/76 zero-shared-code stdlib `Fraction` spot-checks across all 4 pillars: Kalman duality, hidden-mode cancellation `(1/2)^k` vs `2^k`, least energy 2 and 1/10; Schur-Cohn/Hurwitz/Cayley/Euler (limit 2/5), switching paradox `9/4`, dwell 4-safe/3-unsafe; waterbed `[0,2,4,2]` mean 2, sharp bound 4/3, Parseval; zeros `1,-4,2` and `1,-4/5,1/100`; delay conditions match an independently validated Jury test on 936 pairs, 144/233 stable vs 89/144 not; passivity energy `(1/4)^k` at gain product 9,000,000; saturation 4-cycle exact |
| 5 | Claims & anchors | PASS | 152/152 `file:line` anchors resolve to the named theorem; 22 kinds, 63 fault tags, 87/132/65 certificates, 6331 scan checks, 1200 random changes (258/715/227) all match artifacts; N0/N1 novelty accounting present and honestly scoped |
| 6 | External writing gate | PASS | `verify_apros_gate.py --dupes --strict`: 0 failures, 0 warnings on README.md, FINDINGS.md, report |
| 7 | Cross-refs & cleanup | PASS | 0 broken links/refs in all 3 docs; audit dir removed (`chmod -R u+w` + `rm -rf`), confirmed absent; source re-verified 46/46 OK, 47 files, untouched |

Defects found: 0.

Observation (not a defect): report line 238 cites a development-time mutation
exercise ("101 planted, 96 noticed") that has no reproducible artifact in the
package; it is framed as a historical note, and every artifact-backed claim
was independently reproduced.

Cleanup: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v20` removed and confirmed
absent; source deliverable re-confirmed untouched (`sha256sum -c` 46/46 OK).
