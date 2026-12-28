# NANO SHIP RECEIPT: cloud10_golomb_h9_13_le_134

Date (UTC): 2026-12-27T20:56:51Z

## Source deliverable
- Path: scratch/sprint_dec24/astra_blitz_dec27/cloud10_golomb_h9_13_le_134/deliverable/
- Integrity before and after ship: sha256sum -c SHA256SUMS = 10/10 OK (source untouched, read-only)
- Forbidden scan: zero .lake/, __pycache__, .pyc, .o, .html; zero host paths; zero internal IDs; zero em dashes

## Target
- Repo: Foundation-0/math0; branch study/disjoint-golomb-rulers-h9-13 from main
- Path in repo: studies/disjoint-golomb-rulers-h9-13/
- Duplicate PR check: none (nearest #385, generalized Golomb diameters, unrelated)

## Verification chain
- Copy verify in repo: 10/10 OK; no checksummed file gitignored
- Committed tree verify: git archive HEAD:studies/disjoint-golomb-rulers-h9-13 extracted = 10/10 OK
- Commit: "Add disjoint Golomb ruler study: H(9, 13) <= 134 and H(2, 24) = 427 with Lean proofs"
- Author: shahid arifuddin <shahid@askaconsult.com>; no Co-Authored-By, no model/vendor names

## PR #392: https://github.com/Foundation-0/math0/pull/392
- Base main; title "Add disjoint Golomb ruler record H(9, 13) <= 134 and exact H(2, 24) = 427 with Lean proofs"
- Body gate staged and live (fetched via gh pr view): verify_apros_gate.py --dupes --strict = exit 0, 0 failures, 0 warnings
- Closing line present exactly once: "> Automated posting by agentic team with human oversight."

## CI (all pass, run 52170169705)
- Analyze (actions): pass, 44s; Analyze (python): pass, 1m14s; CodeQL: pass, 2s

## Cleanup
- Removed clone dir [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr52_math0_disjoint_golomb/
- Removed /tmp/pr52_disjoint_golomb_body.md, /tmp/pr52_disjoint_golomb_live.md, /tmp/pr52_tree_check/

## Contents shipped
11 files: the 10 checksummed files (DisjointGolomb.lean, FINDINGS.md, lakefile.lean,
lean-toolchain, oracle_a.py, oracle_b.py, README.md, REPORT.md, witnesses.json,
witnesses.txt) plus SHA256SUMS itself.

Status: SHIPPED. PR #392 open, CI green, gates clean, source intact.
