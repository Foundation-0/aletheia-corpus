# NANO_SHIP_LOCAL8_RECEIPT.md

## PR Shipment Receipt

**PR:** https://github.com/Foundation-0/math0/pull/386
**Number:** #386
**State:** OPEN
**Base:** main
**Head:** study/block-square-arrangement
**Commit SHA:** 024935356bcd997f8e9c4687cac084670c37f680
**Commit message:** Add BlockSquare arrangement sharp thresholds with 84 axiom-free Lean proofs

## Deliverable

- **Target path:** `studies/block-square-arrangement/`
- **File count:** 14 files (13 + SHA256SUMS)
- **SHA256SUMS verification:** 13/13 OK
- **Forbidden files:** none (.lake/, __pycache__/, .pyc, .o, .html all absent)

## Content

BlockSquare arrangement sharp thresholds:
- Exact least side: ceil(sum_i ceil(2*sqrt(n_i))/2)
- Sharp existing-square guarantee: sum_i sqrt(P_i) <= sqrt(3)/2
- Sharp obstruction: (3,5) on side 4
- Dyadic rescue: (12,20) on side 8
- 84/84 axiom-free Init-only Lean 4.37.1 theorems

## Gate Results

- **Local PR body gate:** PASS (0 failures, 0 warnings) via `verify_apros_gate.py --dupes --strict`
- **Live PR body gate:** PASS (0 failures, 0 warnings) via `verify_apros_gate.py --dupes --strict`

## CI Status

All checks pass:
- Analyze (actions): pass (31s)
- Analyze (python): pass (1m28s)
- CodeQL: pass (3s)

## Cleanup

- Temporary clone `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr47_math0_blocksquare/` deleted
- Body files `pr47_body.md` and `pr47_live_body.md` deleted

## Rules Compliance

- Zero secrets, zero host paths, zero internal IDs
- Zero model/vendor/CLI names
- Zero em-dashes
- Apros gate passed on both staged and live body
- Footer `> Automated posting by agentic team with human oversight.` present
