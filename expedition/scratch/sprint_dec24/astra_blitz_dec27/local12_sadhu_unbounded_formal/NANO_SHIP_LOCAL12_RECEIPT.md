# NANO SHIP RECEIPT: local12_sadhu_unbounded_formal

## Deliverable
- Source: `scratch/sprint_dec24/astra_blitz_dec27/local12_sadhu_unbounded_formal/deliverable/`
- Content: Zarankiewicz quadratic defect classification, Witt S(5,6,12) bounds, 91 Lean 4.37.1 proofs, dual Python oracles, C++20 replay

## Integrity (before ship)
- `sha256sum -c SHA256SUMS`: 35/35 OK
- Zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`; zero host paths; zero internal IDs; zero em-dashes; zero model/vendor names

## Shipping
- Target repo: `Foundation-0/math0`
- Branch: `study/zarankiewicz-quadratic-defect-classification` (from `main`, pushed to origin)
- Path: `studies/zarankiewicz-quadratic-defect-classification/` (36 files: 35 checksummed + SHA256SUMS)
- Clone used: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr54_math0_sadhu_defect/` (removed after)
- Duplicate PR check: none existed for this study
- Copy verification: `sha256sum -c` 35/35 OK after `cp -a`; committed tree via `git archive HEAD:...` also 35/35 OK (36 files)
- Commit: clean message, no Co-Authored-By, no model/vendor names

## PR
- PR #390: "Add Zarankiewicz quadratic defect classification, Witt bounds, and 91 Lean proofs"
- URL: https://github.com/Foundation-0/math0/pull/390
- Base: `main`; head: `study/zarankiewicz-quadratic-defect-classification`
- PR body: drafted at `/tmp/pr54_sadhu_defect_body.md`, gate `verify_apros_gate.py --dupes --strict` exit 0 (0 failures, 0 warnings)
- Live body fetched to `/tmp/pr54_sadhu_defect_live.md`, gate exit 0 (0 failures, 0 warnings); "Automated posting by agentic team with human oversight." present exactly once

## CI (all passed)
- Analyze (actions): pass, 45s
- Analyze (python): pass, 1m12s
- CodeQL: pass

## Cleanup
- Removed: clone dir, `/tmp/pr54_sadhu_defect_body.md`, `/tmp/pr54_sadhu_defect_live.md`, `/tmp/pr54_tree_check`
- Source deliverable re-verified after shipping: 35/35 OK (untouched)

## Notes
- PR body covers: 215/216 grid points classified (202 equalities, 13 failures, open interval 141..142 for z(10,31;3,3)); Lean proofs of z(10,25;3,2)=100, endpoint equivalence, quadratic defect lower bound, infinite family z(10,64+36j;3,6+3j)=311+180j, Witt bounds 2,4,6,8 with 792 multiplicities; scope distinction (written proofs of Delta/m^2 -> 2/105 via Keevash and Witt minimum defects 11,13,15,17 vs Lean-formalized 2,4,6,8); dual stdlib Python oracles (6 runs + mutation rejection) and C++20 -O3 replay of 23 bases.
