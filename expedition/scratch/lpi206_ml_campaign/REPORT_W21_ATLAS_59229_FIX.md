# REPORT_W21_ATLAS_59229_FIX

## Base and Head
- origin/main base SHA: `696b1189bef69016b9ea711fa068979f635f58c8`
- New local HEAD SHA: `0b21b7b7f99c035674ef316eb2e3fcd27e8fd9c4`
- Branch: `feat/erdos-936-977-364-from-abc` in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229`
- Nothing pushed to GitHub.

## Changed Files (5 new files, 695 insertions)
- `library/MathlibExt/NumberTheory/AbcConjecture.lean` (shared abc bridge)
- `library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean` (main results)
- `graph/references/chan2023powerful.bib`
- `graph/references/granville2002abc.bib`
- `graph/references/murty2002abc.bib`

Note: upstream moved from `docs/references.bib` to per-key `graph/references/*.bib`.
The three bibliography entries were created as individual files matching that layout.

## Shared abc Module
- Path: `library/MathlibExt/NumberTheory/AbcConjecture.lean`
- SHA-256: `d7dc2b8d84904e29e6a541e2b49e7bf8187402e494a8db8d14b1ccdaf0def599`
- Byte-identical across #59229, #59231, #59233 worktrees (verified).

## Zibo-yang's 4 Requested Changes
1. `Nat.IsKFull 2` used throughout (21 occurrences); no local `IsPowerful`. Excludes 0, includes 1. #364 indexed n, n+1, n+2.
2. Docstrings distinguish #977 factorial variant (ratio tends to infinity, main question is 2^n-1) and #364 conditional finiteness (not nonexistence, not the stronger gap conjecture). Formal Conjectures pinned to `052e41081fc7cd924311c33dbde51b56b2d6dd40`.
3. Shared `AbcConjecture` in `MathlibExt.NumberTheory.AbcConjecture`; used as hypothesis `(h_abc : MetaMathlibExt.AbcConjecture)`; no `WantedExt` imports; wanted target untouched in `WantedExt/NumberTheory/AbcConjectureWanted.lean`.
4. `Graph: new` and `Place:` lines are in the PR description (draft reply file), not in Lean files, matching repo convention (docs/contributing/graph-in-pull-requests.md).

## Build and Check Results
- `lake build MathlibExt.NumberTheory.AbcConjecture`: OK (0 errors, 0 warnings, 0 sorry)
- `lake build MathlibExt.NumberTheory.ErdosPowerfulFromAbc`: OK (0 errors, 0 warnings, 0 sorry)
- Axiom check: all theorems depend only on `[propext, Classical.choice, Quot.sound]` (standard).
- `scripts/check.sh preflight`: all checks pass (structure, shell syntax, import policy, copyright, graph data, quoted passages). Wanted-modules report is pre-existing (FAIL_CLOSED=False).
- apros gate on draft reply: PASS (exit 0).

## Key Conflict Resolution
The PR was CONFLICTING because upstream replaced `docs/references.bib` with per-key files under `graph/references/`. Resolved by creating the three new references as individual `.bib` files in the new location.