# PR #103 RefinedDefect.lean Port Receipt

## Summary

Ported `RefinedDefect.lean` from `Foundation-0/continuum#104` (branch `bayan/hopeful-maxwell-dx5lud`, author `orda-aska`) into `Foundation-0/continuum#103` (branch `wip/entropic-madelung-obstructions-and-peel`).

## Change

| Item | Value |
|------|-------|
| Source PR | `Foundation-0/continuum#104` |
| Source branch | `bayan/hopeful-maxwell-dx5lud` |
| Source commit | `c0f35dab73a16d5ab192cf0e0631540afb578397` |
| Source file | `studies/entropic-madelung-equilibrium/connections/lean/RefinedDefect.lean` (66 lines) |
| Target PR | `Foundation-0/continuum#103` |
| Target branch | `wip/entropic-madelung-obstructions-and-peel` |
| Previous HEAD | `385e23b78001e44c2ec665ff9643d7312c14a338` |
| New HEAD | `95795cd652245820099ff79223e6efce914b40f6` |
| Target file | `studies/entropic-madelung-equilibrium/analysis/lean4/EntropicMadelung/RefinedDefect.lean` |
| Registration | Added `import EntropicMadelung.RefinedDefect` to `EntropicMadelung.lean` root module |

## Files changed

- `studies/entropic-madelung-equilibrium/analysis/lean4/EntropicMadelung/RefinedDefect.lean` (new, 67 lines)
- `studies/entropic-madelung-equilibrium/analysis/lean4/EntropicMadelung.lean` (1 import line added)

No markdown files touched. No Python files touched.

## Verification receipts

### lake build

```
✔ [20/30] Built EntropicMadelung.RefinedDefect (736ms)
Build completed successfully (30 jobs).
RC=0
```

### leanchecker --fresh

```
LEAN_PATH=<lake env printenv LEAN_PATH>
leanchecker --fresh EntropicMadelung
RC=0
```

### Zero sorry

```
grep -rn 'sorry' EntropicMadelung/ EntropicMadelung.lean | wc -l
0
```

### Zero axioms (per theorem, via #print axioms)

```
'EntropicMadelung.avg_congr' does not depend on any axioms
'EntropicMadelung.next_block_resolved' does not depend on any axioms
'EntropicMadelung.defect_refined' does not depend on any axioms
'EntropicMadelung.one_step_defect_refined' does not depend on any axioms
'EntropicMadelung.defect_blind_below_refinement' does not depend on any axioms
```

### apros gate

No markdown files were created or modified. Gate not applicable (0 files touched).

### Python verifier suite

Not run: `sympy` is not installed in this environment. The change is purely additive to Lean source files; no Python code was touched, so zero regression risk by construction.

## Theorems ported (5)

| Theorem | Statement |
|---------|-----------|
| `avg_congr` | Block average depends on the function only through its values |
| `next_block_resolved` | The one-step landing indicator is constant on refinement cells |
| `defect_refined` | The coarse-law defect sees the density only through its refinement average |
| `one_step_defect_refined` | Same for the mass landing in block `k` after one step |
| `defect_blind_below_refinement` | Two densities with the same refinement averages have the same defect |

## Attribution

Original formalization by `orda-aska` in PR #104, offered to the `EntropicMadelung` package when it sat at commit `59ac112`. Ported verbatim (module docstring updated to reflect integration rather than offer).
