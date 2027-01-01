# FormanAbelianCayleyHomology verification

## Lean 4.37.1

- The cocycle addendum compiled in 0.54 s with zero warnings and is included.
- 173 theorems, 0 lemmas, 173 total. Only the implicit `Init` import.
- Source scan found 0 `sorry`, 0 `admit` and 0 `axiom` declarations.
- `lean -DwarningAsError=true` passed with exit 0 and zero warnings.
- `leanchecker --fresh FormanAbelianCayleyHomology` passed with exit 0.

- The checker used `LEAN_PATH=/tmp` with an isolated copy of the same object file because the shared directory contained unreadable entries.
- All Lean runs used `host_resource_guard.py --pool lean`.
- `#print axioms` covered 173/173 theorems. 26 used no axioms. The other 147 used only subsets of `propext`, `Classical.choice` and `Quot.sound`. No `sorryAx` or custom axioms.

## R4 parity and oracle totals

Python 3.14.8 returned 0 for `-I -B`, `-I -O -B` and `-I -B -W error`. All three runs produced byte-identical stdout and empty stderr. The syntax check found 0 bare asserts, 0 floats and 0 true divisions.

| Group type | Groups | Masks | Connected | Different ranks | Bound | Zero | Blow-up | Square | Rook |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Abelian | 30 | 41750 | 39522 | 51 | 3354 | 3008 | 282 | 58 | 6 |
| Dihedral | 8 | 46792 | 46213 | 545 | 3619 | 3258 | 257 | 104 | 0 |
| Total | 38 | 88542 | 85735 | 596 | 6973 | 6266 | 539 | 162 | 6 |

Of the 6973 cases meeting the bound, 707 had positive rank. The cube and the A4 cuboctahedron both had rank 5 over Q and F2, at curvatures -2 and -1 respectively.

## File checks

- `sha256sum -c SHA256SUMS.txt` passed, 3/3 OK.
- Leak scan across the four study files, PR body and receipt returned 0 hits.
- `verify_apros_gate.py --dupes --strict` returned 0 errors and 0 warnings (0/0) for each of `README.md` and `PR_BODY.md`.
