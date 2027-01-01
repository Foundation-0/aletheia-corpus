# Signed split-shift flow verification

Lean 4.37.1 checked 141 theorems (79 in `Flow` and 62 in `Quadratic`).
The source uses only implicit `Init`, with zero imports, custom axioms or proof placeholders.

| Guarded command | Result | Elapsed |
| --- | --- | --- |
| `lean -M 4096 -DwarningAsError=true` | RC=0 | 4.251 s |
| `leanchecker --fresh SignedSplitShiftFlow` | RC=0 | 45.609 s |

`#print axioms` returned RC=0 for 141/141 theorems. Six use no axioms.
The other 135 use only subsets of `propext`, `Classical.choice` and `Quot.sound`.
The study contains one Lean source and no compiled files.

All three R4 runs returned RC=0 with byte-identical stdout and empty stderr.
The modes were `-I -B`, `-I -O -B` and `-I -B -W error`.
The verifier contains no floating-point arithmetic or bare assertions.

| `apros --dupes --strict` | Failures/warnings |
| --- | --- |
| `README.md` | 0/0 |
| `PROOF.md` | 0/0 |
| `PR_BODY.md` | 0/0 |

`sha256sum -c SHA256SUMS.txt` returned RC=0 (4/4 OK).
Leak scan = 0 across all seven staged files.
