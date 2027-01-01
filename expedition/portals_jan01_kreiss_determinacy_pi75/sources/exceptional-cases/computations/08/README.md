# Root subgroups in type E₇

[Paper 08](../../papers/08-Serre-II.pdf) gives a proof of Serre’s Conjecture II in type E₇. This optional calculation checks the two root-system arguments in Section 3 over a splitting field.

```sh
python3 -B verify.py
```

Run in this directory with Python 3 and assertions enabled. The program uses the standard library. See [verify.log](verify.log) for the output.

## Restriction to A₁ × D₆

The script doubles the coordinates of every E₈ root so that all operations are integral. The roots perpendicular to $e_7+e_8$ give E₇. The first A₁ has root $e_7-e_8$. Projecting the roots of inner product one with $e_7+e_8$ gives the 56 weights. The program compares weight sets for both restrictions, including the parity of each half-spin representation.

| Representation | Dimensions after restriction |
|---|---|
| Minuscule | 2 × 12 + 32 = 56 |
| Adjoint | 3 + 66 + 2 × 32 = 133 |

## The D₄ subsystem

In each of the first three coordinate pairs, select one of the two perpendicular roots $e_{2j-1}\pm e_{2j}$. The program computes the roots perpendicular to the three unselected roots. For the four choices belonging to the half-spin module $S_+$, it recovers the eight signed roots of the four factors and all sixteen half-sums. For the other four choices only the eight signed roots remain.

The descent of the subgroup and the comparison of torsors use the field arguments in the paper.
