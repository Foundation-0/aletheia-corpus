# Supplementary checks for the coadjoint varieties

Run from `computations/06` with assertions enabled. The logs use CPython 3.12.3 on Linux. All inputs are included.

```sh
python3 -B subset/rectangle.py 6
python3 -B subset/rectangle.py 7
python3 -B subset/forest8.py 8
python3 -B subset/bounds.py 7
python3 -B subset/bounds.py 8
python3 -B subset/period_final.py 8
```

## Proposition 3.1

The first two runs select precisely the eight bundles used for each rank in the paper. The E6 test includes both orders of the three orthogonal pairs at twist zero. The E7 list ends with the extra bundle J and omits the auxiliary C3 of the larger calculation. In the logs O denotes the structure sheaf, and the numerals denote strings of fundamental weights. In E7, T and C denote C1 and C2 respectively. An underscore means that the unmarked coordinates vanish. A parenthesized integer records a twist.

The driver reuses the rational representation and rank routines of the main verification. It counts only differential ranks when checking each complex, excluding calls that construct lowering operators. The ordered columns in the table match the first table of Section 10.1 that records ranks.

| Log | Tests | Nonempty complexes | Dimension | Consecutive nonempty pairs | Sum of ranks | Cohomology dimension |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [rectangle6.log](rectangle6.log) | 359 | 20 | 32 | 8 | 9 | 14 |
| [rectangle7.log](rectangle7.log) | 548 | 56 | 204 | 71 | 97 | 10 |

## Appendix B and the adjacent-degree graphs

[appendix-b.tsv](appendix-b.tsv) transcribes the two tables in Appendix B of [Paper 06](../../../papers/06-Coadjoint-Varieties.pdf), in printed order. Each line gives the module, source index, target index and rational coefficient. Indices start at zero. Entries omitted from the tables are zero.

[forest8.py](forest8.py) compares this transcription with the separate input [arrows8.cert](../arrows8.cert) used by [blocks8.py](../blocks8.py). Blocks 6 and 7 correspond to M and N. The check matches both the arrow indices and the exact values of all 93 coefficients for M and 45 for N. For C₁ through C₅ and A it reconstructs the coefficients from the formulas.

For each pair of weights in consecutive degrees, the program compares the primitive difference with all 120 positive roots. The [graph check](forest8.log) agrees with the specialized test in the rank calculation. Inserting 2,695 edges in 2,661 graphs creates no cycle. Both tests use the same multiplicity complexes. The four Ext runs compute the E₈ ranks separately.

## Bounds and dual objects

[bounds7.log](bounds7.log) checks the E7 tensor, twist and incidence inputs of `complete.cert`. [bounds8.log](bounds8.log) checks the tensor and twist inputs of `single8.cert` and the older `period8.cert`. It also checks regularity, multiplicity one and the reflection words for the six dual tests. The final 17 rows in this log describe the older period calculation for comparison only. They are unnecessary for the revised proof.

## Lemma 7.1 and Proposition 7.2

[period_final.py](period_final.py) starts from the empty set and reads no list of prior steps. It uses the representation routines in the parent directory. The tensor inputs have last coordinate between −8 and 27, with the other coordinates between 0 and 7. The five labels are 1, 2, 7, 8 and 88. An output outside the bounds stays in the set.

First close the rectangle under R1–R3 with the dual index set empty. Then disable adjacent twists, include J(0) through J(14), and close under R1 and R2. Only 77777(10) is missing from J(15) at that point. For each of the three combinations in the proof the driver verifies the degrees, multiplicities and single positive coefficient, adds the resulting weight, and closes again under R1 and R2.

| Stage | New weight singled out | Coefficient | Known weights |
| --- | --- | ---: | ---: |
| Rectangle | | | 1397 |
| Add the fifteen twists | | | 1645 |
| Rows 2 − 1 | 11777(10) | 2 | 1659 |
| Rows 3 + 4 − 5 | 2677(8) | 1 | 1680 |
| Rows 7 + 8 − 6 | 1157(8) | 2 | 1713 |

[period_final.log](period_final.log) records the remaining constituents and confirms all 21 targets. The separate generation argument in Proposition 7.3 reaches 240 targets with R1–R4 alone. See the [main run instructions](../README.md) for generation and replay.
