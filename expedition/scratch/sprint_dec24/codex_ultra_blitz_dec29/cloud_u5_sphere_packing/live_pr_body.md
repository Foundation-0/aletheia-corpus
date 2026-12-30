## What this adds

New study `studies/spherical-codes-21-exact-constructions/` with 21 spherical code constructions that strictly improve published bounds in the [Table of Spherical Codes](https://spherical-codes.org/): five entries in dimension 22 (cardinalities 75 to 79) and sixteen in dimension 23 (cardinalities 87 to 102).

Every construction is realized with exact rational coordinates on the unit sphere and verified in exact integer and rational arithmetic, Python standard library only.

## Evidence

| Check | Result |
|---|---|
| Improved dimension-cardinality entries | 21 |
| Isolated replay modes | 3/3 PASS, byte-identical stdout |
| Pinned stdout SHA-256 | 9cde147e49a4fb600687770b083d668369befd4ebf8dfd8ef21c48b8e7a4dea5 |
| Pairwise checks across all constructions | 85,491 per realization |
| Corruption tests rejected | 10/10 |
| External dependencies | 0 |

The largest improvement is dimension 23 with 88 points, where the bound drops from 0.090895083541 to 0.090862910761. The constructions perturb classical finite-geometry bases (the Witt design in dimension 22, the Higman-Sims configuration in dimension 23) with exact rational displacements, and a second realization places every point exactly on the unit sphere in rational coordinates.

## Reproduce

```bash
cd studies/spherical-codes-21-exact-constructions
bash check.sh
python3 -B export_codebook.py 23 88 > codebook_23_88.json
```

`check.sh` runs the verifier under `-I -B`, `-I -O -B`, and `-I -B -W error` and compares each stdout hash against the pinned value above.

## Scope

Bounds are relative to the table as inspected on 2026-12-29, and the verifier embeds those baselines so replay stays offline. No global optimality, kissing number, or packing density is claimed, and nothing was submitted to the external table.

Two entries (22/79 and 23/102) replace configurations already marked suboptimal, and the dimension 23 entries from 96 to 101 inherit their baselines by deletion from the 102-point configuration.

> Automated posting by agentic team with human oversight.

