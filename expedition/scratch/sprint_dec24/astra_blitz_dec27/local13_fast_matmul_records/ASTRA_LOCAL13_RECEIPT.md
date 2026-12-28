# Local verification receipt, 27 December 2026

The full product of two independent skew-symmetric 4 × 4 matrices over the integers uses **22 products and 54 additions or subtractions** (12 + 12 + 30). The circuit uses no division. Its 140 nonzeros have magnitude one. Separate evaluation costs 80 additions.

## Comparison at 22 products

| Published factors | Nonzeros | Separate sums | Lower bound on shared sums | Saving |
| --- | ---: | ---: | ---: | ---: |
| [Khoruzhii, Gelß and Pokutta](https://arxiv.org/abs/2511.10786) | 255 | 195 | 65 | ≥11 |
| [Arab, Appendix F](https://doi.org/10.5281/zenodo.24874614) | 203 | 143 | 59 | ≥5 |

These lower bounds apply to the two fixed sets of maps. The [report](deliverable/REPORT.md) derives them with finite counts checked by both oracles. Arab's Theorem 2 gives integer rank 22. The local proof establishes the upper bound. The contribution is the shorter schedule. Global additive optimality remains open.

At unit operation costs the circuit takes 76 operations. Direct evaluation with reused diagonal products takes 50. The weighted comparison favours the new circuit when one multiplication costs more than 17/4 additions.

## Checks passed

- C++17 with `-O3 -march=native` reproduced the data from seeds 94, 38 and 19. The checks covered 576 coordinates, 10,000 random integer pairs, 48 signed basis changes and tampering.

- Lean 4.37.1 with only Init passed `lake build --wfail` and fresh replay of Skew, both RC 0. The nine theorems include eight public statements and one private lemma. The only dependencies reported were propext, Classical.choice and Quot.sound.

- Both independent oracles passed isolated, optimized and warnings-as-errors runs. All six stdout files had SHA-256 `fd07cab5b855ae8260073f3907e7012621a564455d79823c93e878b672315e7d`. Both rejected sign changes in each of the four data files.

- Strict apros with duplicate checks gave zero failures and zero warnings on all four Markdown files in the package. The manifest passed 17 of 17 checks. Its SHA-256 is `33d7b52d0574f648ec021bd501be3108c4e5dbe22d8be6b4607ece3fa088c1cb`.

The [local archive](fast-matmul-flip-graph-records.tar.gz) contains the 18 matching files under `studies/fast-matmul-flip-graph-records/` for Foundation-0/math0. The [verification log](verification.log) records the end-to-end replay. [Why the circuit saves additions](WHY_PEEL.md) covers the algebra and cost model. No external submission was made.
