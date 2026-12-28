# Full symmetric 3 × 3 product over F₃

The circuit computes all nine ordered entries with **14 products, 47 additions and 119 nonzeros**. The stage costs are 13, 12 and 22. The balanced coefficients have height one.

| Formula | Products | Nonzeros | Additions with sharing |
| --- | ---: | ---: | ---: |
| Khoruzhii, Gelß and Pokutta | 14 | 140 | 51 to 52 |
| Reed | 14 | 120 | 51 |
| New basis | 14 | 119 | 47 |

The addition bounds apply to the fixed linear maps in each row. Both minima for the new basis hold across 234 representatives of the changes of basis in the [report](deliverable/REPORT.md). This is a candidate additive record. Global additive optimality remains open.

The rank lower bound comes from [Reed, Theorem 1.1](https://doi.org/10.5281/zenodo.25469924). The local Lean proof establishes the construction and its cost.

## Checks

- All 324 tensor coordinates and all 531,441 input pairs passed.
- The engine and both independent Python oracles each checked 10,000 random pairs.
- Both oracles rejected 588 coefficient substitutions and 47 gate changes each.
- The six isolated Python runs agreed. A separate Python search confirmed the 46-gate exclusion.

- Lean 4.37.1 imported only Init. The build and fresh replay exited 0. All ten axiom reports contain only standard axioms or none.
- All 19 entries in [SHA256SUMS](deliverable/SHA256SUMS) passed. The strict prose check reported zero failures and zero warnings.

Run [verify.sh](deliverable/verify.sh) to reproduce the arithmetic and Lean checks. The [comparison](deliverable/FINDINGS.md) gives the literature scope and cost convention.
