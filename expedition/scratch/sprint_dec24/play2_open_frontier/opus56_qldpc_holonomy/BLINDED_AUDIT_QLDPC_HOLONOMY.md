## VERDICT: FAIL

| Gate | Result | Evidence |
| --- | --- | --- |
| 1. Manifest and hygiene | PASS | All 29 listed hashes verified. The inventory contained those 29 files and `SHA256SUMS`, excluding `.lake/`. Zero stray files, private identifiers, or Lean proof bypasses found. The toolchain pins 4.37.1 and the manifest lists zero external packages. |
| 2. Cold kernel replay | FAIL | Cold `lake build --wfail`, `AxiomAudit.lean`, fresh `leanchecker`, and the independent Lean check all exited 0. The audit covered 496 constants and 313 theorems across 16 modules. All 41 bundled reports and 21 independent checks used only `propext` and `Quot.sound`. The cold `.olean` header identifies Lean 4.37.1. The README omits positivity hypotheses in three of the independently checked signatures. |
| 3. Mathematical fidelity | FAIL | The Lean definitions and substantive witnesses held up. The README omits the separation hypothesis of `twin_two_iff`. A simple CSS counterexample disproves its stated equivalence. |
| 4. Independent circuit oracle | FAIL | All 50 circuit runs agreed with the parity model. The review checked 40 numerical claim groups, with 35 agreements and 5 mismatches in the stated scope. |
| 5. Python mode parity | PASS | `circuit.py` returned identical output in all three modes, with 11 reported cases. All eight scripts compiled in each mode. AST scan found zero bare assertions. The original contained zero `__pycache__` directories or `.pyc` files. |
| 6. Writing and prior art | FAIL | The strict apros checker returned 0 failures and 0 warnings. The README overstates Li et al.'s depth-7 result. It correctly identifies the optional `python-sat` dependency and distinguishes computational gap minimality from Lean-proved schedule-obstruction minimality. |
| 7. Teardown and mutation | PASS | The snapshot and scratch directory were removed. All 29 hashes reverified. Full-tree content and metadata fingerprints matched the baseline, including `.lake/`. |

### Scope findings

- README lines 59–61 omit `D > 0` in `cross_linked_obstruction` and `w > 0` in both gap theorems. Empty schedules at depth zero violate the literal statements when those hypotheses are removed.
- README line 66 omits `Separated a b`. Over ℤ₃ with `a = b = (0,1)`, the simple lift has parameters `[[6,2,2]]` and a commuting depth-4 schedule. The colouring would require a 2-colouring of a triangle. The schedule is `020/133/202/311/202/311/020/133`, indexed by species X then Z, block 0 then 1, term 0 then 1, and check copy 0, 1, 2 within each group.
- README line 97 omits the distinct-products hypothesis of Li et al.'s unrestricted depth-7 theorem. The oracle reproduced their depth-6 Table 3 circuit on a three-term bivariate bicycle code and verified zero cross-leakage. Lean's `bravyi_optimal` correctly applies to label schedules of the 1×1 two-block construction. [Li et al., Theorems 2–3 and Table 3](https://arxiv.org/html/2509.26494v5).
- The package credits the orbit test, the earlier four-qubit witness, pairing, and Bravyi's cycle. The exact universal label-depth formula also follows by combining Nguyen et al.'s upper bound with Li et al.'s odd-product label obstruction. README line 101 should credit that consequence when describing the Lean theorem. [Durazo Rocha et al.](https://arxiv.org/pdf/2609.40319#page=13), [Nguyen et al.](https://arxiv.org/html/2608.19917v2), [Li et al.](https://arxiv.org/html/2509.26494v5), [Bravyi et al.](https://arxiv.org/html/2308.07915).
- `Orth` reduces edge multiplicities modulo two, and `Proper` and `Strong` enforce line-graph distance-one and distance-two conflicts. The circuit interpretation of `Commutes` requires `Proper`. An all-zero round assignment can pass parity while colliding. `Schedulable` and `LiftSchedulable` enforce collision freedom and parity. CSS validity is a separate condition.
- The positive hypotheses are inhabited. Separated twin lifts with logical qubits instantiate the cross-link and odd-order results. The one-qubit parallel witness has zero binary check rows on the base and an `[[2,0]]` CSS lift. Its circuit still carries the labelled CNOTs and exhibits leakage.

### Independent numerical evidence

- The oracle propagated 7,112 binary symplectic Pauli generators forward and backward across 50 runs. The suite used 34 distinct labelled CSS Tanner inputs across 20 lengths, with 49 CSS runs and one non-CSS control. It checked voltage fibres directly in 31 runs. There were 40 clean circuits, nine contaminated CSS runs, one rejected non-CSS run, and zero model discrepancies.
- The four-qubit witness lifted to `[[8,4,2]]`. The independently verified simple-base obstruction bounds were four shared qubits, eight gates, depth four and group order at least two. The parallel-edge witnesses matched four gates on one qubit and six gates at depth three on two qubits.
- Exact sparse CSS and scheduling results follow.

| Instance | Lift parameters | Minimum base → lift depth |
| --- | --- | --- |
| ℤ₂ gap | `[[4,0]]`, ranks (2,2) | 4 → 5 for all schedules |
| ℤ₄ gap | `[[8,3,2]]`, ranks (3,2), both CSS distances 2 | 4 → 5 for all schedules |
| Klein | `[[8,4,2]]`, ranks (2,2) | 4 → 4 unrestricted, 5 pulled back |
| Twin over ℤ₅ and ℤ₁₇ | `n=10, k=2` and `n=34, k=2` | 4 → 5 and 8 → 9 for all schedules |
| Gross | `[[144,12,12]]`, ranks (66,66) | 6 → 7 for the ℤ₂ × ℤ₂ quotient and full code |

- The ℤ₄ distance check exhausted 256 masks per CSS sector and all 65,536 mixed Paulis. The exact colouring solver ruled out unrestricted depth four for ℤ₂, ℤ₄ and ℤ₅.
- For Klein, the oracle exhausted 576 candidate pullbacks, 96 collision-free, and found zero commuting. An unrestricted schedule is `2012/0331/3103/1220/0221/3103/1330/2012` in the same species, block and term order, with copies `00,01,10,11`.
- For general even `w ≥ 2`, the products are the distinct residues `s + wt` in the group of odd order `w² + 1`. At degree depth, the identical X/Z comparison matrices at the two copies of each data coordinate force the same type in their first round. The first-round X count would then be both even and equal to the odd number of X checks. The independent depth-`2w + 1` construction passed the circuit oracle at `w = 2, 4`.
- The exact Gross distance search visited 194,717 nodes and found distance 12. A block swap with coordinate inversion checked X/Z duality. The quotient schedule was found independently and its lift failed parity. The full graph has nine distinct products and falls under Li et al.'s unrestricted lower bound.
- The independent pairing sweep checked 48,000 schedules, including 26,968 paired cases, and 50 exact depth decisions across the 25 size pairs through `m,n = 5`. The independent small-gap search covered 43,359 base incidence patterns and 1,502 compatible path-pairing combinations with zero gaps below eight gates.

Minor scrub for README line 77. State explicitly that the crosstalk obstruction concerns pulled-back schedules and parallel edges with different voltages.
