# GodFormalPalomar

Zero-Mathlib, strictly constructive **Lean 4.35.0** formalization packaged for the **Palomar Registry** (`formalization.yaml` `v0.4`, zero-import `PalomarChallenge.lean`, and `lake comparator --paranoid`).

## Palomar Challenge Surface (`PalomarChallenge.lean` / `PalomarSolution.lean`)

`PalomarChallenge.lean` (216 lines, 10.9 KiB, **zero non-toolchain imports**) states **11 headline theorems** verified strictly within **`[propext, Quot.sound]` (zero `Classical.choice`, zero `sorry`, zero custom axioms)** in `PalomarSolution.lean` and matched by `comparator.json`:

| Suite | Theorems (`God.Palomar.*`) | Content |
|---|---|---|
| **Z-Type Toric Code Homology & Sector Distance (`d ≥ 2`)** | `toric_gauss_law`, `toric_no_isolated_anyon`, `toric_stabilizer_preserves_syndrome`, `toric_winding_stabilizer_invariant`, `toric_four_inequivalent_logical_cosets`, `toric_logical_canonical_anticommutation`, `toric_z_sector_distance` | Global $\mathbb{Z}_2$ Gauss law and impossibility of isolated anyons; $\partial^2 = 0$ across arbitrary finite plaquette products; stabilizer invariance of $H_1(\mathbb{T}^2; \mathbb{Z}_2)$ winding parities; pairwise inequivalence of four demonstrated Z-type logical cosets modulo plaquette stabilizers; canonical symplectic commutation/anticommutation pairing between the two primal Z-type cycles and two dual X-type cycles (with plaquette commutation); Z-type sector distance lower bound $\mathrm{wt} \ge d$ for every zero-syndrome Z-type configuration with non-trivial horizontal or vertical winding parity together with two attaining weight-$d$ Z-type cycles. (Completeness over all zero-syndrome cycles, X-type operators, and full quantum Pauli code distance are outside the compared statements.) |
| **Arbitrary-Radix Fixed-Point Quantized Dynamical Stability (`S ≥ 1`)** | `fp_ssm_all_time_error_barrier`, `fp_ssm_zero_input_invariant`, `fp_ltc_multistep_invariant`, `fp_dot_error_sharp` | Uniform all-time, input-independent Lyapunov roundoff barrier $|\delta (E_k - S^k h_k)| \le \lfloor S/2 \rfloor S^k$ for strictly contracting diagonal linear state-space recurrences ($0 \le \bar{a} \le S - \delta$); all-time zero-input quantized Lyapunov invariance of $[-M, M]$; multi-step quantized boundedness of semi-implicit Liquid Time-Constant (LTC) discretizations; unconditional sharp asymmetric fixed-point inner-product roundoff brackets. |

## Companion Libraries

Beyond the isolated `PalomarChallenge.lean` contract, the repository builds and audits **468 total declarations** (`VerifyAxioms.lean` / `AXIOMS.txt`):

- **`GodFormal/` (19 modules, including signed $\mathrm{GF}(2)$ Clifford tableau laws in `GodFormal/Tsotchke.lean` and `GodFormal/Discovery.lean`) + `PalomarSolution.lean` + constructive targets in `Solution.lean`:** **319 strictly constructive declarations** within `[propext, Quot.sound]` (zero `Classical.choice`).
- **`GodLaws/` (11 modules) + gate-law targets in `Solution.lean`:** **149 declarations** within `[propext, Classical.choice, Quot.sound]`, including complete solutions to multi-gate discrete verification laws (`GodLaws/Solved.lean`).
- **Non-vacuity & negative tests:** 16 decidable witnesses (`NonVacuity.lean`) and 10 deliberately false variants (`Falsify/`) verified to fail elaboration.

## Reproduce Locally (Lean 4.35.0)

```bash
lake build
lake build PalomarChallenge
LEAN_PATH="" lean PalomarChallenge.lean
lake env lean VerifyAxioms.lean > ci_axioms.txt
diff -u --strip-trailing-cr AXIOMS.txt ci_axioms.txt
lake env leanchecker --fresh PalomarSolution
lake env leanchecker-paranoid --fresh PalomarSolution
lake check --paranoid
lake comparator --config comparator.json --paranoid
```

## Authorship, License & Disclosure

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
- **License:** Apache-2.0 (`LICENSE`)
- **Review status:** Self-assessed and machine-checked by Lean 4.35.0 and independent proof kernels; not externally peer-reviewed. Proof engineering was AI-assisted under human direction and verified by deterministic proof kernels.
