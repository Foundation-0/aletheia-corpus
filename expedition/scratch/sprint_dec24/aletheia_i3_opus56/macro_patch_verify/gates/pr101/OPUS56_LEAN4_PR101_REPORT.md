# VERDICT: PASS_LEAN4_CERTIFIED

Pure-`Init` Lean 4.36.0 package `EntropicMadelung` for LPI-421 (`Foundation-0/continuum#103`). All five gates pass. This is my own run and has not been audited independently.

**What the verdict covers.** The algebra and finite-state statements below. The physics that leads to them (the variation of the action, the reading of `z` as the box operator, exact Kerr solutions) is not formalized. The axiom goal of `[]` is met for 87 of 153 theorems, including Mori–Zwanzig, the defect telescope, the tower, Pythagoras and winding. The ordered-field theorems use the three standard axioms.

## 1. Gates

| Gate | Result |
|---|---|
| `lake build --wfail`, clean build, guarded | `RC=0`, 28 jobs, 0 warnings, 0 `sorry` |
| `lake env leanchecker --fresh EntropicMadelung`, guarded | `RC=0`, 1m7.476s |
| Axioms, all 315 theorems | 0 `sorryAx`, 0 custom |
| `claims-lock generate --axioms --satisfiable-hypotheses lean` | `RC=0`, PASS |
| `claims-lock verify --axioms --satisfiable-hypotheses lean` | `RC=0`, PASS |
| I3 coverage | 153/153 claims: 152 with witnesses, 1 without premises; 13 further premise lists inside conclusions, all witnessed |

Lock: `lock_sha256 000efea56ce17dab07b54ff883870a29d931ebba3dbef9019d7ce48d28bbc172`, `root_sha256 62f0ac82264c9a4d0bb1fbeda6c5de0116f126bbc3495077002c31dd7365216d`.

**Planted controls**, in a temporary copy:
- `(h1 : n > 10) (h2 : n < 5) : n = n + 1` builds without a warning (`RC=0`). I3 refuses it: `generate` and `verify` both give `RC=1`, with `I3_WITNESS_MISSING`.
- The same theorem with `sorry` fails `lake build --wfail`.

## 2. Counts

| Module | Theorems | `[]` | `[propext]` | three standard axioms |
|---|---:|---:|---:|---:|
| `Basic` (sums, ring lemmas) | 39 | 39 | 0 | 0 |
| `Order` (ordered fields) | 11 | 0 | 0 | 11 |
| `AuxiliaryAction` | 19 | 13 | 0 | 6 |
| `QuadraticInstability` | 13 | 0 | 0 | 13 |
| `RotatingHorizon` | 23 | 0 | 0 | 23 |
| `FiniteResolutionEquilibrium` | 48 | 35 | 2 | 11 |
| **Total** | **153** | **87** | **2** | **64** |

The other 162 theorems are the witnesses in `EntropicMadelung/Witness/`, most of them on concrete rational data: 1 with `[]`, 7 with `[propext]`, 154 with the three standard axioms. Core `Rat` arithmetic itself uses `Classical.choice`, so witnesses over `Rat` cannot reach `[]`. In the main modules the axioms come mainly from `grind`. `receipts/axioms.tsv` lists every theorem.

## 3. What is proved

`K` is any linearly ordered field, not only `Rat`. Names are in the namespace `EntropicMadelung`.

**AuxiliaryAction**
- `repaired_entry_zero`, `repaired_trace_zero`: if `H(I+X) = I`, then `-H + I - HX = 0` entry by entry. Any size, any ring, commutative or not.
- `printed_trace_eq`: the two actions differ by `Tr X` even off shell. `printed_trace_residual`: on shell the printed one leaves `Tr X`. `printed_value_iff`: they agree iff `Tr X = 0`. `printed_residual_example`: residual 2.
- `Mat2.culver_spectrum`, `culver_negative`: `diag(-1,-2)` has determinant 2 and a negative definite form.
- `Mat2.culver_not_square`, `culver_not_on_group`: it has no square root over `K` and lies on no one-parameter group.
- `Mat2.quarter_turn_sq`, `negOne_on_rotation_group`: `R² = -I`, and `-I` lies on a rotation group.

**QuadraticInstability**
- `pole_product_eq`, `pole_product_neg`, `opposite_signs`: `m₀² m₂² = -2c²/(β² b(3a+b)) < 0` for every `β ≠ 0`. The tensor is tachyonic for `β > 0`, the scalar for `β < 0`.
- `spin0_zero_iff`, `spin2_zero_iff`: the two masses are the only zeros of the inverse propagator factors.
- `three_block_masses`: `3/(5β)` and `-6/(5β)`. `ricci_masses`: `1/β` and `-2/β`. `ratio_of_a_zero`: the ratio is `-2` whenever `a = 0`.
- `scalar_only`: with `y = u = 0` the spin-2 factor is the nonzero constant `c`. `nonneg_dichotomy`: for nonnegative weights this is the only escape.
- `signed_weights_control`: weights `(2,-5,1)` give two masses of the same sign, so the sign conditions matter.

**RotatingHorizon** (polynomials as coefficient lists)
- `root_shift_iff`: modulo `s²`, `r₀ + s d` is a root iff `d = -Δ₂(r₀)/Δ₀'(r₀)`. `root_shift_residual`: the exact `s²` remainder.
- `slope_survives`: the slope is nonzero at every point near `r₀` for all small `s`.
- `inner_multiplicity_odd`, `inner_not_double`, `degenerate_inner_ge_three`. `triple_inner_attained`: `(r-1)³(r-3)` shows that 3 occurs.

**FiniteResolutionEquilibrium**
- `mori_zwanzig`: every semiring with `P + Q = 1`, every `t`. `no_memory`: if `PUQ = 0`, the memory vanishes.
- `defect_telescope`, `closure_defect`, `orbit_telescope`: exact telescope, and an error bound from the defect at each time.
- `avg_idem`, `avg_symm`, `avg_fine_coarse`, `avg_coarse_fine`, `pythagoras`: block averages on a finite weighted space.
- `coarse_gap`, `rel_chain`, `deterministic_gap`, `rel_nonneg`: entropy gap, chain rule and sign.
- `resolved_even`, `no_arrow_if_periodic`, `step9_driven`.
- `gradient_flow_no_cycle`, `strict_drift_no_return`, `generic_flow`, `oscillator_not_gradient`.
- `winding_invariant`, `winding_obstruction`.

## 4. Where the statements differ from the brief

| Brief | Here |
|---|---|
| Weights `x, y, u ≥ 0` | `u ≥ 0` is not needed once `y + 4u > 0`. Only the dichotomy uses it |
| Resolved observables are even in `t` | True only if the reversal leaves the observable unchanged. The resolved *state* at `-t` is the reversed one at `t`. `odd_observable_control` is a counterexample without the condition |
| `(πΦ)^T - Φ_macro^T π` | Does not type-check when `π` maps to a smaller space. Proved as `πΦ^T - Φ_macro^T π`, and as `PU^T - (PU)^T P` for a projection |
| Symmetric `M` for GENERIC | Not needed for the energy and entropy identities. It *is* needed for the no-cycle theorem: `skew_moves_without_dissipation` |
| Simple outer root in the parity theorem | Part of the hypothesis structure, not used in the proof |
| Unique root shift | Uniqueness is to first order. That the perturbed root exists needs real analysis |
| `-I` on a real rotation group | Proved for any functions with the addition formulas of `cos` and `sin`. Those functions are not in `Init` |

**Changes to the blueprint.** Its list-based entropy section became a theorem about any partition and positive weights. `root_expansion` became `root_shift_residual`. The Mori–Zwanzig identity, which it had postponed, is included.

## 5. Limits

- The propagator factors in `QuadraticInstability` are definitions taken from Track B, Section S0.
- `ent` and `rel` use an arbitrary function `l` in place of the logarithm. `rel_nonneg` assumes the tangent inequality at the values that occur, since no rational function satisfies it everywhere.
- `gradient_flow_no_cycle` assumes that `S` rises by at least `⟨∇S, M∇S⟩` per step. It does not derive this from a time step.
- Use over the real numbers needs the `Lean.Grind` classes on `ℝ`. I did not test this against Mathlib.
- I3 shows that premises can hold together, not that they are the intended ones. The I3 checker is itself uncommitted and awaits an independent audit. A `verify` run needs the flag `--satisfiable-hypotheses lean`; without it a stripped lock passes.
- The local `continuum` checkout holds no Lean project or CI file. I took the toolchain from its sibling worktrees, where all 33 packages checked pin `v4.36.0`.

## 6. Files

To install, copy the files below into a study folder. Nothing refers to a path outside the package. `.lake/` and `opus56_lean4_pr101.log` (the session log) are not part of it. Nothing was pushed, and `publish/continuum/` and `continuum_draft/` were not changed by this run.

```text
3cc977884865907b1f0f6ad02bf086d15bbb4ef21969fe2f246ca003d345cfe9  EntropicMadelung.lean
44ac5411c7aa03b216981ee6d881ad2394ea520808f7bf2fcc93a159925a7548  EntropicMadelung/AuxiliaryAction.lean
4232327ea1c6f2193eba540621e794c34cdd4b3d56f3cd2ca2b3d951d2f84cfe  EntropicMadelung/Basic.lean
833ade0ff08e4893fd9e69bde25fa31a4fd2f8f236352d5ff314eece2aac76fc  EntropicMadelung/FiniteResolutionEquilibrium.lean
1a2892699e85dffe16f7a99828b950ab1b0a9ca39fe5f9c1d2e6907168a24722  EntropicMadelung/Order.lean
7b9219964762cb542b25620253497f8947103837cffa4dd70d917cc1a98252e0  EntropicMadelung/QuadraticInstability.lean
907f921e6bcdca6d964ecc0aeb72fe5ad7462f42eb0024d8539418cf915c3641  EntropicMadelung/RotatingHorizon.lean
22b3330caa4e0f7e7eab84d340c5f49059509c4f62f0252cab62a73855806c2c  EntropicMadelung/Witness/AuxiliaryAction.lean
2b7996c5336da9ed4972c42efa3316f430aa9a9eb42d3eb9974a8894309663e6  EntropicMadelung/Witness/Basic.lean
5051bd0d6adeda756e9527fae7b866a89265fa2947ba9185ac8f439864c9587a  EntropicMadelung/Witness/FiniteResolutionEquilibrium.lean
27bc560d0c38d428c6a8ff33b9ca0844b90d74237fdbcc31e9856e18c3200094  EntropicMadelung/Witness/Order.lean
4451b854d420670fcebd5e17dad6f0ca9eab8ed5c7f488390bfd904adb8751c6  EntropicMadelung/Witness/QuadraticInstability.lean
cfa45bb88bccbd060bb8ef53e46d5cb36f0eaa3f2ff524ffae922a195adcac1f  EntropicMadelung/Witness/RotatingHorizon.lean
ecd34f052fb602390ba4867afee207e55707d40a585e7bbd9a6f63ef4cc3f02c  lakefile.toml
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean-toolchain
f0cb122fa20a7c838ed985a0d6d6b3d0f0e6b67afb30408dd00d4b635d976d16  lake-manifest.json
fde850d24186b6e99c8c0debd641fb3ab85198b109eb66f71a1fea02bd6ea1b3  .gitignore
000efea56ce17dab07b54ff883870a29d931ebba3dbef9019d7ce48d28bbc172  CLAIMS_LOCK.json
b09ae660b79d78649a37d70fce061da0e4c66041b2d61ff38e01a1f26744176b  receipts/axioms.tsv
5ea3e84f7941407e2ae3968cdffb81c932da09863f203c0fe215e0f7fe81cb95  receipts/i3_generate.json
39f0052bd54ab85de34ce7b090dd24f8af9ea9072c0170922657dc912d692d33  receipts/i3_rc.txt
a7b3d28ea73946470029c97990e2e278a1b4365db77882e25afb780150202918  receipts/i3_verify.json
15d89c066057b95fba405fd02bfd19c857d6c84a5d7638685428731b948279f4  receipts/lake_build.log
5ac755852593eb014a19b208f0c1161f04b9dfaa4590f6e59985d5589dff62e4  receipts/leanchecker.log
```

`SHA256SUMS` holds the same list plus this report. To repeat the gates, run each Lean command inside the host guard:

```text
lake build --wfail
lake env leanchecker --fresh EntropicMadelung < /dev/null
aletheia claims-lock verify EntropicMadelung --lock CLAIMS_LOCK.json --axioms --satisfiable-hypotheses lean
```
