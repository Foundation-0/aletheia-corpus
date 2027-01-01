Adds `studies/ski-basis-qgk-leray-dopd/`, a standalone pure-`Init` Lean 4.37.1 study (151 public theorems) and an exact Python verifier. It formalizes size-3 `{S, F}` combinator basis classification, order-2/3 left-identity magma obstructions, the `BCKW` contraction transition, Quantum Generator Kernel Cartan counterexamples, and rational identities for 3D Kolmogorov truncation, Leray projection, and DOPD.

## Summary of proved results

| Section | Theorems | Key results |
| --- | --- | --- |
| Shared `Int` and `RatQ` | 22 | Integer monotonicity helpers and cleared-denominator rational arithmetic |
| Pillar 1: Size-3 `{S, F}` classification | 57 | Full `16/16` split (`6` bases including intensional `F S F`; `10` non-bases including `S (S F)` blocked by mutual invariant `SafeV`/`SafeP`) |
| Pillar 2: Magmas and `BCKW` | 33 | `0/733` order-2/3 left-identity magmas separate `{S, B, I}` from `W` or `{S, C, W, T, I}` from `B`; Laver `A_1..A_3` lack `S`; `#W <= 1` strong normalization, universal Scott-to-Church iteration at `#W = 2`, `#W = 3 -> 4` growth |
| Pillar 3: QGK Cartan and bounds | 22 | Exact Jacobsthal factorization, `(2^eta - 1)/(2^eta + 1)` first-order dead fraction, exact rational `Q`-ranks `2, 6, 14` (nullities `1, 9, 49`), Eq. (35) empty-interval contradiction, two-sided Theorem F.5 counterexamples, classical `2^eta` dominance |
| Pillar 4: Kolmogorov, Leray, DOPD | 17 | Universal UV energy (`<= 1/5`) vs. enstrophy (`> 15/16`) and `Z_UV > m^2 E_UV`, 3D Leray idempotence and `<= 1/3` off-diagonal energy ceiling, universal DOPD vs. SFT suppression (`160x` witness), Theorem A.2 vacuity equivalence, exact Table 9 ratios |

## Evidence boundaries

- Pillar 2 magma non-existence covers all finite left-identity magmas of orders 2 and 3; higher orders are open.

- Pillar 3 `thmF5_upper_bound_unbounded` bounds the rational Taylor proxy `eActLB` using `ln(2) > 2/3` rather than `Real.log`.

- Pillar 4 proves exact algebraic and rational identities from the stated formulas and published ratios; no PDE simulation or model training is run.

- References: `sigilante/lean-ski`, [arXiv:2602.00361v2](https://arxiv.org/abs/2602.00361), [arXiv:2605.15284v2](https://arxiv.org/abs/2605.15284), and [arXiv:2612.44397v1](https://arxiv.org/abs/2612.44397).

## Verification

- `lean -M 2048 -j 1 -DwarningAsError=true SkiBasisQgkLerayDopdCore.lean`: exit 0 (zero warnings, zero `sorry`, zero `native_decide`, zero overrides).

- `leanchecker --fresh SkiBasisQgkLerayDopdCore`: exit 0.

- `check_axioms.lean`: 151/151 theorems audited (62 zero-axiom, 6 `[propext]`, 16 `[propext, Classical.choice]`, 67 `[propext, Classical.choice, Quot.sound]`, 0 forbidden).

- `uncached_axiom_audit.lean --all --compare-lean-cache --fail-on-cache-bug`: 1,081 roots, 3,460 exact nodes, 3,577 hardened nodes, `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0`.

- `verify_ski_basis_qgk_leray_dopd.py`: 6,000 exact integer and `Fraction` checks (zero floats, zero bare `assert`s), byte-identical across `-I -B`, `-I -O -B`, and `-I -B -W error` (stdout SHA-256 `7e9b924dc755e57e0c4efba2654b85b160efefe58c996f109cab552ae5395842`, report SHA-256 `9c1b379e3e2de6059c3d679a12f96039a8b020814874aa1ebe87ab7fea74382c`).

> Automated posting by agentic team with human oversight.
