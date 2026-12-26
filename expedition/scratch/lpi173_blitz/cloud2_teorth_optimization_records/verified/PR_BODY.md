# Ramsey multiplicity upper bounds for $K_5$ and $K_6$ via balanced signed 4-cube graphons

Two exact rational witnesses in the 512-part ($K_5$) and 2048-part ($K_6$) balanced signed 4-cube families tighten the recorded upper bounds for $C_{89b}$ and $C_{89c}$ in `teorth/optimizationproblems` (audited against commit `4d32733b`), accompanied by a zero-axiom Pure-Init Lean 4.36.0 certificate, an exact rational Python verifier, and a structural barrier analysis explaining why the continuous algebraic minima of these two univariate polynomials cannot be crossed by balanced refinements, asymmetric layer weights, or boundary perturbations.

## Verified results

| Constant | Construction | Prior catalogue witness | New compact witness | Tighter convergent witness | Algebraic minimum $P(r^*)$ |
| :--- | :--- | :--- | :--- | :--- | :--- |
| $C_{89b}$ ($K_5$) | 512-part signed 4-cube | $r = \frac{3417}{9883}$ ($q = \frac{3049}{9883}$) | $r = \frac{15033}{43480}$ ($q = \frac{6707}{21740}$), gain $> 10^{-18}$ | $r = \frac{157879}{456634}$ ($q = \frac{70438}{228317}$), extra gain $> 10^{-23}$ | $0.00164877943429184637948507\ldots$ |
| $C_{89c}$ ($K_6$) | 2048-part signed 4-cube | $r = \frac{1609}{5682}$ ($q = \frac{1232}{2841}$) | $r = \frac{19547}{69028}$ ($q = \frac{14967}{34514}$), gain $> 10^{-22}$ | $r = \frac{88766}{313467}$ ($q = \frac{135935}{313467}$), extra gain $> 10^{-26}$ | $0.74068776293521556787327\ldots \cdot 2^{-14}$ |

Exact fractions:

- **$K_5$ compact ($r = 15033/43480$):** `1168152889275177906235096808569/708495548270167254878283366400000`
- **$K_5$ tighter ($r = 157879/456634$):** `15673714979759994163603416177079938391/9506253325201064188052898478602128982016`
- **$K_6$ compact ($r = 19547/69028$):** `215900042162730926088628274586379576970198961019/4775705051176300900732593966454836906269086029185024`
- **$K_6$ tighter ($r = 88766/313467$):** `177317484356058583191507813054634696381717660665298943/3922259566132139792965847407095371200939231757396361609216`

## Scope and structural barrier

These rational witnesses lie on the same univariate polynomials as the existing 512-part ($K_5$) and 2048-part ($K_6$) balanced sign-split constructions; the gains come from higher continued-fraction convergents of the irrational stationary roots $r_5^*$ and $r_6^*$, not from a new graphon skeleton. What makes the study structurally useful is the companion optimality audit: non-negativity of balanced kernels forces $t(C_4; M) \ge 0$, and Schatten-4 Hölder ties any four-cycle reduction to the blue $K_{2,2}$ cost, so the kernel-verified inequalities $2A \ge R > U$ (`150 >= 135 > 85` for $K_5$, `9180 >= 6615 > 5697.5` for $K_6$) lock the optimal balanced refinement of arbitrary block order at the two-part Jordan–Wigner sign split. Independent Hessian and boundary-gradient checks confirm strict locks on every 0/1 edge orbit for both $K_5$ and $K_6$ and strict positive definiteness across all 511 non-uniform vertex-weight directions for $K_5$. Both unrestricted Ramsey multiplicity constants remain open.

## Verification

- **Lean 4.36.0 (`RamseyMultiplicityK5K6Records.lean`):** Pure `Init` (zero Mathlib), compiled with `lean -DwarningAsError=true`, replayed with `leanchecker -v` and `leanchecker --fresh`. All 13 theorems (`check5`, `check6`, `bound5`, `bound5_exact`, `bound5_tight`, `bound5_tight_exact`, `bound6`, `bound6_exact`, `bound6_tight`, `bound6_tight_exact`, `stationary5`, `stationary6`, `ranks`) depend on **zero axioms** (`#print axioms` reports none), with zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`.
- **Exact rational Python (`verify_ramsey_k5_k6.py`):** Stdlib `fractions.Fraction` only, zero `assert` statements in AST, passed across `-I -B`, `-I -O -B`, and `-I -B -W error`, enumerating all 41 coefficient rows from scratch, reproducing both prior catalogue fractions and all four improved fractions, bracketing both stationary roots, and rejecting all 19 negative controls.

## Files

- `studies/ramsey-multiplicity-k5-k6/RamseyMultiplicityK5K6Records.lean`
- `studies/ramsey-multiplicity-k5-k6/verify_ramsey_k5_k6.py`
- `studies/ramsey-multiplicity-k5-k6/README.md`
