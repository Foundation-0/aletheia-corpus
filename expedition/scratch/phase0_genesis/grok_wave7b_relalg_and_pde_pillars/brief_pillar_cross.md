# Worker Brief: `pillar-cross-miner` (Exact Rational MHD/Boussinesq Schur-Inertia + Stepanov Pillar Intersection)

You own `pillar_intersection/` in Swarm AC (`grok-phase0-wave7b-i1-relalg-and-pde-pillars`).
Write ONLY exact zero-dependency Python (`int`, `fractions.Fraction`, ZERO bare `assert`s).

## Two Concrete High-Value Tasks
1. **Exact Rational (`Fraction`) 3D MHD & 3D Boussinesq DSS Monodromy & Block-Schur Certification Engine:**
   - Earlier floating-point eigensolver verification (`grok_u3_dss_glide_transfer/mhd_dss_monodromy_engine.py`) failed R4 because of a floating-point `eigensolver_complex_block` mismatch (`rho=1.16157731` vs `0.943398113`)!
   - Build a **100% EXACT RATIONAL (`fractions.Fraction`) certification engine** `pillar_intersection/exact_mhd_boussinesq_schur.py` (ZERO floating-point rounding drift!) that certifies:
     - Exact discrete $R^*$-equivariant glide-monodromy blocks for 3D viscous MHD ($\varepsilon_u = +1, \varepsilon_B \in \{\pm 1\}$), 3D Hall-MHD ($\varepsilon_u = +1 \wedge \varepsilon_B = \det R^*$), and 3D Boussinesq!
     - Exact **block-Schur complement & Sturm/Sylvester inertia certificate** (`Fraction` LDL^T factorization with exact pivot sign counts!) proving strict positive-definiteness / coercivity of the coupled fluid-magnetic / fluid-buoyancy Hessian without ANY floating-point eigensolver!
     - Also diagnose the exact root cause of why `grok_u3_dss_glide_transfer/mhd_dss_monodromy_engine.py` failed its `eigensolver_complex_block` test (inspect it read-only!) and document the exact rational fix!
2. **Exact Algebraic Pillar Intersection (PDE Coercivity Schur Complements $\cap$ Stepanov/Sylvester Resultant Matrices):**
   - Compare exact block-Schur inertia / rank-drop obstructions in discrete DSS PDE coercivity matrices against exact integral Hankel / Sylvester / Stepanov interpolation matrices (from arithmetic $abc$/Roth/Mordell auxiliary constructions) using pure coordinate-free exact linear algebra (`Fraction` & `int` SNF).
   - Identify ONLY genuine, non-tautological shared structural theorems (e.g., exact Schur-complement rank-1/rank-2 coercivity-loss walls or exact determinant-divisibility laws under symmetry twists) — zero vague analogies!

## Deliverables
- `pillar_intersection/exact_mhd_boussinesq_schur.py` (ZERO bare `assert`s, exact `int`/`Fraction`, passes R4 3/3!).
- `pillar_intersection/PILLAR_INTERSECTION_REPORT.md` (including exact diagnosis of the Swarm U complex-block bug + exact rational MHD/Boussinesq certification receipt). Tag `@lean-relalg-and-schur` and `@ac-guillotine-r4`!
