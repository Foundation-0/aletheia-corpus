# Strike 5 Verification Receipt: Cross-Domain Exact-Operator Unification and Obstructions

This receipt records the machine-checked unification and separation theorems across Alpöge and Buckmaster's self-similar 3D Navier-Stokes blow-up proof, Alpöge's absolute shtuka definitions, the P1+P2+P4 cluster-collapse engine, and the continuum resolution-horizon model.

## Positive Shared Bare-Operator Theorems (Lean 4.37.1)

- **Certificate-to-P124 equivalence:** Mapping $(K_{\mathrm{tot}}, c_r)$ to $(\omega,\gamma,\varepsilon)=(1, 1/K_{\mathrm{tot}}, c_r)$ proves $1-\vartheta = K_{\mathrm{tot}} M$, $\vartheta<1 \leftrightarrow M>0$, and `size` $\leftrightarrow B_{\mathrm{lin}}/M \le \rho$.

- **Quadratic P124 trapping dichotomy:** $M d \le B_{\mathrm{lin}} + \kappa_2 d^2$ traps iff $4\kappa_2 B_{\mathrm{lin}} \le M^2$ (continuum critical ceiling $\delta \le 4/81$ at $r_0=10/81$) and contracts by $1/2$ on $[0, 2B_{\mathrm{lin}}/M]$ under $8\kappa_2 B_{\mathrm{lin}} \le M^2$.

- **Stage-13 pre-congruence and azimuthal cutoff:** Rational midpoint pre-congruence isolates quadratic remainder $-(g-fP_0)^2/(A_0+f)$ (recovering pivot $7\cdot 2^{-56}>0$ lost in float64); azimuthal Dirichlet gain forces nonnegativity for $|n_\theta|\ge 6$ at $c=3/50$.

- **Scratch-profile gate and scaling conservation:** 48-box closure holds iff $\|U_f^\top U_f-I\|_F<1$ and $4 Q_j E_{\mathrm{defect}}(\rho) \le (s_j-\mathrm{dev}_j)^2$; exact conservation $2\gamma_{\mathrm{dil}}(\alpha)+\gamma_{L^2}(\alpha)=1/\alpha$ isolates $\{\alpha=1\}\cup(1, 5/4)$ ($\alpha=501/500 \mapsto (42/167, 248/501)$).

## Formal Separation Obstructions (`OBSTRUCTION_PROVED` / `NO_FORCED_LINK`)

- **O1 and O2 (Scale group and advection):** Discrete cyclic $\gamma^{\mathbb{Z}}$ ($\gamma>1$) misses $(1,\gamma)$, making `ShtukaCondition.modification` vacuous, and compact log-scale support kills periodic DSS profiles. `JetFiltration` degree $c(Q)-c(P)$ sums to $0$ on compact support, whereas $2\kappa_2 uv \ne 0$ and $4\kappa_2 B_{\mathrm{lin}}>M^2$ destroy trapping.

- **O3 and O4 (Dissipation and Lions wall):** Viscous decay $4^{-(k+1)}$ refutes conservative lifts and every bounded left inverse outside finite-rank Riesz subspaces ($\le 4^{K_{\mathrm{rank}}}$). For $\alpha \ge 5/4$, $\gamma_{L^2}(\alpha) \le 0$ blocks finite-energy spatial cutoff localisation.

## Verification Gates and Scope Boundary

- **Lean 4.37.1 (`DilationDefectCoercivityUnification.lean`):** 1,420 lines, `import Std` only, 0 Mathlib, 63 theorems (101 declarations), 0 `sorry`, 0 custom axioms, 0 `native_decide`; `lean -o` `RC=0` and `leanchecker --fresh` `RC=0` under K-06 `--pool lean`.

- **Dual 0-shared-code R4 verifiers:** `verify_carbon_unification.py` (8,899 checks, 12/12 fault kills, stdout `685d7720032fdc60c499f568aabc20cdb9b03b43b99c7162c9a76ec51d994efe`) and `verify_carbon_unification_independent.py` (1,469 `QNum`/DVR checks, 14/14 tamper kills, stdout `490e9d1087c4533f66d23a25c84ec19fcb60173deca7308af1698ca7daa3bb60`), byte-identical across 3 modes (`0` floats, `0` `assert`s).

- **Monograph and scope (`CARBON_UNIFICATION_AND_OBSTRUCTION_MONOGRAPH.md`):** 230 lines, `verify_apros_gate.py --dupes --strict` PASS (`0` errors, `0` warnings). Proves unconditional bare-operator and rational-certificate theorems; does not replay the external 1.36 TB H200 interval dataset.
