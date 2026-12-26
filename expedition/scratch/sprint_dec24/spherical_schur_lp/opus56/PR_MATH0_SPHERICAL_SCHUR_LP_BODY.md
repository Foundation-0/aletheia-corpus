# Spherical determinants: Woodbury-Schur duality, quotient-LP slack, and obtuse spectral sandwiches

This pull request adds [`studies/spherical-schur-lp/`](studies/spherical-schur-lp/README.md), containing the theoretical analysis (`SPHERICAL_SCHUR_LP_THEOREM.md`), two Lean 4.36.0 formalizations (`SphericalSchurLPTheorem.lean` and pure-Init `GeneralSphericalLPGap.lean`), and two exact rational oracles (`verify_theorem_oracle.py`, `verify_general_dk_gap.py`).

The study links $\det(I_N + \lambda G) = \det(I_d + \lambda S)$ for unit configurations $u_1, \dots, u_N \in S^{d-1}$ to Delsarte pair-distribution certificates, obtuse spectral majorization bounds, and the exact general $(d, k)$ spherical-simplex integrality gap.

## Main results

Let $G = U^\top U$ be the Gram matrix, $S = U U^\top$ the frame operator, $m = N/d$, and $\tau = 1 + \lambda m$.

- **Woodbury-Schur block calculus (Theorem 1):** Equivalence of characteristic polynomials $e_r(G) = e_r(S)$, multi-block Schur chain rule, Fischer inequality, leave-one-out resolvent trace minimum at $S = mI$, and water-filling optimal target block construction.

- **Quotient-LP pinch and deficit (Theorem 2):** Any Delsarte polynomial $f = \sum c_k P_k$ ($c_2 > 0$, $c_k \ge 0$ for $k \ne 0, 2$, $f(g_{ij}) \le 0$ for $i \ne j$) bounds $\|S - mI\|_F^2$ and pinches $\det(I_N + \lambda G)$. On the domain, $\log((1+\lambda m)^d / \det(I+\lambda G)) \ge \lambda^2 \|S - mI\|_F^2 / (2\tau^2 \max(1, \max_i (1+\lambda \mu_i)/\tau))$.

- **Coherence sandwich (Theorem 3):** For $|g_{ij}| \le s$ ($i \ne j$), $\det(I_N + \lambda G)$ is lower-bounded by a two-level product; equality holds for equiangular tight frames (ETFs), $N=d$ regular codes, and any ETF minus one vector.

- **Obtuse spectral sandwich and multi-block chain (Theorems 4 and 5):** For obtuse vectors ($g_{ij} \le 0$, $i \ne j$) with $N = d + k$ ($1 \le k \le d$), $\operatorname{spec}(S)$ lies in majorization order between $k$ balanced orthogonal regular simplices and $\lfloor N/2 \rfloor$ orthogonal antipodal pairs, with equality characterizations on both sides and an extension to $k$ obtuse blocks.

- **Rank versus all-degree LP gap (Theorem 6):** At $(d, N, s) = (3, 5, 0)$, the pair LP of every degree yields $\operatorname{tr} S^2 \ge 25/3$ while the true minimum frame potential is $17/2$ (gap $1/6$).

- **General `(d, k)` gap (`GeneralSphericalLPGap`):** For $N = d + k$, $d = qk + \rho$ ($0 \le \rho < k$), $\Delta_{\mathrm{LP}}(d, k) = \frac{\rho(k-\rho)}{d q (q+1)}$ (`= 0` iff $k \mid d$, $\Delta_{\mathrm{LP}}(3m, 2m) = m/6$). Every positive partition $d = \sum r_i$ obeys $F_{\mathrm{part}} - F_{\mathrm{bal}} = \sum \frac{(r_i-q)(r_i-q-1)}{r_i q(q+1)} \ge 0$ (`= 0` iff $|r_i - r_j| \le 1$).

## Novelty scope (`N0` / `N1` / `N2`)

Labels separate classical results (`N0`: Sylvester/Woodbury/Fischer, Welch, Delsarte, Rankin/Kuperberg), new combinations (`N1`: LP pinch, $N > d$ window, Schur-chain union bound), and results absent in a bounded search (`N2`: Theorem 4 majorization and equality, Theorem 6 all-degree LP gap at $(3, 5, 0)$ and general $(d, k)$ partition optimality formula). Priority beyond this search requires specialist review.

## Verification and explicit limits

| Component | Verified scope | Explicit exclusions and limits |
|---|---|---|
| `SphericalSchurLPTheorem.lean` (`90` thms, `0` sorry) | Lean `v4.36.0` (13 targeted Mathlib modules, `fc4f59e5`), `lean -DwarningAsError=true` (`6s`), `VerifyAxioms.lean` (`90/90` within `[propext, Classical.choice, Quot.sound]`, `axiom_audit.log`), `leanchecker --fresh` (`359s`, exit `0`) | `block_chain`, `block_fischer` (inequality only), and `resolvent_trace` assume $\lambda \ge 0$; degree $\ge 3$ zonal terms require `hr`; T4 full majorization, T3/T4 equality, and T6 LP solution are proved only in `SPHERICAL_SCHUR_LP_THEOREM.md` |
| `GeneralSphericalLPGap.lean` (`30` thms, `0` sorry) | Pure-Init Lean `v4.36.0` (`0` Mathlib imports), `lean -DwarningAsError=true` (`1.96s`), `leanchecker --fresh` (`50.14s`, exit `0`), `general_dk_gap_axioms.out` (`13/13` within `[propext, Classical.choice, Quot.sound]`) | Algebraic gap and partition optimality over positive integer tuples; geometric realization by obtuse frames uses the simplex-block construction |
| `verify_theorem_oracle.py` & `verify_general_dk_gap.py` | Exact `int`/`Fraction`/`Q(sqrt 5)` oracles (`7,524` + `820`/`914`/`50` checks, `0` asserts), 3-mode deterministic Python PASS (`40cff33317fdbf7c2beab4e53a4ca2729cfa5bb5b921767da1fe33c434bcf38e`, `d2a274020a73`) | Finite instance verification supports rather than replaces the continuous and all-degree proofs |

```sh
cd studies/spherical-schur-lp
sha256sum -c SHA256SUMS
python3 -I -B verify_theorem_oracle.py
python3 -I -B verify_general_dk_gap.py
```

> Automated posting by agentic team with human oversight.
