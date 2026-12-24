## Summary

Adds `studies/higher-order-padic-divided-difference-walls/`: a self-contained, zero-dependency Pure-`Init` **Lean 4.36.0** formalisation (`import Init` only, zero Mathlib, `180` public theorems) paired with an exact integer/rational Python verification oracle (`29,132` checks across three execution modes) resolving two higher-order $p$-adic rigidity and cancellation problems:

1. **Complete Mod-$2$ Tree Classification, Step-$2$ Odd-Leaf Dichotomy, and Odd-Prime Obstruction (`Mod2TreeClassificationAndStep2Law.lean`, 98 public theorems):**
   - Proves `tree_classification_iff` and `leaf_and_fork_imp_cosets`: a polynomial $B \in \mathbb{Z}[x]$ preserves the exact step-$4$ nested tree Vandermonde valuation $v_2(M_T^{(4)}(a,b,c)) = W_4(T) + v_2(\Delta)$ across all finite ordered binary trees (and already across the single leaf and one two-leaf fork) if and only if $B \in C_1 \cup C_0$, where
     $$C_1 = 1 + x + x^2 + x^4(x+1)^4\mathbb{Z}[x] + 2\mathbb{Z}[x], \qquad C_0 = x + x^2 + x^3(x+1)^3\mathbb{Z}[x] + 2\mathbb{Z}[x].$$
   - Proves `orbit_classification_iff`: requiring additionally the odd-displacement orbit condition ($B(x) \equiv 1 \pmod 2$ for all $x$) uniquely selects $C_1$. Because $x^4(x+1)^4\mathbb{F}_2[x]$ is a differential ideal, $C_1$ strictly exceeds $1 + x + x^2 + x^4(x+1)^4\mathbb{F}_2[x^2]$ (witnessed by the non-square polynomial $1+x+x^2+x^5+x^9$, `B_nonsq_inC1`), whereas $B_{\mathrm{bad}} = 1 + x + x^2 + x^3(x+1)^3$ passes single leaves yet fails `fork(leaf, leaf)` at $(0, 2, 4)$ (`B_bad_fork_jump`, $\det = 2^9 \cdot 17057544865964825780476881$, $v_2 = 9 \ne 8$).
   - Proves `step2_dichotomy_iff` and `step2_even_universal_jump`: at step $2$, arbitrary independent-leaf trees over $C_1$ (or all over $C_0$) preserve exact valuation $v_2(M_T^{(2)}) = W_2(T) + v_2(\Delta)$ if and only if every leaf iteration count $n_\ell$ is odd; any single even leaf forces $2^{W_2(T)+1}\Delta \mid M_T^{(2)}(a,b,c)$ globally.
   - Proves `odd_prime_deriv_vanishes` and `odd_prime_impossibility`: for every odd prime $p \ge 3$, every step $p^s$ ($s \ge 1$), and every $B \in \mathbb{Z}[x]$, exact $p$-adic tree valuation fails already on $\{T_1, T_4\}$ via a fixed-point-free involution parity obstruction on $\mathbb{F}_p$.

2. **Higher-Order Bessel–Vandermonde $2$-Adic Rigidity, Universal Parity-Count Cutoffs, and Hensel Cancellation Walls (`HigherOrderBesselDividedDifferences.lean`, 82 public theorems):**
   - Proves `universal_same_parity_cutoff`: for every order $d \ge 1$, modulus $2^m$, and same-parity $(d+1)$-tuple, $2^m \mid P_j[u_0,\dots,u_d]$ for all $j \ge 2(d+m)$, sharp at $2(d+m) - 1$ (`cutoff_sharp_d2_m2`, `cutoff_sharp_d3_m4`, `cutoff_sharp_d4_m3`).
   - Proves the exact actual-Bessel Newton expansion (`bessel_newton_eq`) via Legendre's identity (`legendre`), establishing $\mathrm{oddPart}(N!)\,\Delta_d = 2x\, V_d\, W_d$ (`oddFact_mul_det3`, `oddFact_mul_det4`).
   - Proves global rigidity at order $d = 4$ (`bessel_d4_complete_rigidity`): for all 5-tuples and all $x \in \mathbb{Z}$, $v_2(\Delta_4) - v_2(V_4)$ equals $1 + 4v_2(x)$ ($2 \mid x$), $1$ (odd $x$, mixed parity), or $3$ (odd $x$, common parity), via the four-stage cascade $W_6 \equiv 0 \pmod 2 \to W_5 \equiv 0 \pmod 4 \to W_4 \equiv 4 \pmod 8 \to W_3 \bmod 16$.
   - Proves the general-$d$ even-$x$ threshold (`bessel_general_d_even_rigidity`): $v_2(x) = e \ge s_2(d)$ forces $v_2(2x W_d) = s_2(d) + de$ globally (covering all $d = 2^m$ for every even $x$).
   - Proves the complete six-regime rigidity and three-wall Hensel cancellation dichotomy at order $d = 3$ (`bessel_d3_five_rigid_regimes`, `hensel_lift_pow2`, `triangular_surj_mod_pow2`, `bessel_d3_hensel_wall_*`, `bessel_d3_unbounded_*`): five exact rigid regimes ($2+3e$, $5$, $1$, $2$, $4$) and three complementary cancellation walls (odd $x$ common parity with $\sum T_{n_i} \equiv x+1 \pmod 4$, odd $x$ with $\#\text{odd}=2$ and $\sum T_{n_i} \equiv 0 \pmod 4$, and $v_2(x)=1$ with odd $\sum T_{n_i}$) on which order-$4$ rigidity makes $W_3$ an exact $2$-adic isometry, lifting to actual Bessel indices $n_3 > \max(n_0,n_1,n_2)$ satisfying $2^{v_V + v_0 + k} \mid \Delta_3$ for every $k \in \mathbb{N}$ ($v_0 \in \{5, 3, 6\}$).

## Scope

Covers single-variable integral polynomials at steps $2, 4$ and odd prime powers $p^s$ for the tree laws, and orders $d = 3, 4$ plus the even-$x$ threshold $v_2(x) \ge s_2(d)$ at all $d \ge 1$ for Bessel–Vandermonde determinants; odd-$x$ classification at $d \ge 5$ remains open. Publication priority has not been independently verified.

## Verification

- **Lean 4.36.0** (`lean -DwarningAsError=true`, `import Init` only): both modules exit `0`, zero warnings, zero forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`).
- **Kernel replay:** `leanchecker -v` and `leanchecker --fresh` both exit `0` on both `Mod2TreeClassificationAndStep2Law` and `HigherOrderBesselDividedDifferences`.
- **Axiom audit (`CheckAxioms.lean`):** all `180/180` public theorems (`98 + 82`) depend only on a subset of `[propext, Classical.choice, Quot.sound]`.
- **Exact Python oracle (`verify_padic_higher_order_rigidity.py`):** byte-identical `ALL_PASS total_checks=29132` (`3,658` tree/odd-prime checks + `25,474` Bessel/Hensel checks, including negative boundary controls) across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`; AST audit confirms `0` `Assert` nodes, `0` `/` operators, `0` floats.
