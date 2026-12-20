## Summary

Adds `studies/grand-convergence-universal-obstructions/`: two self-contained Pure-`Init` Lean `v4.36.0` modules (168 public theorems, zero Mathlib) and an independent exact-integer Python verification oracle establishing two sharp cross-domain master theorems:

1. **Universal Artin–Schreier $p$-Adic Tree-Difference, $(p+1)$-Vandermonde & Hensel Isometry (`ArtinSchreierPAdicTrees.lean`, 99 public theorems):**
   - Proves the exact `iff` uniqueness classification over $\mathbb{F}_p[x]$ for every prime $p \ge 2$: degree-$\le p$ polynomials have constant unit derivative mod $p$ and no roots in $\mathbb{F}_p$ precisely when $G(x) \equiv a_0 + c(x - x^p) \pmod p$ ($p \nmid a_0, c$; $(p-1)^2$ of $p^{p+1}$ classes, uniquely forcing $1+x+x^2$ at $p=2$).
   - Proves the universal nonlinear $p$-adic lifting lemma with the sharp phase transition $r_0(p) = 2$ ($p = 2$) vs $r_0(p) = 1$ (every odd prime $p \ge 3$), tree-shape invariance $D_T(x) = p^{W_p(T)}(U(T) B_p(x) + p Q_T(x))$ for arbitrary binary trees and leaf perturbations, exact $(p+1) \times (p+1)$ generalized Vandermonde and orbit determinant valuations via a Pure-`Init` matrix determinant + synthetic divided-difference engine, and exact coset shifted isometry $v_p(D_T(u+pz)-D_T(u+pw)) = W_p(T)+1+v_p(z-w)$ with constructive unique Hensel lifting modulo $p^k$.
   - Certifies sharp boundary controls: $p=2, r=1$ fails ($\det = -1408$, $v_2 = 7 > 6$), $p=3, r=1$ succeeds ($v_3 = 3$), and non-Artin–Schreier $1+x+x^3$ vanishes at $x=1 \pmod 3$.

2. **Universal Curvature-Moment Obstruction Master Theorem (`CurvatureMomentObstruction.lean`, 69 public theorems):**
   - Unifies exact Krein centered-Gram and Schoenberg negative-type identities, the two-regime box-and-energy centered-Gram master ceiling $r B^2 T_2(A) \le Q(n r B^2 - Q)$ (sharp phase transition at $r B^2 = 2 D^2$), and arbitrary-order rectangular Schatten-4 / 4-cycle Hölder and AM-GM locks $(\operatorname{tr}(A_1 A_2 A_3 A_4))^4 \le \prod_k S_4(A_k)$ and $4|\operatorname{tr}(A_1 A_2 A_3 A_4)| \le \sum_k S_4(A_k)$.
   - Derives four cross-domain specialisations directly from the master inequalities: (i) entry-capped Hilbert-Book spectral obstructions recovering $n(r-1) > 2r^2$ and $n \ge \max(9, 2r+3)$ at $B = D, \lambda = 2$ while strictly improving lower bounds whenever $B < D$ (e.g. $n \ge 17$ vs $11$ at $r = 4, \lambda = 2, D^2 = 2B^2$); (ii) exact Plotkin and constant-weight Johnson coding bounds; (iii) the general-order balanced non-negative graphon 4-cycle barrier with exact 2-part sign-split tightness and signed failure control (`C4 = -240`); and (iv) exact integer Welch coherence, Sidorenko $K_{2,2}$ closed-4-walk, and centered-Gram fourth-moment bounds.

## Scope

Module 1 classifies degree-$\le p$ polynomials modulo primes $p$; higher-degree Frobenius families and composite moduli remain outside scope. Module 2 proves exact integer matrix inequalities over finite dimensions; continuous graphon limits and matching upper-bound constructions are separate.

## Verification

- **Lean `v4.36.0` (`lean -DwarningAsError=true`):** exit 0 on both `ArtinSchreierPAdicTrees.lean` and `CurvatureMomentObstruction.lean` (`import Init` only, zero Mathlib).
- **Kernel replay:** `leanchecker -v` and `leanchecker --fresh` pass (exit 0) on both modules.
- **Axiom & keyword audit (`CheckAxioms.lean`):** all 168 public theorems depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`; zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, or `opaque`.
- **Independent exact-$\mathbb{Z}$ Python oracle (`verify_grand_convergence.py`):** 16,127 positive checks and 16 negative controls; zero AST `Assert` nodes, zero floats, byte-identical output across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
