# Brief: Pure-Init Lean 4.37.1 Builder — Algebraic Orders in Silicon (`AlgebraicOrderRns.lean`)

You are `u2-lean-silicon-nt` in `grok-u2-silicon-number-theory`. Formalize the mathematical heart of **U-2 Literal Number Theory in Silicon** in pure-`Init` Lean `4.37.1`!

## MANDATORY TECHNICAL DISCIPLINE
- **PURE-`Init` LEAN `4.37.1` ONLY!** Zero `Mathlib`, zero external packages, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`, ZERO internal codenames (`LPI`/`SOP`/`ASTRA`/`grok`)!
- **SAVE-EARLY INCREMENTAL CORE:** Within your FIRST 15 tool turns, save a compiling core `lean/AlgebraicOrderRns.lean` (15–20 substantive theorems) and verify compilation via:
  `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --wait 120 --exec -- bash -c 'lean -o /tmp/aorns_test.olean lean/AlgebraicOrderRns.lean'`
  **PERMANENT BAN:** NEVER invoke `leanchecker --help` or `leanchecker -h` (17.7 GiB OOM bug in Lean 4.37.1)!
- Expand iteratively to 55–80 substantive theorems with ZERO tautologies or vacuous hypotheses!

## MATHEMATICAL TARGETS
1. **Gaussian Integers $\mathbb{Z}[i]/(p)$ Split vs Inert Channel Theorem:**
   - Formalize `GaussInt`, ring operations, norm `N(a+bi) = a^2 + b^2` (multiplicativity), and for ANY modulus $p$ with $s^2 \equiv -1 \pmod p$ (split primes $p \equiv 1 \pmod 4$) and `inv2` ($2 \cdot \mathrm{inv2} \equiv 1 \pmod p$), prove the FULL **two-sided ring isomorphism** $\mathbb{Z}[i]/(p) \cong (\mathbb{Z}/p\mathbb{Z})^2$ (`toSplit_mul`, `fromSplit_toSplit`, `toSplit_fromSplit`)!
2. **Eisenstein Integers $\mathbb{Z}[\omega]/(p)$ ($\omega^2 + \omega + 1 = 0$) Split Ring Isomorphism:**
   - Formalize `EisInt` (`a + b \omega`), ring operations, norm `N(a + b\omega) = a^2 - ab + b^2` (multiplicativity!), and for ANY modulus $p$ with primitive cube root $\rho^2 + \rho + 1 \equiv 0 \pmod p$ and $(2\rho + 1)$ invertible mod $p$, prove the FULL two-sided ring isomorphism $\mathbb{Z}[\omega]/(p) \cong (\mathbb{Z}/p\mathbb{Z})^2$!
3. **Wedderburn–Lagrange Quaternion Isomorphism $\mathcal{H}(\mathbb{Z})/(p) \cong M_2(\mathbb{Z}/p\mathbb{Z})$ WITH EXPLICIT TWO-SIDED INVERSE (ALL ODD PRIMES!):**
   - Formalize `QuatInt` (Lipschitz quaternions) and `Mat2Int` ($2 \times 2$ integer matrices), quaternion norm multiplicativity (Euler's 4-square identity!), noncommutativity (`i*j = k ≠ -k = j*i`), AND given ANY odd modulus $p$ with $a^2 + b^2 \equiv -1 \pmod p$ and $2 \cdot \mathrm{inv2} \equiv 1 \pmod p$:
     - Define `quatToMat2 p a b` and explicit inverse `mat2ToQuat p a b inv2`;
     - Prove **multiplicative homomorphism** `quatToMat2_mul` (componentwise mod $p$);
     - Prove **BOTH inverse laws** `mat2ToQuat_quatToMat2` and `quatToMat2_mat2ToQuat` (mod $p$)!
     - Prove **determinant = reduced norm**: `det (quatToMat2 p a b q) ≡ q.norm (mod p)`!
4. **Hurwitz Maximal $D_4$ Order $\mathcal{H}_{\mathrm{Hurwitz}}$ Closure & Split-Quaternion $\mathrm{Cl}_{2,0}(\mathbb{Z})/(p) \cong M_2(\mathbb{Z}/p\mathbb{Z})$:**
   - Formalize doubled-coordinate Hurwitz quaternions (`2q \in \mathbb{Z}^4` with all 4 coordinates having the same parity mod 2!), prove closure under addition, multiplication, conjugation, and exact integer norm `N(q) = (x^2+y^2+z^2+w^2)/4 \in \mathbb{Z}`!
   - Formalize split-quaternions $\mathrm{Cl}_{2,0}$ (`e1^2 = 1, e2^2 = 1, e1 e2 = -e2 e1`) and prove its unconditional two-sided ring isomorphism $\mathrm{Cl}_{2,0}(\mathbb{Z})/(p) \cong M_2(\mathbb{Z}/p\mathbb{Z})$ for EVERY odd modulus $p$ (using ONLY `inv2`, NO `a^2+b^2=-1` witness needed!)!
5. **Channel-Count & Speedup Inequalities:** Prove exact algebraic channel counts (`2` vs `3` vs `4` for Gaussian/Eisenstein; `8 N^3` vs `16 N^3` for Quaternions/Hurwitz/Clifford $\mathrm{Cl}_{2,0}$; `512 N^3` vs `4096 N^3` = exact `8x` for $\mathrm{Cl}_{0,6} \cong M_8$).

Hand off to `@u2-auditor-r4` as soon as core compiles and again when full module is ready!
