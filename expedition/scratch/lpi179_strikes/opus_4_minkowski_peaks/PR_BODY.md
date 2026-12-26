## Summary
Adds `studies/m-adic-minkowski-peaks-and-padic-period-law/`, a pure-`Init` Lean 4.36.0 formalization and exact-integer verification suite establishing:

- **Weighted Davenport / Lonely-Runner Duality Bridge & Infinite $m$-Adic Minkowski Peak Family** (`MinkowskiPeaks.lean`, 60 named theorems):
  - Proves the exact CRT/SNF duality bridge between the $K$-method quantity $\mu(n, R, R+1)$ and the weighted Davenport constant $D_q(C_n^R)$.
  - Proves the infinite $m$-adic cube-tiling equality $\mu(m^{R+1}, R, R+1) = m^R$ ($\forall m \ge 2, R \ge 1$) with $D_{m^R}(C_{m^{R+1}-1}^R) = R + 1$ and $D_{m^R}(C_{m^{R+1}}^R) = R + 2$.
  - Proves the universal divisor ceiling $\mu \le \lfloor d/2 \rfloor (n/d)$, all-rank ($R \ge 2$) isolated dyadic peaks at $n = 2^{R+1}$, and the rank-two ternary peak $D_9(C_{26}^2) = 3,\; D_9(C_{27}^2) = 4,\; D_9(C_{28}^2) = 3$.
- **Unconditional Odd-Prime $p$-Adic Period Law Including $p \mid c$** (`PadicPeriodLaw.lean`, 42 named theorems):
  - Formalizes the Fermat's Little Theorem cancellation $x - x^p \equiv 0 \pmod{p}$ showing $F(x) \equiv x + p a_0 \pmod{p^2}$ unconditionally for all $c \in \mathbb{Z}$, separating the 1-point ergodic period law (no $p \nmid c$ hypothesis required) from higher-point Vandermonde valuation rigidity.

## Verification
- **Lean 4.36.0 (`Init`-only, zero Mathlib):** `./verify_lean.sh` exit 0 (`lake build` 7 jobs; 102 named theorems across `MinkowskiPeaks.lean` and `PadicPeriodLaw.lean`; `CheckAxioms.lean` audited 494 compiled declarations using only `[propext, Classical.choice, Quot.sound]`; `leanchecker -v` and `leanchecker --fresh` PASS on both modules; 0 `sorry`, 0 `axiom`, 0 `native_decide`).
- **Independent Exact-Integer Oracle (`verify.py`):** 932,152 exact integer checks (`0` floats, `0` bare `assert`s), 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) exit 0 and byte-identical (SHA-256 `4913ffac350cccafd6b1c63d1aaebdbebe31b2db3c3924be6c9f2ad0b65eb27d`).

## Scope & Attribution
Formalizes the exact arithmetic and lattice-duality proofs alongside prior-art notes referencing Qureshi–Costa / Campello et al. ($\ell_\infty$ perfect codes / cube tilings) and Anashin's $p$-adic ergodic polynomial theory.
