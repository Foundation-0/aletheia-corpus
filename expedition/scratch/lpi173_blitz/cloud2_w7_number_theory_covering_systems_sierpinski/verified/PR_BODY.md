## Exact valuation of arbitrary three-row minors

For the translated cubic orbit $x_n=u+r_n$ with $r_0=0$ and $r_{n+1}=ar_n^3+br_n^2+cr_n+d$, let $(m,s,t,w)=(v_2(d),v_2(c),v_2(b),v_2(u))$. Under $bcdu\ne0$, $0<s<m+t$, $t<m$ and $w<m$, the three-row Hankel minor on any $0\le i<j<k$ satisfies

$$
v_2(D_{ijk})=3m+(2i+j)s+t+w.
$$

The law gives nonvanishing for arbitrary row spacings. The three orbit differences in the determinant factorisation account for $3m+(2i+j)s$, while the residual has valuation $t+w$. Neither the final row index nor the cubic coefficient affects the valuation. Four concrete counterexamples show that each strict inequality is individually necessary for the universal formula.

## Verification

- [CubicOrbitHankel2Adic.lean](cubic_orbit_hankel_2adic/CubicOrbitHankel2Adic.lean) proves the formula in `Cubic.law` and the boundary failures in `Cubic.boundaries`. All 15 named theorems compile with Lean 4.36.0, `Init` only and warnings as errors. Ordinary and fresh kernel replay pass. Every axiom set is a subset of `[propext, Classical.choice, Quot.sound]`.
- The independent [exact verifier](cubic_orbit_hankel_2adic/verify.py) expands the determinant directly over signed integers. It passes 15,300 positive cases and four boundary controls in each of the three execution modes, with byte-identical stdout.

Publication priority remains unverified.
