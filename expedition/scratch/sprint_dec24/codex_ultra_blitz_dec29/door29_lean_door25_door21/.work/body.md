## Door 25 · exact witnesses and unrestricted lower bounds

[Products.lean](lean_project/Door29/Products.lean) defines the targets independently of the witness columns. It uses the interleaved Zorn order `(a,b,u₁,v₁,u₂,v₂,u₃,v₃)`, the seven oriented Fano lines, and Cayley–Dickson multiplication with last basis element `−kl`.

| Scheme | Target | Terms | Coefficients | Clearing factor D | Equations | Theorem in `Door25` |
|---|---|---:|---|---:|---:|---|
| Z21 | Split octonions | 21 | Ternary | 1 | 512 | `z21_exact` |
| F20 | Fano cross product | 20 | Rational | 24 | 343 | `f20_exact` |
| F21T | Fano cross product | 21 | Ternary | 1 | 343 | `f21_exact` |
| O24 | Compact octonions | 24 | Rational | 24 | 512 | `o24_exact` |
| O28T | Compact octonions | 28 | Ternary | 1 | 512 | `o28_exact` |

For every input pair of basis indices and every output index, Lean checks
\[
\sum_s (D/d_s)u_{is}v_{js}w_{ks}=D\,T_{ijk}.
\]
The five `*_exact` proofs cover **2,222 integer equations** by `decide +kernel` and use no axioms. The `*_valid` proofs check the lengths, nonzero columns, positive exact divisors and, where specified, entries in {−1,0,1}. The `*_identity` proofs extend the basis checks to arbitrary integer vectors.

[Door29.lean](lean_project/Door29.lean) proves `Door25.Lower.door25_bounds`. The rank intervals are **[17,21]** for split octonions, **[15,20]** for Fano and **[18,24]** for compact octonions. The lower bounds quantify over arbitrary bilinear decompositions. The lengths above certify upper bounds. The exact minimum ranks remain open in these arguments.

The field theorem takes an ordered characteristic-zero field R, an embedding into a characteristic-zero field K, and a square root in K for every element of K. The split proof needs no order. The statements are parametric, with no construction of the real or complex numbers in Init.

- [Linear.lean](lean_project/Door29/Linear.lean) and [Rank.lean](lean_project/Door29/Rank.lean) prove the split substitution bound using Gram pivots, the three-slice exterior flattening, the equality-case trace equations and the ten-plane obstruction. Restriction gives either 4 + 13 or 5 + 12. A checked change of coordinates gives `zorn_rank_ge_17`.
- The compact and Fano arguments kill n−2 first forms, restrict to an anisotropic plane and use an isotropic slice over K with a rank inequality. See `Door25.Pencil.pencil_budget`, `fano_rank_ge_15` and `compact_rank_ge_18`. These proofs use the nonassociative arguments of Door 25. The associative Alder–Strassen theorem is inapplicable here.

## Door 21 · prime support on the coroot lattice

For every valid type and every prime q, `Door21.prime_collapse` proves
\[
q\mid\mathrm{fixed}\iff q\le rh,\qquad q\mid M\iff q\le h.
\]
Thus exactly the primes with \(h<q\le rh\) disappear. `dual_support` proves invariance under duality. Here M is the gcd of mixed polar values on lattice generators. `Frame.frameGcd_iff` identifies its divisibility conditions with those on their entire integral span.

[Coxeter.lean](lean_project/Door29/Coxeter.lean) proves `pigeonhole_fin` for `a : Fin r → Nat` with sum rh and **r > 0**. This hypothesis is necessary for an index to exist. Some entry is at least h, so h! divides the product of all entry factorials. `forced_M` proves h! divides M. The prime predicate is the prime-divisor property with q ≥ 2.

For classical types the formalization uses the squared determinant expansion and sum-congruence description of the coroot lattice from Door 21 §3. The reflected partner of each permutation is forced, giving n! summands of one sign. `Frame.classical_balanced` proves the scaled axes lie in the lattice and give \(|T|=K^2d^{nh}n!(h!)^n\). `balanced_support` proves the sharp prime cutoff.

| Family | Range | K | d | h |
|---|---|---|---|---|
| A | n ≥ 1 | 1 | n+1 | n+1 |
| B | n ≥ 2 | 1 | 2 | 2n |
| C | n ≥ 2 | 2ⁿ | 1 | 2n |
| D | n ≥ 4 | 1 | 2 | 2n−2 |

The `Door21.Roots` certificates check reflection generation and closure, highest-root and coroot data, the root count m = rh and the product H of positive-root heights.

| Type | r | h | hᵛ | m | H |
|---|---:|---:|---:|---:|---|
| G₂ | 2 | 6 | 4 | 12 | 2³·3·5 |
| F₄ | 4 | 12 | 9 | 48 | 2¹⁵·3⁷·5⁴·7²·11 |
| E₆ | 6 | 12 | 12 | 72 | 2²⁵·3¹⁰·5⁵·7³·11 |
| E₇ | 7 | 18 | 18 | 126 | 2⁴⁷·3²²·5¹⁰·7⁶·11³·13²·17 |
| E₈ | 8 | 30 | 30 | 240 | 2⁹⁷·3⁴⁷·5²¹·7¹⁴·11⁸·13⁶·17⁴·19³·23²·29 |

G₂ and F₄ use exact coefficient extraction from the squared root products, with a proved carry bound and two polar values each. Their gcd divides (h!)³². The Cartan inverses transfer the result to the coroot lattice.

For E₆, E₇ and E₈, `root_support_E` works directly with the squared positive-root product and the Cartan rows. The following argument avoids any external coefficient-agreement assumption.

1. [Parabolic.lean](lean_project/Door29/Parabolic.lean) checks matrix representatives and simple-reflection transitions along a chain of subgroups. The orbit of twice the Weyl vector has size dividing 51,840, 2,903,040 or 696,729,600, respectively. Each bound divides (h!)².
2. [Torus.lean](lean_project/Door29/Torus.lean) proves that the signed denominator has coefficients ±1 on this orbit and zero elsewhere. Orbit points remain distinct modulo q > h. The constant term of the denominator times its opposite is the orbit size, so the square is nonzero in the finite group algebra.
3. The proof substitutes q-nilpotent elements for the polynomial variables. Each root form, doubled, becomes its denominator factor times a multiplier whose qth power is 4h. This scalar is cancellable. If q divided every factorial-weighted coefficient, that substitution would vanish. `torus_upper` derives the contradiction and `e_good_prime` transfers the result to the full lattice.

The support result does not require resolving the remaining E₈ binary valuation in the source report. The formalization concerns the specified integer invariants and tensor ranks. It makes no geometric or representation-theoretic extension.
