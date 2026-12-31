# SOP-25 × SOP-27 · Why the first obstruction changes

[Proofs](SWARM_HG_WITT_MOTIVES_REPORT.md) · [replay record](SWARM_HG_WITT_MOTIVES_RECEIPT.md) · [peer extraction](HG_WITT_MOTIVES_SPEC.md)

## SOP-25 · Recursive self-peel

**1. Why can a sign stop a lift?** In the fixed equation the attainable divided errors are an affine translate of the residual derivative image. Why exactly that image? Two corrections contain $p^2$ and vanish. At full return the derivative on the vector is zero, so even one nonzero second digit survives. Why retain a chosen operator? Changing it by $pD$ adds $Dv$ and changes the problem. A scalar still preserves every unframed summand. See `1 and 2.4 at `SWARM_HG_WITT_MOTIVES_REPORT.md:16` and `SWARM_HG_WITT_MOTIVES_REPORT.md:85`.

**2. Why can a trivial return hide a filtration obstruction?** The primitive integral generator has unequal coordinate valuations. Why those valuations? The recurrence forces their successive differences to be $b_i-m$. Subtracting the cyclic minimum is the unique integral normalization with a unit coordinate. Why does a unit solution exist after normalization? Full return makes the orbit unit a norm-one element. Hilbert 90 removes it, leaving an unramified parameter. The least valuation among the discarded coordinates is decisive. The minimal axiom for this calculation is a cyclic monomial semilinear lattice with split filtration and verified exponents. Mazur's theorem supplies those exponents in the geometric case. See `SWARM_HG_WITT_MOTIVES_REPORT.md:36` and `SWARM_HG_WITT_MOTIVES_REPORT.md:52`.

**3. Why can one graph obstruct every deformation?** Pullback of a target Hodge generator has transverse coefficient $p(b+\sigma(a)t-as)$ to first order. When $a=0,b=1$ no variable contributes to the divided residual. Why does this concern the actual divisor? A graph line bundle recovers the map by relative Picard duality. The Grothendieck–Messing theorem makes the Hodge test sufficient and necessary for that map. This bypasses a general cycle-lifting conjecture. See `SWARM_HG_WITT_MOTIVES_REPORT.md:101`.

**4. Why is the cubic Chern-image theorem integral?** Degree three is invertible, the two conjugate Fourier idempotents sum to a projector with only powers of three in its denominator, and an elliptic automorphism supplies the second unramified basis element. Why can one realize the required multiple? At excess one only a single like pair occurs. Replacing its graph by that of $[p^{n-1}]\pi$ gives the precise cross coefficient. Why does reassembly preserve it? The leading term in Grothendieck–Riemann–Roch sees only the constant term of the Todd class. The bottleneck for higher excess is the number of like pairs. See `SWARM_HG_WITT_MOTIVES_REPORT.md:135`.

**5. Why is a missing matching meaningful?** A divisor product expands into pairable monomials in the exterior algebra. Semisimplicity and the Tate theorem for divisors give the converse. Neither input says that every higher Tate vector is a divisor product. The plane construction supplies explicit algebraic classes outside the divisor span on a different variety. See `SWARM_HG_WITT_MOTIVES_REPORT.md:162`.

**6. Why does finite precision lose global information?** A positive test must accept a whole fiber at once. Adding $p^ny$ changes no residue but can change the rational subspace. Even fixing the special diagonal, a perturbation of the second elliptic curve can remove its entire characteristic-zero Hom group. The constraint-drop test replaces unrestricted classes by promised Hodge classes. Then the first perturbation need not stay in the domain. See `SWARM_HG_WITT_MOTIVES_REPORT.md:190`.

## SOP-27 · T1–T4 per wall

### T1 · Finite prototype versus tooling artifact

* **Return.** `verify_hg_witt_motives.py:16` cross-checks the slope using digit rotation, `verify_hg_witt_motives.py:48` enumerates the degree-35 tuples and `verify_hg_witt_motives.py:81` computes the split-prime sums by convolution. `verify_hg_orbits.py:138` verifies both signs without the binary formula. A sign test of non-inductivity misses four cases.
* **Filtration.** `verify_hg_orbits.py:15` checks every degree-13 sorted tuple, all 12 recurrence steps and levels 1–4. Trying initial valuations 0 through 24 covers the possible normalized range because $12\max|s_i|\le24$. Exactly one position matrix has both thresholds. `verify_hg_orbits.py:61` counts the cubic words and checks the two-coordinate index. The higher-order residual in dimension ten first appears at level three for $h=2$.
* **Geometry.** `verify_hg_witt_motives.py:99` enumerates small graph charts, scalar coefficients and marked denominators. `verify_hg_orbits.py:79` checks all $25^4$ choices of $a,b,s,t$ in the residue field by multiplying lifted columns. The ring uses $i^2=-2$, irreducible modulo 5. It implements the unramified quadratic extension, independent of the cubic-root basis.
* **Generation and positivity.** `verify_hg_orbits.py:111` tests the two factorization types and all 70 four-slot choices. `verify_hg_orbits.py:172` constructs the 405-plane pairing. Its 20 primitive pivots are positive with final minor $31381059609=3^{22}$ and zero remainder. No approximate eigenvalue threshold is used.
* **Global.** The nine marked models checked are examples. The entire family follows from the coprimality proof in §6. The non-CM step uses a theorem about the $j$-invariant.

### T2 · Basis, metric and Teichmüller swap

* **Return.** Conjugating $Q$ transports the full-return carry by residual conjugation. Replacing $\hat v$ by its Teichmüller representative alters the divided error by a derivative. Replacing the scalar operator $-1$ by the Teichmüller lift of its residue at two gives $+1$ and destroys the obstruction. This changes the operator.
* **Filtration.** A change $e_i\mapsto d_i e_i$ for units changes $u_i$ by $\sigma(d_i)/d_{i+1}$ without changing the valuation walk. A cyclic shift translates partial sums before normalization. A permutation which forgets the successor map can change the threshold. Transporting the filtration under an arbitrary basis change preserves membership.
* **Geometry.** Replacing $\omega,\eta$ by unit multiples transports the transverse component in $\operatorname{Hom}(\mathrm{Fil}^1,H^1/\mathrm{Fil}^1)$. Changing either Hodge line moves the deformation itself. At $a=0,b=1$ even independent movements cannot help.
* **Generation and positivity.** Mixing bases inside repeated Frobenius eigenspaces leaves the image of the exterior multiplication map unchanged. A change of rational basis in the plane span preserves inertia by congruence. An arbitrary positive metric on the coordinates is unrelated to the intersection form.
* **Global.** Isomorphism of marked truncated models survives a change of coordinates on both. Changing the lift at order $p^n$ is the source of the collision.

### T3 · Dual, quotient and cotangent flip

* **Return.** A dual witness is a linear form annihilating the derivative and detecting the divided residual. This is the annihilator description of a cokernel. For the graph operator $X\mapsto DX-XA$, the trace dual condition is $YD=AY$. The derivative is the cotangent presentation for the chosen equations. Duplicating an equation creates a redundant dual direction, so it does not compute a universal geometric obstruction group.
* **Filtration.** The dual of the filtration quotient is the annihilator of the retained lines. Project to a discarded coordinate of valuation $H$, divide by $p^H$, and reduce. On a primitive vector the result is nonzero. Over the residue extension pair with a trace functional detecting that value. This dual proof certifies sharpness at $H+1$.
* **Geometry.** Transposing the graph replaces the map by its dual under polarization. For $\pi$ that is $-\pi$, so the transverse obstruction changes sign and remains nonzero. In reassembly the projection formula pairs pullback with pushforward, and the inverse degree is legal only because $p\ne3$.
* **Generation and positivity.** The coefficient functional of an unmatched exterior monomial kills every paired product. It tests a quotient by divisor products. It says nothing about the larger algebraic subspace. On planes the kernel of the primitive Gram matrix also contains the removed hyperplane direction.
* **Global.** For the marked products use the map to the cross Künneth component. It vanishes on the second generic divisor span but detects the diagonal. This separates the outcomes without any conjectural transcendence test.

### T4 · Bedrock certificates and rejection decisions

| Proposed assertion | Verdict | Deciding certificate |
|---|---|---|
| Cokernel detects fixed lifts | TRUE_BEDROCK | Square-zero expansion with specified variables |
| Position and scalar return determine filtration | FALSE_BEDROCK_SUSPECT, refuted | Identical adjacent counts, thresholds 2 and 1 |
| Integral cubic image in dimensions 4 and 6 | TRUE_BEDROCK under §4 inputs | Prime-to-$p$ retract, one lifted graph, leading Chern term |
| Same proof covers every excess | FALSE_BEDROCK_SUSPECT | At $h=n=2$ the construction spends two powers while the bound asks for zero. Equality beyond the theorem is left open |
| Missing divisor matching means nonalgebraicity | Unsupported | The test concerns generation. Cubic planes separately refute equating divisor generation and algebraicity in general |
| Universal finite-level global decision on the given domains | FALSE_BEDROCK_SUSPECT, refuted | The marked diagonal has opposite outcomes |
| No positive certificate on any restricted domain | Rejected | A domain consisting solely of hyperplane powers already defeats that extrapolation |

## Law 3 trust boundary and next kill gates

The two local programs use hand-rolled integer checks with exceptions at `verify_hg_witt_motives.py:10` and `verify_hg_orbits.py:9`. Their parity checks remove dependence on optimization or warnings. A syntax and replay audit cannot certify comparison, purity, deformation theory, Riemann–Roch or geometric realization. Those are separate mathematical inputs to the proofs. This is a non-vacuous cross-domain transfer only where an actual correspondence or deformation theorem is exhibited.

* **Q1 · Universal part.** The common operation is projection of an error to a quotient. The theorem target for larger excess is equality of the Chern image and filtered lattice. Stage-1 kill gate — at $m=5,p=17,n=2$ test whether the class of a unit on the all-ones pair occurs in the image. An additional nonzero obstruction on that entire residue would refute equality.
* **Q2 · Erasure boundary.** Forgetting cyclic order retains edge counts and loses the minimum over negative-step starts. A candidate recovery lemma from adjacent triples has a finite kill gate — find equal cyclic triple histograms with distinct thresholds. The pair-histogram failure alone does not decide this.
* **Q3 · Dual collision and inverse check.** The adjoint of a generically finite correspondence recovers a multiple by three. Inversion uses $1/3$, and the independent second generator uses inertness. Dropping either hypothesis invalidates this proof. The fixed-sign calculation gives a different cancellation, since two negative units multiply to one. The two mechanisms have no identified functor between them.
