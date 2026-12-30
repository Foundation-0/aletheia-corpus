# An Exact, Kernel-Checked Lower Bound for the Doped Two-Dimensional Hubbard Model

## Abstract

We certify an exact rational lower bound on the energy per site of the infinite square-lattice
Hubbard model at hopping t = 1, repulsion U = 8 and density n = 7/8. Every translation-invariant
state obeys e >= -4178090731359259806605745/2^82 = -0.864008912616969980..., which raises the
best certified bound for this case, -0.867 from a numerical semidefinite programme at level
K = 7, by 0.002991087383.

The certificate is a sum-of-squares decomposition over the fermionic anticommutation relations
in which every rounding residual is an exact rational, so no floating-point number is trusted
anywhere. It is checked twice: inside the Lean 4.37.1 kernel starting from the CAR axioms
alone, and by an independent exact-arithmetic Python verifier that rejects all 63 deliberate
mutations of the certificate.

## 1. The problem

Rigorous lower bounds for strongly correlated electrons are rare, because the variational
principle delivers upper bounds and almost every computational method in the field is
variational. For the two-dimensional Hubbard model the standard route to a lower bound is a
semidefinite programme over a truncated operator hierarchy, as in Han 2020 (arXiv:2006.06002).

Its level K = 7 bound of -0.867 at U = 8 and n = 7/8 was the best certified value before this
work. We instead build the bound directly inside the algebra of fermionic operators and then
machine-check every step of the derivation.

## 2. The certificate

Working in the CAR algebra, we average over the point group and over translations, derive the
Ward identities that fix the density and the double occupancy, and decompose the averaged
Hamiltonian minus a candidate bound into a sum of squares.

Each square is factored as L L^T with rational entries and positive pivots, and every rounding
residual introduced by the finite seed set is charged with an exact rational bound, 8*2^p for
an operator built from p pairs. The data are 80 seed operators in 10 symmetry blocks across two
sectors, 51840 operator products and 909 Ward identities, all re-derived from the
anticommutation relations rather than assumed.

## 3. The formal proof

The whole implication is proved in Lean 4.37.1 with import Init only: the product rule, the
Ward identities, the averaging, the positivity of the averaged form, the norm bounds and the
identification of the Hamiltonian per site.

Six headline theorems carry the result, from the exact rational statement down to the strict
inequality against -0.867, and each depends only on propext, Classical.choice and Quot.sound.

The kernel evaluates the certificate directly, in 16 pair segments plus one Ward segment, one
symmetry segment and the final comparison, and a replay tool re-checks every declaration. Six
deliberately corrupted statements all evaluate to false.

## 4. Independent verification

A second verifier, written in Python with the standard library only and using integers and
exact fractions everywhere, re-derives the same 51840 products and 909 Ward identities and
recomputes the bound. Three runs under different interpreter flags give byte-identical output.

The suite rejects 63 of 63 mutations, including a claim raised by a single unit of the
numerator, a flipped sign inside one factor, and a seed pair replaced by its own reversal, and
it rejects four corrupted certificate files with exit code 1.

## 5. Comparison with prior bounds

| bound on e at U = 8, n = 7/8 | value | nature |
|---|---|---|
| this work | -0.864008912616969980... | exact rational, machine-checked |
| Han 2020, K = 7 (arXiv:2006.06002) | -0.867 | numerical SDP, infinite lattice |
| earlier certified bound (physics0, pull request 31) | -5521/6250 = -0.88336 | exact rational |
| Han 2020, K = infinity | -0.77(3) | extrapolation, not a bound |
| DMET, quoted in Han 2020 | -0.749(7) | numerical estimate |

## 6. Scope and limitations

The bound holds for translation-invariant states; the step from that infimum to the
thermodynamic-limit ground-state energy is the standard averaging argument and is not proved
here. Existence of the underlying algebra and state is textbook.

The replay tool shares the kernel, so the independent guarantee comes from the separate Python
verifier. We make no world-record claim: bounds from exact diagonalisation of larger clusters
were not audited exhaustively. The gap to numerical estimates near -0.75 is still about 0.11
per site, so the certificate is a floor, not the answer.
