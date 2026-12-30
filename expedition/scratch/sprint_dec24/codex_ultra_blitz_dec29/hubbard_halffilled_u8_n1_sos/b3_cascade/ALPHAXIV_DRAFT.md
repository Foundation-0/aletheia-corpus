# Draft: exact, kernel-checked lower bounds for the half-filled two-dimensional Hubbard model

Local draft only. Not for submission before review of the final gated text.

## Abstract

We certify exact rational lower bounds on the energy per site of the
infinite square-lattice Hubbard model at hopping t = 1, repulsion U = 8 and
density n = 1. Every translation-invariant state obeys
e >= -41933872420224234341557/2^76 = -0.554990180404505525..., and a second
certificate raises the bound to
-669497305724815777794505/2^80 = -0.553795191452054757....

The first bound sits 0.010009819595 above the best published certified
value, -0.565 from a numerical semidefinite programme at level K = 7 (Han,
arXiv:2006.06002, Table 2); the second sits 0.011204808548 above it.

Each certificate is a sum-of-squares decomposition over the fermionic
anticommutation relations in which every rounding residual is an exact
rational, so no floating-point number is trusted anywhere.

The first certificate is checked inside the Lean 4.37.1 kernel starting
from the CAR axioms alone, and both are checked by two exact-arithmetic
verifiers that share no code and reject all 182 deliberate mutations
between them.

## 1. The problem

Rigorous lower bounds for strongly correlated electrons are rare, because
the variational principle delivers upper bounds and almost every
computational method in the field is variational. For the two-dimensional
Hubbard model the standard route to a lower bound is a semidefinite
programme over a truncated operator hierarchy, as in Han 2020
(arXiv:2006.06002).

Its level K = 7 bound of -0.565 at U = 8 and n = 1 was the best certified
value before this work. We instead build the bound directly inside the
algebra of fermionic operators and machine-check every step of the
derivation.

## 2. The certificate

Working in the CAR algebra, we average over the point group D4, over
translations and over the adjoint. The operator basis uses orbits of
charged operators O = E(D) c_r, where E(D) sums over spins the normal
ordered product of p creation and p annihilation operators on the site
pairs of D, and of spin-triplet operators T_ab = c+_{i a} E(D) c_{j b}
with the first pair marked (i,j).

The triplet dressing is sandwiched between the marked pair; a literal left
product E(D) c+_i sigma^a c_j is a different operator and breaks the
density cancellation.

The certificate stores integer lower-triangular matrices with positive
pivots for the three sectors O+ O, O O+ and T+ T, split into the five
irreducible representations of D4, together with multipliers of linear
(Pauli) identities, a scale and a density multiplier. Because
|<E(D)>| <= 2^p for an operator with p pairs, the nonzero remainder
contributes a rigorous allowance rather than an assumed error term.

## 3. Verification

The first certificate (130 fermion + 37 triplet orbits) is proved inside
the Lean 4.37.1 kernel with `Init` imported only; the complete evaluation
of 17260 operator classes is carried out by the kernel in 43 segments, and
eight negative controls prove that corrupted statements evaluate to
`false`. The axioms of the main theorems are exactly propext,
Classical.choice and Quot.sound.

Both certificates are re-verified by two exact rational Python
implementations that share no code. Each is run three times under
`python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error` with
byte-identical output. The primary verifier rejects 80 of 80 mutations of
the first certificate; the independent verifier rejects 102 of 102
mutations across both certificates (51 each).

An independent exact-diagonalisation check confirms the Hamiltonian
normalisation, including the exact shift of 2 per site between the standard
and particle-hole symmetric forms at n = 1.

## 4. Scope

Every identity fits in a window of side 9, so the bounds hold verbatim on
every periodic L x L torus with L >= 9 and on the infinite lattice. Neither
particle-hole symmetry nor spin rotation symmetry of the state is assumed.
The second certificate (150 + 39 orbits) is verified by the independent
exact rational verifier only; a kernel proof for it has not been generated
yet.
