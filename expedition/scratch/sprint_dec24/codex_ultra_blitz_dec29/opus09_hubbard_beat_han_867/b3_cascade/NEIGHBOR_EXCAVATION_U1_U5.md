# Neighbor Excavation U-1 to U-5 around the exact doped Hubbard bound (physics0#33)

Anchor result: for the infinite square-lattice Hubbard model at t = 1, U = 8, n = 7/8, every
translation-invariant state has e >= -4178090731359259806605745/2^82 = -0.864008912616969980...,
certified by a rational sum-of-squares certificate (80 seed operators, 10 symmetry blocks,
two sectors, L L^T with positive pivots) checked in a pure-Init Lean 4.37.1 kernel and by an
independent exact Python verifier. Note: `NEIGHBOR_EXCAVATION_PROTOCOL.md` was not present at
the referenced path, so this map follows the five-lens structure specified in the mission brief.

## U-1 Composite / Parameter Sweep

What changes and what does not for each extension:

- U in {4, 6, 12}: only the Hamiltonian identification and the double-occupancy Ward
  coefficient change. The CAR skeleton, D4 averaging, translation invariance and the rational
  LDL^T machinery are unchanged. The seed set must be re-searched because the optimal
  sum-of-squares weights depend on U. Proposed kill gate: abandon a given U if the exact
  certified bound fails to improve the best prior certified bound at that U by at least
  2^-20 per site.
- t' != 0 (next-nearest-neighbour hopping, cuprate stripe regime, e.g. t' = -1/4): adds a
  second hopping term to the Hamiltonian identification. No CAR identity breaks, but a stripe
  pattern lowers the point group from D4 to D2, which changes the block structure and the
  averaging. Kill gate: abandon if the symmetry reduction inflates the operator-class count
  past the RAM wall identified in U-3 before any bound is obtained.
- n = 15/16 and n = 3/4: the density constraint `8 * S.w(dens up + dens down) = 7` becomes
  `16 * ... = 15` and `4 * ... = 3`; the Ward identities keep their form. Kill gate: abandon
  if the certified bound at the new density falls below the rigorous small-cluster upper bound
  at that density minus 2^-10, which would make the certificate vacuous.

## U-2 Parameter-Free Invariant

The geometry-independent proof skeleton:

- Statement form: for every CAR algebra, every translation-invariant state and every density
  constraint, an accepted certificate implies its bound. `Cert.run_sound` already has exactly
  this shape: it holds whatever the data are.
- Ingredients that carry over unchanged: the CAR product rule and normal ordering; the
  Pauli/Ward identities; positivity of the averaged form; the norm bounds
  `|w(E(D))| <= 2^p`; rational LDL^T with positive pivots; kernel segment chaining where the
  end state of each segment is the start state of the next.
- What is geometry-specific: only (a) the identification of the Hamiltonian per site and
  (b) the point group used for averaging (D4 for the square lattice). Everything else is a
  typed, reusable module.
- Invariant claim: the skeleton is a map from (lattice, point group, Hamiltonian
  identification) to a kernel-checked bound. Swapping in a new geometry is a data change plus
  one identification lemma, not a new proof.

## U-3 Cluster Crossover N*

Where the 2-body / 4-fermion SOS hierarchy hits walls, measured on this certificate:

- Current footprint: 51840 operator products, 909 Ward identities, 5472 operator classes
  after symmetry reduction, 80 seed operators, block sizes A1:80 A2:36 B1:69 B2:45 E:114 per
  sector, 16 kernel pair segments plus one Ward and one symmetry segment.
- Measured peaks under an 8 GiB cap with no swap: `lake build` whole-job peak 3319 MiB,
  largest single process 3104 MiB (negative controls), `leanchecker` peak 1628 MiB.
- Scaling: operator products grow combinatorially in seed count and pair length, and each
  added body order squares the class count before symmetry blocking. The D4 x spin-flip x
  adjoint reduction is what kept 5472 classes tractable from a much larger raw set.
- Estimated crossover N*: at the current per-class cost the raw unblocked class count reaches
  the 8 GiB wall at roughly 2x the present seed count, and the blocked count at roughly 4x.
  These are extrapolations from a single data point, not measurements; N* stays unknown until
  one larger certificate is actually built. Proposed measurement: build one certificate at 2x
  seed count and record peak RSS per kernel segment.

## U-4 Dual / Cross-Domain Transfer

Typed operator maps out of the CAR skeleton:

- Kagome spin-1/2 Heisenberg (physics0#32): spin operators arise from fermions via the
  standard Jordan-Wigner / hard-core mapping; the CAR modules, Ward identities and segment
  chaining transfer directly, while the Hamiltonian identification and the point group
  (Kagome symmetry instead of D4) are new lemmas.
- 2D t-J model: the large-U Hubbard model projected to no double occupancy. The
  double-occupancy Ward identity becomes the projection constraint and the same SOS machinery
  applies with the t-J Hamiltonian identification.
- Ab initio quantum chemistry / molecular electronic structure: fermionic CAR plus one- and
  two-body reduced density matrices. Lower bounds via sums of squares over the 2-RDM with
  N-representability conditions are the same mathematical object as this certificate
  (positivity of an averaged operator form plus exact rational residuals). Transfer path:
  replace the lattice Hamiltonian identification with the molecular electronic Hamiltonian in
  a finite basis.

## U-5 Depth-2 Falsifiable Stage-1 Proposals

1. U = 4 at n = 7/8, same lattice. Tests whether the method tracks the weak-coupling side of
   the Mott crossover, where the optimal seed set should differ sharply. Kill gate: stop if
   the exact certified bound does not beat the best prior certified bound at U = 4 by at least
   1/2^20 per site, or if the build peak exceeds 8 GiB.
2. t' = -1/4 at U = 8, n = 7/8 (cuprate stripe regime). Stresses the point-group averaging
   under lowered symmetry. Kill gate: stop if the stripe pattern forces a symmetry reduction
   that pushes the operator-class count past the U-3 wall before a certificate is produced, or
   if the certified bound is worse than the t' = 0 bound at the same U and n.
3. n = 3/4 at U = 8. Tests whether the density Ward constraint generalises cleanly to a second
   filling. Kill gate: stop if the certified bound falls below the rigorous small-cluster upper
   bound at that density minus 2^-10 (vacuous certificate), or if the density Ward identities
   fail to close exactly.

Each proposal is stage-1 falsifiable: one build, one recorded peak, one exact rational
comparison, then continue or stop.
