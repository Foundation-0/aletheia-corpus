# Neighbor Excavation U-1 to U-5 around the exact 16-site kagome bound (physics0#34)

Anchor result: for the infinite 2D kagome spin-1/2 Heisenberg antiferromagnet at exchange
one, and every rhombic L x L torus with L >= 6, e0 >= -445942291/10^9 = -0.445942291
(pre-floor -2923371010466575/6555491752645368), certified by the ASTRA-7 integer Cholesky
certificate: 16-site cluster, half-turn entropy cut, mirror averaging, two overlapping
consistency conditions, SU(2) + parity reduction to 25 blocks, 19,305 positive integer
pivots, 24/24 mutations rejected, 3x R4 byte-identical stdout 892a0ff3704b... Live at HF
dataset ahrazzle/kagome-heisenberg-16site-exact-cert (commit 81cc1f7c) and
Foundation-0/physics0#34 (commit c03ad439). Predecessor: physics0#32, 14-site -0.447865601
(OPUS-11 lineage). Inherited geometry: jjoshua2 and collaborators, PR 359114 / commit
d976b0a2 (-0.445996) and PR 382474 (-0.446080). Internal map; not for external posting.

## U-1 Compositional Multiply (larger clusters, other lattices)

What changes and what does not for each extension:

- 18-site and 20-site kagome clusters: add one or two more tip triangles to the star. The
  entropy skeleton (weak monotonicity on the half-turn cut, SSA on a purification, mirror
  averaging, the two operator inequalities) is unchanged, but the cut geometry must be
  re-verified: B' must miss C and both coordinate spans of the union must stay strictly
  below 2L so reduction mod 2L is injective for every L >= 6. Block dimensions grow like
  binomial coefficients (C(18,9)/C(16,8) ~ 3.8x on the largest path sector), so the U-3
  wall decides feasibility. Kill gate: abandon the size if no injective half-turn cut
  exists, or if the exact bound fails to improve -0.445942291 by at least 2^-20 per site.
- Triangular lattice (6 neighbours, no holes): the star cluster and edge_orbit checks are
  re-derived from scratch; the six edge directions become twelve, and the bond weight sum
  must still total exactly 2. Kill gate: abandon if the certified bound falls below the
  rigorous singlet-covering upper bound minus 2^-10 (vacuous certificate).
- Pyrochlore (3D, corner-sharing tetrahedra): see U-5 proposal 2; the half-turn cut becomes
  a point-inversion cut and the torus periods change, so the injectivity lemma is new.
- J1-J2 kagome (diagonal bonds at coupling J2): adds a second bond class to H_w; the weight
  bookkeeping (weights sum to 2) and the mirror isometry checks must be redone per J2.
  Kill gate: abandon a given J2 if the certified bound is worse than the J2 = 0 certificate
  at the same cluster size.

## U-2 Parameter-Free Invariants

The geometry-independent proof skeleton, reusable as typed modules:

- Weak-monotonicity cut geometry: S(Bc) + S(B'c) >= S(B) + S(B') needs only a symmetry
  exchanging B and B' plus one cut; it is independent of cluster size, lattice and spin
  value. The SSA-on-a-purification step S(c|B) >= -S(c|B') is likewise parameter-free.
- The two-inequality engine: G >= [L_B tensor I_c + J] + (gamma - eps) I together with
  Tr_c exp(G) <= exp(L_B) implies beta*E - gamma + eps >= S(C) - S(B) >= 0 via monotonicity
  of relative entropy under partial trace and operator monotonicity of log. No matrix
  monotonicity of exp is assumed anywhere.
- The integer Cholesky dominated-remainder lemma: clearing to 2^116 A, removing 2^73 I and
  eliminating in reverse order with integer square roots gives 2^116 A = L L^T + 2^73 I + R
  with ||R|| <= (n+1) max l <= 2^73, an exact definiteness proof whatever the data are.
- Radix packing safety: rows as single signed integers sum a_j 2^(128j) with biased-lane
  floor unpacking; all coefficient bounds are checked before every update.
- What is geometry-specific: the edge orbit, the mirror involutions h_0/h_1, the overlap
  regions R_0/R_1, the exact partial-trace weight rule, and the Hamiltonian identification.
  Swapping lattice is a data change plus one identification lemma, not a new proof.

## U-3 Crossover Break: Integer Cholesky Block Size vs Sparse Rational SOS

Measured on this certificate (i9-11900H, CPU-only, 9 GiB runner cap):

- 25 blocks, largest order 2002 (trace-gap sector 2S = 3); 19,305 pivots total; wall about
  200 s per full pass; peak sampled tree RSS about 3.63 GiB; peak scratch 1.42 GiB; even
  RSS + scratch stays near 5.05 GiB against the 9 GiB cap.
- Dense integer Cholesky cost scales like sum over blocks of n^3 with n up to ~2000, and
  block dimensions grow combinatorially with cluster size (C(18,9)/C(16,8) ~ 3.8x on the
  largest sector), so an 18-site attempt plausibly multiplies pivot work by one to two
  orders of magnitude. This is an extrapolation from one data point, not a measurement.
- The alternative regime is the sparse rational SOS of the 12-site handoff: 56 blocks,
  maximum order 132, 2,510 columns, diagonal-dominant remainder R with
  R_ii > sum |R_ij|, verified in seconds. Sparse SOS wins on memory but needs an exact
  invariant basis search, which the dense route avoids.
- Estimated crossover N*: dense integer Cholesky stays inside the 9 GiB cap up to roughly
  18 sites; beyond that the sparse rational SOS route (handoff style) should take over.
  N* stays unknown until one larger certificate is actually built. Proposed measurement:
  build one 18-site certificate and record per-block pivot counts, wall time and peak RSS.

## U-4 Dual LOCK x KEY Transfer

- LOCK = the exact integer Cholesky + entropy-cut certificate machinery of this work (the
  two-inequality engine, dominated-remainder lemma, radix packing, mutation suite).
- KEY 1 = cuprate t-t'-U Hubbard: the OPUS-09 doped 2D Hubbard exact 2^82 certificate
  (physics0#33, e >= -0.864008912616969980... at t = 1, U = 8, n = 7/8) already pairs a
  rational SOS over the CAR algebra with a pure-Init Lean kernel proof. Pairing direction:
  port the kagome entropy-cut engine (LOCK) onto the Hubbard CAR sos (KEY) to try to raise
  the Hubbard bound, and port the Hubbard Ward-identity discipline onto kagome J1-J2.
- KEY 2 = Foundation-0/math0 pure-Init Lean: the 12-site integer SOS handoff
  (-1161131/2500000 = -0.4644524, 56 blocks, verify_handoff.py) is the designated candidate
  for a first pure-Init kernel proof of a kagome bound; the dominated-remainder Cholesky
  lemma and the radix packing bounds are the next formalization targets after it.
- Dual pairing rule: every LOCK port must ship with its own mutation suite and byte-identical
  replay record before any external claim.

## U-5 Depth-2 Falsifiable Stage-1 Proposals

1. Push past -0.4450 on kagome with an 18-site cluster and a second overlapping cut.
   Kill gate: stop if the exact certified bound fails to improve -0.445942291 by at least
   2^-20 per site, or if no injective half-turn cut exists with coordinate spans below 2L
   for all L >= 6, or if peak sampled RSS plus scratch exceeds the 9 GiB runner cap.
2. Certify the 3D pyrochlore spin-1/2 Heisenberg antiferromagnet with a tetrahedron-star
   cluster and a point-inversion entropy cut. Kill gate: stop if the first exact pass
   cannot certify any bound strictly above the rigorous singlet-covering upper bound
   (vacuous certificate), or if the block count inflates past the U-3 memory wall before
   any bound is obtained.
3. J1-J2 kagome at the highly frustrated point J2 = 1/2, same 16-site cluster. Kill gate:
   stop if the certified bound at J2 = 1/2 is worse than the J2 = 0 certificate at the same
   cluster size, or if the two-class bond weight bookkeeping fails to close exactly.

Each proposal is stage-1 falsifiable: one build, one recorded peak, one exact rational
comparison, then continue or stop.
