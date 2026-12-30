# AlphaXiv Draft Outline: Exact Integer-Cholesky Lower Bounds for the 2D J1-J2 Heisenberg Model

Target: a short exact-arithmetic paper. This is an outline, not a draft. PI review is
required before any public posting.

## Title (candidate)

Exact rational lower bounds for the square-lattice spin-1/2 J1-J2 Heisenberg
antiferromagnet from an integer-Cholesky sum-of-squares certificate

## Abstract (candidate)

We certify exact rational lower bounds on the ground-state energy per site of the
spin-1/2 J1-J2 Heisenberg antiferromagnet on the square lattice at four coupling values
(g = 0, 2/5, 1/2, 3/5), valid on every periodic L x L torus with L >= 6 including odd L,
and on the infinite lattice.

The certificate uses 106,930 strictly positive integer Cholesky roots across 325 binary
factor files. All arithmetic is exact; no floating-point number is trusted. The best
bound at g = 1/2 is -100763/200000 = -0.503815, improving the prior exact reflection-cone
bound by +0.018735. The bounds do not select between gapless and gapped phases.

## Section outline

1. **Introduction.** The J1-J2 model on the square lattice, why exact lower bounds
   matter, prior exact and numerical bounds, what this paper adds.

2. **Translation identity and transfer to every side.** The plaquette stencil P_g, the
   identity H_L(g) = sum of translates, and the finite-dimensional discretisation of the
   reflection-positive transfer structure that extends the 6x6 comparison to every L >= 6
   (including odd L) and to the thermodynamic limit, with no infinite-dimensional trace
   assumption.

3. **Cone certificate on the half-cluster.** The reflection cut, the time-reversed basis,
   the completely positive crossing map, and the reduction to a finite-dimensional matrix
   inequality. Why a positive semidefinite ground matrix exists.

4. **Symmetry reduction and integer carrier bases.** SU(2) spin, dihedral D6, and
   boundary-ring exchange. The 105 sectors, divided-power integer bases, Clebsch-Gordan
   reconstruction, and channel normalisation. All checks in exact integer arithmetic.

5. **Integer Cholesky factorisation.** The witness W = 2^-68 U U^t, reverse-coordinate
   elimination, strictly positive integer roots, exact Gram reconstruction, and SHA-256
   commitments. The 106,930 pivots and their distribution across blocks.

6. **The g = 3/5 endpoint.** The translated 16-site open cluster, the exact mixture with
   the g = 1/2 model, and the integer SOS for the shifted cluster Hamiltonian.

7. **Continuous envelope.** The concavity chord argument and the three exact chords on
   [0, 3/5].

8. **The 6x6 obstruction.** The exact ceiling on what the auxiliary comparison can
   deliver, confirming the stretch targets are unreachable by this method alone.

9. **Comparisons.** Table against physics0 PR #30, the Patel preprint, and Wang et al.
   Table 12. Honest statement that the g = 3/5 endpoint is weaker than the numerical SDP.

10. **Verification and reproducibility.** The verifier, the mutation suite (51 of 51
    rejected), the three-mode replay, the compact 8-spin handoff, and the public dataset.

11. **Scope and limitations.** Lower bounds only; no phase selection; no proof-assistant
    formalisation of the main bounds; no priority claim beyond the listed baselines.

## What this outline deliberately defers

- Full proofs of the transfer inequality and the representation-theoretic reduction
  (these exist in the internal report and need polishing for publication).
- The compact handoff formalisation in a proof assistant (prepared but not done).
- Any claim about the ground-state phase, gap, or spin-liquid order.
