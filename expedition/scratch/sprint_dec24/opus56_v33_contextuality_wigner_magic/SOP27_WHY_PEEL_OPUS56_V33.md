# SOP-27 Recursive Why-Peel: contextuality, Wigner negativity, magic thresholds

Blinded audit artifact. Labels stripped to bare operators. Sieve T1-T4:
every peel stops only at (T1) a kernel-checked theorem, (T2) a finite exact
computation, (T3) a proved duality, (T4) an explicit counterexample/bracket.

## 1. Bare operators unifying the four pillars

- P1 contextuality: dual-witness obstruction over F_2. Ax=b is unsolvable
  iff some y has y^T A = 0 and y.b = 1 (Fredholm alternative, finite dim).
- P2 CHSH rigidity: sum-of-squares identity S^2+T^2 = 8 in any ring with
  involutions A_i, B_j, [A_i,B_j]=0; vector form ||S psi||^2 = 8||psi||^2
  iff T psi = 0.
- P3 phase-space negativity: discrete Wigner function over Q[w], w^3=1;
  polytope membership decided by pointwise nonnegativity plus explicit
  convex mixtures.
- P4 threshold dynamics: palindromic rational fixed-point defect
  factorisations; rational-root irreducibility of threshold polynomials.

Unifying operator: each continuous-sounding question reduces to one finite
exact computation over F_2, Z, Q or Q[w] plus one duality theorem, all
kernel-checked; no floating point.

## 2. Layer-by-layer peel

P1. Why no classical assignment for the Peres-Mermin square?
  -> sign product around the square is -1, but any assignment multiplies to
     +1 since each observable sits in exactly two contexts.
  -> Why is that a proof? Unsolvability over F_2 is proved equivalent to
     existence of a dual witness; the all-ones witness is exhibited.
  Bedrock (T1+T3): finite linear algebra over F_2, kernel-checked; the same
  operator yields GHZ (3 of 4 contexts) and the code distances.

P2. Why S^2+T^2 = 8?
  -> cross terms cancel pairwise since each A_i commutes with each B_j;
     the remainder is 4-[A0,A1][B0,B1] + 4+[A0,A1][B0,B1].
  -> Why rigidity for vectors? Cauchy-Schwarz equality over Q via the
     Lagrange identity. Why strict over Q? 8 is not a rational square.
  Bedrock (T1): ring axioms plus proved Cauchy-Schwarz; the minus-sign
  variant is refuted by counterexample (T4): T'^2 = S^2, not 8 - S^2.

P3. Why does one negative Wigner value exclude stabiliser membership?
  -> W is linear in rho; each of the 12 pure stabiliser states has
     W = 1/3 on one affine line, 0 elsewhere (forward Hudson, finite table),
     so any convex mixture has W >= 0 pointwise and a negative value
     certifies non-membership in the stabiliser polytope.
  -> Why sharp on the Strange segment? At t = 3/4 the noisy state equals an
     explicit uniform mixture of 8 stabiliser states.
  Bedrock (T2+T3): 9-point finite computation plus convexity.

P4. Why is the 15-to-1 threshold irrational and unique?
  -> the fixed-point defect factors exactly as t(1-u)*sextic(u), u = t^2;
     the palindromic sextic reduces via v = u + 1/u to v^3+v^2-2v-16 = 0.
  -> the rational root test excludes rational v; the chain back excludes
     rational fixed points in (0,1/2); a Sturm sequence gives one root.
  Bedrock (T1+T3): polynomial algebra over Q plus the Gauss lemma; the same operator gives the 5-to-1 threshold 7(1-2p)^2 = 3 and the crossover.

## 3. Honest gaps (declared, not peeled past)

1. Hudson is proved forward only; the converse (nonnegative Wigner
   function implies stabiliser mixture for pure states) is not proved.
2. The two routines purify Clifford-inequivalent states, so the crossover
   compares scalar error maps, not interchangeable protocols.
3. The reduction from physical circuits to the two noise models is taken
   from the literature, outside the formal development; tensor factorisation
   of the trace is confirmed only by exact 32x32 matrices in the independent
   checker, not in the proof assistant.
4. Thresholds are stated over Q with rational brackets; real-root
   existence from sign change plus continuity is unavailable in Init.
## 4. Next-wave formalisation unlocks

1. Converse Hudson in d=3 via exact convex hull: enumerate the 12 stabiliser
   projectors and decide membership of any rational W-nonnegative pure state
   in their convex hull by formalising Farkas duality over Q. Closes gap 1
   and generalises the sharp t=3/4 segment to all pure states.
2. MacWilliams/Fredholm bridge into CSS and hypergraph-product LDPC
   thresholds: the proved acceptance identity for any binary check matrix
   and rational error rate, combined with the F_2 Fredholm duality, turns
   weight enumerators into formal logical-error-rate bounds, enabling
   machine-checked threshold statements for LDPC families.
