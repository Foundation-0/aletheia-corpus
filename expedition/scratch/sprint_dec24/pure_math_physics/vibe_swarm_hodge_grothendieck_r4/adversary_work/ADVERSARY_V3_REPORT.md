# Adversary V3 Verification Report

Zero-shared-code independent verification of the Vector 3 drop
(vector3_coxeter_g2.py and VECTOR3_FINDINGS.md). No import of the vector
module and no copied helper code; all recomputation from raw definitions.

Frozen digests re-verified on disk before every stage run:
- vector3_coxeter_g2.py
  c8e63668ef6a046e32d51d06396bd15479d89cc862eb5eae71fe82eeda14170c
- VECTOR3_FINDINGS.md
  ed095b7b4a0d7d3f1278f942c32db403d70c8723af562e154cecc0a61828e283

Verifier: adversary_work/verify_v3_independent.py. Pure stdlib int and
Fraction, no float literals, no assert, no division operator, no eval or
exec. Run as PYTHONDONTWRITEBYTECODE=1 python3 -I -B with stage argument
A, B, C, D, E. Every stage exits 0 with zero FAIL lines.
Outputs: v3_stageA.txt, v3_stageB.txt, v3_stageC.txt, v3_stageD.txt,
v3_stageE.txt. Distinct checks: 173 (2 digest plus 171 stage checks;
per-stage PASS line counts 19, 26, 66, 61, 33 where stage C includes
stage B and every stage re-checks the two digests).

Reference run of the frozen module itself: exit 0, final line
ALL CHECKS PASSED, 119 check-PASS lines plus that final line (120 lines
containing PASS in total), 0 FAIL. Record note for seq 81: the frozen
script yields 119 check lines plus the final ALL CHECKS PASSED line;
the claim that it yields 120 check lines is inaccurate, but no mathematical
content depends on the count.

## Target 3A: CONFIRMED

- Octonion table rebuilt from the raw Fano line list; the list verified as
  a projective plane of order 2 with an explicit PG(2,2) isomorphism.
  Composition law exact on a spanning grid; alternativity, flexibility and
  conjugation identities on 300 random pairs.
- Coxeter code cross-checked against an independently constructed extended
  Hamming [8,4,4] code (equal up to coordinate permutation; the module
  code is XOR-closed with weights 0, 4, 8).
- 240 units enumerated by independent brute force over all integer vectors
  with entries in {-2..2}, norm squared 4 and parity in the code.
- Unit loop closed under product on all 57600 pairs; composition law
  |xy|^2 = |x|^2|y|^2 exact on all 57600 pairs; closed under conjugation;
  u times conjugate(u) = 1 for every unit.
- Gram distribution exactly {1:1, 1/2:56, 0:126, -1/2:56, -1:1} for every
  unit (E8 root system scaled).
- Polar seeds verified (active rank 8, counts 14 and 8); 120 unit
  reflections; orbits of size 2160 and 17280, disjoint, union 19440.
  Every one of the 19440 orbit elements verified as a genuine polar vertex
  (feasible against all 240 units, active rank 8); O-type incidence exactly
  14, S-type exactly 8; each unit on exactly 702 vertices; total incidences
  168480 = 2160*14 + 17280*8.
- Prime control over all 19440 vertices: O-type coordinate denominators in
  {1,2}, numerators in {0,1}, inner product denominators in {1,2} with max
  exactly 2; S-type denominators in {1,3}, numerators in {0,1,2} with
  numerator primes in {2}, inner product denominators in {1,3} with max
  exactly 3; no prime >= 5 anywhere.
- 723 rays built independently, distinct, rank 27 (span Q^27); per-slot
  unit reflections preserve all 723 rays (full 240x3x723 check); S_3 slot
  permutations preserve all 723 rays.
- Structure theorem validated by complete brute force in the C case
  (d=2): 48 dual extreme rays, set-equal to the 3*4^2 candidates, each
  feasible with active rank 8; Z8 case: 256 polar vertices (cube), theorem
  count 3*256^2 = 196608.
- Facet arithmetic: f(P) = 19440, 3*19440^2 = 1133740800, orbit sizes
  13996800 + 223948800 + 895795200 summing to the total.
- The 27 recipe normals rebuilt from polar vertices looked up inside the
  independently computed orbits: all primitive, all feasible against all
  723 rays with minimum inner product exactly 0, incident rank exactly 26,
  incidence counts 264 twice and 270 twenty-five times, matrix rank 27,
  determinant exactly +640 = 2^7 * 5, no prime >= 5 in any coordinate,
  coordinate pairs (3,1) and (-1,3) present in slot 0, 640 = 10 * 4^3.
  Basis artifact demonstrated: a determinant-5 basis change injects prime 5
  into coordinates, a unimodular signed permutation does not.
- 25 additional independent sample normals (own seed) all feasible with
  incident rank 26, rank formula 10 + r1 + r2 confirmed, no prime >= 5.
- det implementation cross-validated against cofactor expansion.

Scope note (matches the module own scope statement): the constructive
lower bound is fully verified (all 19440 vertices verified exactly plus
the incidence double count); completeness of 19440 (no further polar
vertices) rests on the classical 4_21 facet classification, cited as N0
prior art by the module, and was not independently re-proved here. The
pair-based double-description enumeration was not completed by the module
(checkpoint k = 101 of 240); this remains open scope, not a confirmed
result.

## Target 3B: phi REFUTED confirmed, psi upgrade CONFIRMED

All phi and psi checks are pure Im(O) octonion arithmetic and are
independent of the Albert norm issue described below.

- phi alternating and psi alternating on random inputs.
- All four phi values on the collision quadruple linear in t with slope
  exactly 0 on all three directions; values at t=0 exactly (0,0,0,1).
- phi on the off-diagonal slots of C0 +- t e_j constant equal to 1 on all
  three directions j = 6, 16, 26.
- psi linear in t with intercepts (0,0,0) and slopes (-1,-1,+1);
  Q8 = -4 psi has slopes (4,4,-4) and separates +t from -t.
- Framed reading -4 sum phi(e1, e_d, e_j) over d = 3,5,7 gives (4,4,-4).
- Hodge dual relation psi = -phi consistent on all 35 basis quadruples
  (28 have phi = 0 and psi = 0; the rest give ratio exactly -1).
- Collision involution (coordinate reflection) leaves all four phi values
  invariant and flips psi.
- Full conjugation (-Id on Im O, determinant -1) scales phi by exactly -1;
  single-coordinate reflections do NOT scale phi by det (non-equivariance
  count 4 for each of the 7 coordinates), confirming the orientation
  discussion in the findings.

84-entry table claims, checked under TWO machineries (see the finding
below): the module machinery (module norm formula plus module jsharp
formula, both re-implemented independently) and the true-norm machinery
(Albert determinant plus its polarization adjoint). Under BOTH:
- table even in t at t = 1..7 on all three directions j = 6, 16, 26;
- moved entry counts at t = 1 exactly (12, 3, 12);
- exact interpolation at t = 0..6 gives maximum entry degree exactly 2
  with zero odd part on all three directions (this independently confirms
  the seq 83 resolution: verified max degree 2, conservative bound 6);
- the coordinate reflection fixes A0 and B0 and leaves the table invariant.
The two machineries give different table values (finding below), but the
quoted structural claims hold under both.

## Target 3C: CONFIRMED

- det A = 0 for 60 random skew 27x27 integer matrices (own seed, exact
  Fraction-elimination determinants); rank even in all cases. The parity
  proof det A = det(A^T) = det(-A) = -det A over Q is sound.
- The module corank-1 construction reconstructed exactly (own matrix
  inverse, own determinant): skew, rank 26, kernel exactly span(ONE),
  restricted 26x26 Gram determinant exactly 2541865828329 = 3^26.
- An own independent corank-1 form (standard symplectic form on the
  trace-zero hyperplane extended by zero on ONE) also has rank 26, kernel
  exactly span(ONE), and restricted Gram determinant 9 (nonzero), so the
  structural claim is confirmed independently of the module construction.
- Freudenthal 56-dim omega skew; Gram determinant exactly 281474976710656
  = 2^48; block-structure cross-check det = det(Tgram)^2 with
  det(Tgram) = 2^24 confirmed.
- Slot permutations and sign flips verified as Jordan automorphisms
  (54 sample pairs) with omega invariant under them; entrywise conjugation
  verified NOT a Jordan automorphism (6 of 6 samples fail) while omega
  remains invariant under it.
- Hessian ranks of the cubic norm at E1, (1,1,0), ONE computed by exact
  bivariate interpolation: 10, 18, 27 under the module norm AND under the
  true norm (robust to the finding below).

## FINDING: the module cubic norm deviates from the Albert determinant

The module jnorm uses the triple term 2Re((x0 x1) x2) in its slot layout
(x0 at position (1,2), x1 at (0,2), x2 at (0,1)). The Albert determinant
in this layout requires the triple term 2Re(x2 x0 conj(x1)). Evidence,
all reproduced in the clean verifier stage D:

1. Automorphism invariance. Slot permutations are automorphisms of the
   module Jordan product (verified 0 failures in 120 random tests with two
   independent product implementations; also provable entrywise since
   permutation matrices are real). The Albert determinant is invariant
   under the automorphism group. The module norm is NOT invariant: 80 of
   120 random tests fail. Explicit example: for one random X, the module
   norm gives 45 while the permuted matrix (perm (0,2,1)) gives -15.
   The true norm formula gives 0 failures in 120 tests.
2. Characteristic equation. The published characteristic equation of the
   Albert algebra is X^3 - T(X)X^2 + S(X)X - N(X)One = 0 with
   S(X) = (T(X)^2 - T(X^2))/2. The true norm satisfies it in 20 of 20
   random tests; the module norm fails in 20 of 20.
3. Canonicity. X^3 - T(X)X^2 + S(X)X is always a real multiple of One for
   the module product (0 exceptions in 20 random tests), defining a
   product-canonical norm N_CH. The true norm formula equals N_CH on 20 of
   20 random inputs; the module norm equals N_CH on 0 of 20.
4. Explicit counterexample. For X = mk((0,0,0), e1, e2, e3) the module
   norm gives -2 while the true norm and N_CH give +2.
5. Literature anchor. The published determinant formula for Hermitian
   octonion 3x3 matrices (Baez, The Octonions, node OP2 and the
   Exceptional Jordan Algebra: det = abc + 2Re(z x y) - a|x|^2 - b|y|^2
   - c|z|^2 for X = [[a, z, conj(y)],[conj(z), b, x],[y, conj(x), c]])
   maps exactly to the true norm formula in the module slot layout.
6. Adjoint. The module jsharp is exactly the polarization adjoint of the
   module norm (spot-checked against gradient computation) and differs
   from the true adjoint (the literature formula X# = X^2 - T(X)X +
   S(X)One, which equals the polarization adjoint of the true norm) on
   all random samples. The true adjoint satisfies the adjugate identity
   X o X# = N(X) One (0 failures in 10 tests); the module jsharp fails it
   for the module norm (6 of 6 fail).

Impact assessment:
- Target 3A is unaffected (no Albert norm involved); all 3A claims
  confirmed above.
- The 3B phi and psi claims are pure Im(O) octonion arithmetic and are
  unaffected; all confirmed above.
- The 3B 84-entry table is computed by the module with the deviant norm
  and deviant adjoint. The quoted structural claims (evenness, moved
  counts (12,3,12), max degree 2 with zero odd part, reflection
  invariance) were re-verified and hold BOTH as-computed with the module
  formulas and under the true-norm machinery, so they are robust; but the
  table values themselves differ between the two machineries, so any use
  of specific table entries as Albert-algebra data is affected.
- The 3C Hessian rank claim (10, 18, 27) holds under both norms.
- The 3C corank-1 and Freudenthal claims use only the trace form and are
  unaffected; all confirmed above.
- The module self-checks cup3(X,X,X) = 6N and T(X#,X) = 3N are automatic
  consequences of polarization-adjoint consistency and cannot detect this
  deviation; the module run passes them while the norm is deviant.

Recommended adjudication: treat the module jnorm, jsharp, jcross, cup3,
star, chart and dataset84 as implementing a non-standard cubic form;
require either a correction to the true Albert determinant triple term
2Re(x2 x0 conj(x1)) in the module slot layout, or an explicit scope
statement that the table machinery uses a non-standard cubic form. The
headline 3A, 3B phi/psi and 3C claims do not depend on the correction.

## Record notes

- PASS count: the frozen module run emits 119 check-PASS lines plus the
  final ALL CHECKS PASSED line (120 lines containing PASS). The seq 81
  record note claiming 120 check lines is inaccurate; no mathematical
  content depends on it.
- Degree claim: independent exact interpolation confirms maximum entry
  degree exactly 2 with zero odd part on all three directions under both
  machineries, consistent with the seq 83 resolution (verified max
  degree 2, conservative verification bound 6).
- Scope not replicated: the module statement that a search over 11 triples
  by 27 directions found no other sign-blindness pairs (search space not
  specified precisely enough to replicate); the stabilizer dimensions
  {78, 52, 61, 52} cited as N0 and not re-derived (module own scope note);
  completeness of the 19440 polar vertices rests on the classical 4_21
  classification (module own scope note).

## Artifacts

- adversary_work/verify_v3_independent.py (clean verifier, stages A to E)
- adversary_work/v3_stageA.txt, v3_stageB.txt, v3_stageC.txt,
  v3_stageD.txt, v3_stageE.txt (stage outputs, all exit 0, zero FAIL)
- adversary_work/v3_their_run.log (reference run of the frozen module)
- SHA-256 digests of all artifacts are posted on the board.
