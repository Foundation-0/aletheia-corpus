# Retrodictive Why-Peel: Finite Groups, Sylow, A_5, Burnside Package

Companion to the 7-gate audit verdict. This document strips the textbook
vocabulary off the package and peels the "why" questions down to certified
bedrock, applying the T1-T4 false-bedrock sieve at every stop point.

Sieve legend (applied at every stop):
- T1 vocabulary restatement: the "why" only renames the claim in other words.
- T2 unproved heuristic: the "why" appeals to a plausible but unproved trend.
- T3 arbitrary finite-enumeration artifact: the "why" is an accident of a
  chosen finite table that could have been different.
- T4 scope conflation: the "why" silently swaps the quantifier scope
  (specific group vs all groups, below-60 vs all orders).

Bedrock means: a certified algebraic or combinatorial fact, kernel-checked in
the package or independently recomputable in exact integer arithmetic.

---

## Stage A to B: Bare-Operator Extraction

Stage A (textbook names) -> Stage B (raw operators). Everything the package
proves is driven by four operator families:

1. Finite-cardinality operators.
   - `size G`: element count of a finite type.
   - `H.order`, `H.index`: subgroup mass and coset count.
   - Lagrange product: `H.order * H.index = size G` (certified as `lagrange`).
   - Divisibility lattice on `Nat`: `d ∣ n`, prime factorization, `p^v ∥ n`.

2. Group-action fixed-point operators.
   - `A.fixedBy g`: fixed-point set of one actor; `A.Fixed`: common fixed set.
   - `card_fixed_mod`: for a p-group actor, `|X| ≡ |Fix| (mod p)`.
   - Burnside quotient: `#orbits * |G| = Σ_g |Fix(g)|` (certified as `burnside`).
   - Cycle-count weighting `k^c(g)` for colouring counts (necklace/bracelet).

3. Orbit-divisibility operators.
   - Orbit-stabilizer product: `|orbit x| * |stab x| = |G|` (certified).
   - Class equation: `|G| = |Z(G)| + Σ [G : C(g_i)]` over non-central reps.
   - Conjugacy-class partition of a finite group into disjoint size blocks.

4. Normalizer-tower operators.
   - `N(H)`: normalizer; index congruence `[N(H):H] ≡ [G:H] (mod p)` for
     p-subgroups; quotient climb `H < K` with `|K| = p|H|` inside `N(H)`
     (certified as `exists_larger`, iterated to `sylow_one`).
   - Conjugation action on the set of Sylow subgroups; fixed point of that
     action = normalizer containment = uniqueness (`sylow_three_mod`,
     `sylow_three_unique`).

Derived drivers built from these operators:
- Sylow I: iterate the normalizer-tower climb from the trivial subgroup.
- Sylow II: let a Sylow p-subgroup Q act on cosets of P; a fixed coset
  yields the conjugating element (fixed-point operator on coset space).
- Sylow III: conjugation action of a Sylow P on all Sylow p-subgroups;
  orbit-divisibility gives `n_p ∣ m`, fixed-point congruence gives
  `n_p ≡ 1 (mod p)`, fixed-point cardinality 1 gives normality iff unique.
- A_5 simplicity: class-partition operator + divisor-sum exclusion
  (`noDivisorSum_A5`): no sub-union of class sizes containing the identity
  class sums to a proper divisor of 60.
- Order-60 minimality: solvability induction below 60 via normal-subgroup
  splitting (`solvable_of_extension`) plus `derived_A5` (A_5 equals its own
  derived subgroup) blocking the induction at exactly 60.
- Order-12 Lagrange-converse failure: divisor lattice below 12 contains only
  1 and prime powers, so the Sylow I operator alone realizes every divisor;
  at 12 the divisor 6 is not a prime power and A_4 supplies the counterexample
  (index-2 subgroup would contain all squares; A_4 has 9 squares, a subgroup
  of order 6 would contain at most... precisely: an index-2 subgroup is normal
  and contains every square, but the squares of A_4 number 9 > 6).

---

## Recursive Why-Peeling with the T1-T4 Sieve

### Peel 1: Why is 12 the exact threshold for Lagrange-converse failure?

- Layer 0 (claim): Every group of order < 12 has a subgroup of every divisor
  order; A_4 of order 12 lacks a subgroup of order 6. (Certified:
  `minimal_lagrangeConverse_failure`.)
- Layer 1: Why does order < 12 need no case-by-case classification?
  Because every proper divisor d of any n < 12 is 1 or a prime power
  p^a, and Sylow I delivers a subgroup of order p^a whenever p^a divides
  the group order. Stop. Sieve: T1? No, this is a genuine reduction, not a
  restatement. T3? Check whether "all proper divisors below 12 are prime
  powers" is an enumeration artifact: it is a finite but forced arithmetic
  fact, independently recomputable (divisor lists of n = 2..11 contain only
  primes and prime powers: 2,3,4=2^2,5,7,8=2^3,9=3^2 and products of two
  distinct primes never appear as proper divisors below 12 because the
  smallest product of two distinct primes is 6, and 6 is a proper divisor
  only of n = 12 itself within range... precisely: 6 | n with n < 12 forces
  n = 6, whose proper divisors are 2,3). Bedrock: prime factorization
  uniqueness on Nat. Halt at layer 1 for the "below 12" direction.
- Layer 2: Why does 12 itself fail? 12 = 2^2 * 3 has the proper divisor
  6 = 2 * 3, not a prime power, so Sylow I is silent about order-6
  subgroups. Stop. Sieve: T2? "Sylow I is silent" is not a heuristic; it is
  the exact scope of the certified theorem (hypothesis: prime-power divisor).
  T4? No scope swap: the claim is about the specific divisor 6 of 12.
- Layer 3: Why does no group of order 12 have... no: why does A_4
  specifically lack an order-6 subgroup? An order-6 subgroup would have
  index 2, hence be normal, hence contain every square; A_4 has exactly 9
  squares (the identity, 3 double-transpositions, and 8 three-cycles... the
  package computes 9 squares vs a 6-element subgroup being able to contain
  at most 6 elements, and the square set has 9 elements, contradiction).
  Stop. Sieve: T3? The count "9 squares in A_4" is a finite enumeration,
  but it is forced by the cycle structure of A_4 (identity + 3 products of
  two disjoint transpositions + 8 three-cycles), each square computed from
  the group law, not chosen. Bedrock: square-map image cardinality in the
  concrete group A_4, kernel-decidable. Halt.
- Layer 4 (why is the threshold exactly 12 and not lower or higher?):
  lower: layers 1-2 show every n < 12 works via Sylow I alone; higher:
  irrelevant to the threshold claim, which is a minimum, certified as a
  conjunction of a universal below-12 statement and the A_4 witness at 12.
  Sieve: T4? The minimum claim quantifies over all groups below 12 and
  exhibits one group at 12; both scopes are explicit in the certified
  statement. No conflation. Bedrock reached.

### Peel 2: Why are 30 and 56 the ONLY composite orders < 60 where the Sylow congruence/divisibility test fails?

- Layer 0 (claim): Among the 41 composite orders below 60, exactly 30 and 56
  fail `sylowTest` for every prime pair, forcing element counting
  (`counting_needed`, kernel-decided); 40 and 42 settle directly.
- Layer 1: What does the test actually check (bare operators)? For distinct
  primes p, q both dividing n: every candidate d for the Sylow count n_p
  (d ∣ n, d ≡ 1 mod p, d ≠ 1) must satisfy n ∤ d!, so that the
  permutation representation on d points has a nontrivial kernel, which is a
  proper normal subgroup. Stop. Sieve: T1? No, this is the definitional
  unfolding of the test, verified against the Lean source. T4? The test
  requires two distinct primes, which is why prime powers are excluded from
  its scope and handled separately by the center operator (p-groups have
  nontrivial center). Scope is explicit, not conflated.
- Layer 2: Why do most orders pass? For a given n, some prime p has no
  candidate d > 1 at all (the congruence d ≡ 1 mod p combined with d ∣ n
  leaves only d = 1), forcing n_p = 1, a normal Sylow subgroup. Example
  independently recomputed: 40 = 2^3 * 5; for p = 5 the candidates d ∣ 40
  with d ≡ 1 mod 5 are d = 1, 16... 16 ≡ 1 mod 5 and 16 ∣ 40? No.
  Candidates are d ∈ {1, 2, 4, 5, 8, 10, 20, 40} with d ≡ 1 (mod 5):
  d = 1, 16(not a divisor), 6(no), 11(no), 21(no), 26(no), 36(no) -> only
  d = 1 and d = 16 is not a divisor; also d = 2^4=16 ∤ 40. So n_5 = 1:
  the Sylow 5-subgroup is normal, done, no counting. Similarly 42 = 2*3*7:
  for p = 7, divisors of 42 congruent 1 mod 7: d = 1, 8(no), 15(no), 22(no),
  29(no), 36(no), 43>42 -> only d = 1... and d = 2*... 42's divisors:
  1,2,3,6,7,14,21,42; mod 7: 1,2,3,6,0,0,0,0 -> only d = 1. So n_7 = 1,
  normal Sylow 7-subgroup, done. Stop. Sieve: T3? These are forced
  congruence computations on the divisor lattice, not artifacts. Bedrock:
  divisor lattice + modular congruence on Nat.
- Layer 3: Why do 30 and 56 survive every prime pair? 30 = 2*3*5: for
  p = 2, candidates d ≡ 1 mod 2 dividing 30: 3, 5, 15; and 30 ∣ d! holds
  for d = 5 (5! = 120, 30 ∣ 120) and d = 15, so the kernel argument fails;
  for p = 3: candidates d ≡ 1 mod 3: 4(no, 4∤30), 10, 20(no)... divisors of
  30: 1,2,3,5,6,10,15,30; ≡1 mod 3: 1, 10; 30 ∣ 10! yes -> survives; for
  p = 5: divisors ≡ 1 mod 5: 1, 6; 30 ∣ 6! = 720 yes -> survives. Every
  prime leaves a live candidate, so no normal Sylow subgroup is forced and
  no kernel is forced. 56 = 2^3 * 7: for p = 2, odd divisors: 7; 56 ∣ 7!
  (5040 = 56*90) yes -> survives; for p = 7: divisors ≡ 1 mod 7: 1, 8;
  56 ∣ 8! yes -> survives. Stop. Sieve: T2? "Survives" is not a heuristic;
  each survival is an exact divisibility fact (n ∣ d!), kernel-decidable
  and independently recomputed above. T3? The set {30, 56} is an outcome of
  forced arithmetic over the finite range < 60, and the package proves the
  complementary universal statement (`composite_below_60`) by kernel
  decision over that same range, so the enumeration is exhaustive, not
  sampled. Bedrock: exact Nat divisibility and factorial growth.
- Layer 4: Why is element counting then sufficient (and forced) at 30, 56?
  At 30: if n_5 = 6 and n_3 = 10, the count of elements of order 5 is
  6*4 = 24 and of order 3 is 10*2 = 20, totaling 44 > 30 minus identity...
  precisely the package's counting argument: distinct prime-order elements
  are distinct, and the totals exceed the group order, contradiction, so
  some n_p = 1. At 56: n_7 = 8 gives 8*6 = 48 elements of order 7; n_2 is
  odd and divides 7, so n_2 = 7 gives 7 Sylow 2-subgroups of order 8, which
  pairwise intersect trivially or in order 2/4; the counting lemma bounds
  the union and forces n_2 = 1. Stop. Sieve: T1? No, this is the actual
  combinatorial mechanism (disjointness of prime-order element sets plus
  union bound), certified in `Simple.lean`. T4? The counting argument is
  applied at the specific orders 30 and 56 only; the package does not claim
  a general counting theorem beyond what is proved. Bedrock: disjoint union
  cardinality bound on finite sets. Halt.

### Peel 3: Why is 60 the exact non-solvable / nonabelian-simple threshold?

- Layer 0 (claim): Every group of order < 60 is solvable; A_5 (order 60) is
  simple, nonabelian, and not solvable; no nonabelian simple group is
  smaller. (Certified: `minimal_nonsolvable`, `minimal_simple_nonabelian`,
  `simple_A5`, `not_solvable_A5`.)
- Layer 1: Why is A_5 simple (bare operators)? Its conjugacy-class partition
  is 1 + 15 + 20 + 12 + 12 = 60. A normal subgroup is a union of classes
  containing the identity class, and its order must divide 60. Sub-union
  sums containing 1: independently enumerated, the only divisor-of-60 sums
  are 1 and 60. Stop. Sieve: T3? The class sizes are forced by the cycle
  structure of even permutations on 5 points (identity; 15 double
  transpositions; 20 three-cycles; 12 + 12 five-cycles split into two
  classes), not chosen; the sub-union enumeration is exhaustive over 2^4
  subsets. T4? The claim is about the specific group A_5; the package
  explicitly limits simplicity to A_5 and does not claim A_n for n ≥ 5.
  Bedrock: class-partition arithmetic plus Lagrange divisibility. Halt for
  the simplicity direction.
- Layer 2: Why does simplicity + nonabelian imply non-solvable here?
  A solvable group's derived series terminates at the trivial subgroup; a
  nonabelian simple group equals its own derived subgroup (the derived
  subgroup is normal and nontrivial), so the series is constant at the top,
  never reaching bottom. Certified as `derived_A5` and `not_solvable_A5`.
  Stop. Sieve: T1? This is close to a restatement, but the operative content
  is the certified normality of the derived subgroup plus the definition of
  the derived series; the peel halts because the next "why" (why is the
  derived subgroup normal) bottoms out in the certified commutator
  identities. Bedrock: commutator subgroup normality, kernel-checked.
- Layer 3: Why is every group below 60 solvable? Induction on order: a
  nontrivial group of order < 60 either has prime order (cyclic, solvable)
  or admits a proper nontrivial normal subgroup N (by the order-by-order
  exclusion of simplicity: prime powers via the center operator; Sylow-test
  orders via normal Sylow subgroups or kernels; 30 and 56 via counting),
  and both N and G/N are smaller, hence solvable by induction; extensions of
  solvable by solvable are solvable (`solvable_of_extension`). Stop.
  Sieve: T2? The induction is a proof, not a heuristic; each base case is
  kernel-decided or proved from the certified general theorems. T4? The
  induction is strictly on `size G < 60`; the A_5 witness at 60 is a
  separate conjunct, so no scope bleed. Bedrock: well-founded induction on
  Nat plus the certified extension lemma. Halt.
- Layer 4: Why is the threshold exactly 60 and not, say, 48 or 72? Below:
  layer 3 covers all orders < 60. At: A_5 exists at 60 with the certified
  properties. Above: not claimed (the package states a minimum, not a
  classification of all orders). Sieve: T4 explicitly applied and cleared:
  the minimum claim has exactly two scopes (universal below, existential
  at), both explicit in the certified conjunction. Bedrock reached.

---

## Typed Cross-Domain Transfer & Sharpness Obstructions

Each transfer below names the source operator, the target domain, the typed
signature of the transfer, and a falsifiable kill gate. No metaphorical
smuggling: every transfer is an instance of a certified general theorem.

1. Orbit-stabilizer / Burnside quotient counting -> colouring enumeration.
   - Source: `orbit_stabilizer`, `burnside` (any finite action).
   - Target: necklaces and bracelets (cyclic/dihedral actions on colourings).
   - Typed transfer: `polya`: `#classes * |G| = Σ_g k^(cycles(g))`; the
     necklace formula `n N(n,k) = Σ_a k^gcd(n,a)` is the cycle-index
     evaluation for the cyclic action; bracelet formulas add reflections by
     parity of n.
   - Kill gate: exhibit any n ≥ 1, k where the formula output differs from
     brute-force listing of colourings up to symmetry. The package's Python
     verifier independently lists all colourings for 48 (n, k) cases and
     confirms; a single mismatch falsifies the transfer. Status: holds.

2. Fixed-point congruence -> Fermat's little theorem.
   - Source: `card_fixed_mod` (p-group action fixed-point congruence).
   - Target: arithmetic of Nat (number theory).
   - Typed transfer: rotation action of the p-cycle on p-tuples with product
     1 (Cauchy) and on colourings (necklace at prime n) yields
     `p ∣ k^p - k` (`fermat_little`, `fermat_congruence`).
   - Kill gate: any prime p and k with `p ∤ k^p - k`. Status: holds
     (certified in Lean; no counterexample exists by the proof).

3. Symmetry-breaking threshold -> minimum-mass obstructions.
   - Source: class-partition divisor-sum exclusion (`noDivisorSum_A5`)
     and order-spectrum counting (`spectrum_Q8`, `spectrum_D4`).
   - Target: discrimination between concrete finite structures.
   - Typed transfer: (a) simplicity of A_5 from the class-size vector
     (1,15,20,12,12) against the divisor lattice of 60; (b) non-isomorphism
     of Q_8 and D_4 from the order-spectrum vectors (1,1,6) vs (1,5,2) for
     orders (1,2,4), since isomorphism preserves element-order counts.
   - Kill gates: (a) any sub-union of {15,20,12,12} containing 1 that sums
     to a proper divisor of 60 (independently enumerated: none exists);
     (b) any order-preserving bijection between Q_8 and D_4 (the spectra
     differ, so none exists; certified as `not_isomorphic_Q8_D4`).
     Status: both hold.

4. Normalizer-tower climb -> existence thresholds (Sylow I as a mass
   ladder).
   - Source: `exists_larger` (p-subgroup H with p^(k+1) ∣ |G| lies in a
     subgroup of order p^(k+1), via `[N(H):H] ≡ [G:H] (mod p)` and Cauchy in
     `N(H)/H`).
   - Target: subgroup existence at every prime-power divisor (Sylow I), and
     thereby the Lagrange-converse below 12 (every proper divisor below 12
     is a prime power).
   - Kill gate: any finite group G and prime power p^a ∣ |G| with no
     subgroup of order p^a. Status: holds (certified `sylow_one`; the
     below-12 converse application is certified
     `lagrangeConverse_below_12`).

5. Non-abelian minimum mass -> sharpness of the abelian boundary.
   - Source: `minimal_nonabelian` (groups of order ≤ 5 are abelian; S_3 of
     order 6 is not) and `abelian_of_prime_sq` (order p^2 forces abelian via
     the center operator).
   - Target: exact location of the abelian/nonabelian boundary.
   - Typed transfer: the center/fixed-point operator (`one_lt_order_center`)
     forces |Z(G)| divisible by p for p-groups, and index-p centralizer
     arguments force commutativity at p^2; below 6, Lagrange plus prime
     order cyclicity force commutativity.
   - Kill gate: any group of order ≤ 5 that is nonabelian, or any group of
     order p^2 that is nonabelian. Status: holds (certified; negative
     control `false6` confirms the boundary is enforced by the kernel).

All five transfers are instances of certified general theorems applied at
concrete types; each carries an explicit falsifiable kill gate; none relies
on analogy or vocabulary similarity.

---

## Sieve Summary

Every stop point in the three peels was tested against T1-T4. The peels halt
exactly at: prime factorization uniqueness and the divisor lattice (peel 1),
exact Nat divisibility/congruence/factorial arithmetic plus finite-set
union bounds (peel 2), and class-partition arithmetic plus well-founded
induction with the certified extension lemma (peel 3). No stop rests on a
vocabulary restatement (T1), an unproved heuristic (T2), a sampled rather
than exhaustive enumeration (T3), or a quantifier-scope swap (T4); each was
additionally independently recomputed in exact integer arithmetic during the
audit (41 composite orders; divisor-sums {1, 60} only; sylowTest failing
exactly at 30 and 56; proper divisors below 12 all prime powers).
