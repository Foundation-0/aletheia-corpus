# Recursive Why-Peel: codes, complexes, products, graphs, matroids

Scope: the 928-theorem study (617 theory + 311 certificate verdicts), Lean 4.37.1, core library only.
Method: strip every label to the bare operator, peel layer by layer, and hold each layer to the
T1-T4 false-bedrock sieve:
  T1 finite-case evidence offered as universal law
  T2 circular definition (bedrock defined through the claim)
  T3 unstated side condition (characteristic, finiteness, nondegeneracy)
  T4 analogy offered as identity

## 1. Bare operators (labels stripped)

- Fourier duality on the group (Z/2)^n: characters chi_v(u) = (-1)^(u.v); a sign sum over a
  subspace gives |C| or 0 (Poisson summation); substituting x+y, x-y gives the weight-enumerator
  identity W_C(x+y, x-y) = |C| W_dual(x, y), weight by weight via Krawtchouk numbers.
- Counting bounds, one operator each: Singleton = puncturing is injective below distance d;
  Hamming = disjoint balls of radius t pack the cube; Plotkin = average pairwise distance over
  all pairs; Gilbert-Varshamov = greedy covering of the cube by balls of radius d-1.
- Chain complexes over F2: two check matrices with X Z^T = 0; homology = ker X / im Z^T;
  dimension k = n - rank X - rank Z; the cycle-cocycle pairing descends to classes.
- Tensor products: hypergraph product X = [H1 (x) I | I (x) H2^T], Z = [I (x) H2 | H1^T (x) I];
  X Z^T = 0 by mixed-product identities; Kuenneth: dim H = k1 k2 + t1 t2.
- Tanner graphs: a 4-cycle between two checks iff they share two places, i.e. (H H^T)_ij >= 2
  over the integers; girth >= 6 excludes them; stopping sets and one-round bit flipping.
- Characteristic-2 determinant obstructions: an integer determinant equal to 2 vanishes mod 2
  and survives mod 3 and over Q. Fano F7: binary only. Non-Fano F7^-: not binary.
  U(2,4): ternary only. Tutte: regular = binary intersect ternary (equality, not strict inclusion).

## 2. The peel

Layer 0 (claimed theorems): MacWilliams, the four bounds, homology dimension, hypergraph product
and Kuenneth, 4-cycle and one-round decoding, Fano/non-Fano/U(2,4) representability, regular_iff.
Layer 1: every claim reduces to finite-dimensional linear algebra over F2, F3 or Q: ranks,
kernels, spans, determinants of small explicit matrices.
Layer 2: that reduces to integer arithmetic on finite types: sums over Fin n, polynomial
identities with Krawtchouk coefficients, cofactor determinant expansion, decidable equality.
Layer 3 (bedrock): recursion on Nat/Fin/Int plus quotient soundness and propositional
extensionality. Nothing else. Sieve result per layer:
  T1: rejected at layer 0 for named examples only; every universal claim (all H1, H2, all
      fields, all n) is proved by induction, not by example. The 14,888 small-case scans are
      tests, not proofs, and are labeled as such.
  T2: no circularity: codes, complexes and matroids are defined from matrices and independence
      axioms before any theorem; the certificate reader is proved sound against those definitions.
  T3: side conditions are explicit in the statements: F2 only for MacWilliams and the counting
      bounds; a sign is needed over F3 in the product; d <= n for Plotkin; 3 rows for the
      integer-lift results. Each was caught by a counterexample when omitted
      (plotkin_needs_length, sign_needed, girth_not_enough).
  T4: analogies were corrected where false: the specification asked for regular strictly inside
      binary and ternary; the proved truth is equality (Tutte), with each class strictly larger
      than the regular one (F7 binary-only, U(2,4) ternary-only).
Bedrock certification: kernel recheck of every declaration from an empty environment
(leanchecker --fresh, exit 0); #print axioms on all 928 theorems: 15 use no axioms, 913 use
only propext, Classical.choice, Quot.sound; zero forbidden axioms; zero sorry/admit/unsafe.

## 3. The structural bridge: det = 2 and the mod-p^2 carry

The Fano obstruction and the Witt-carry mod-p^2 tensor lifting obstruction are one phenomenon.
In the Fano case: the columns of the Hamming check matrix satisfy, over F2, the line relation
on {2,4,5}; every integer matrix reducing to it mod 2 has a 3x3 minor with |det| >= 2
(hamming_lift), and the check matrix itself has det = -2 there (fano_det). The relation that
holds mod 2 fails to lift because the integer determinant carries a factor 2: exactly the carry
bit of binary addition, 1 + 1 = 0 (mod 2) with carry 1 into the 2-place. The mod-p^2 tensor
lifting obstruction has the same shape: a tensor relation that holds mod p acquires, on lifting
to Z/p^2, a carry term divisible by p but not by p^2, so the lifted relation fails unless the
carry vanishes. Both are torsion-at-p obstructions to lifting: a mod-p identity plus an integer
lift forces a p-torsion witness (a determinant or a carry) that dies mod p and survives in the
lift. Characteristic 2 is the first instance; the Witt-carry statement is the general-p instance
of the same bedrock layer (integer arithmetic on finite types).

## 4. Two next-wave unlocks

1. Full Tutte excluded-minor certificate for finite matroids: regular iff no minor isomorphic
   to U(2,4), F7, F7 dual, or the remaining excluded minors, each exclusion witnessed by an
   explicit determinant or representability obstruction of the kind already proved, emitted as
   machine-checked certificates in the existing 23-kind format.
2. Lifted-product and balanced-product LDPC chain complexes: formalize the product complex over
   a group algebra with its sign and twist data, prove the Kuenneth-style dimension formula and
   the distance lower bound from expansion of the factor graphs, extending hypergraph_product
   and kunneth beyond the plain tensor product.
