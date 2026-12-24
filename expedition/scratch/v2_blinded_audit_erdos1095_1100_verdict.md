# Referee report: Erdős #1095 (carry sieve) and #1100 (G(8) = 62)

**VERDICT_1095_ASYMPTOTIC:** PASS

**VERDICT_1100_G8_EXACT:** PASS_WITH_MINOR_FIX

**MINIMAL_COUNTEREXAMPLE_OR_GAP:** I found no counterexample and no fatal gap in either proof.

- The proof of limsup log g(k)/k ≤ C = 1 − γ − log(π/4) holds up line by line. C ≈ 0.66435, which is just under 2/3. (It is not 0.18; that number is 1 − 2·log(3/2), the saving in the U(K) section.)
- The weakest point for #1100 is `chambers.cpp:84-92`. The AVX-512 pruning table is checked against the scalar version only for the first 7-atom order on each thread. That check fails only if a pruning bug cuts a branch that leads to a 63-scoring order. My fix: run `verify.py --full` once built with `-DSCALAR`, or check the two tables on every order. That makes the completeness of the 128-leaf list independent of the vector code. I compared the vector and scalar code by hand (offsets, masks, update order, overflow) and found no difference, so this is repairable and almost certainly harmless.
- I had only file-reading tools, so I could not run `verify.py`, `replay.py`, `mutations.py` or the C++ search. Everything computational below comes from reading the code, not running it.

**JOINT_PR_READINESS:** READY, with the merge gated on one logged scalar run of `verify.py --full`.

## Audit findings

**#1095: setup (a)**
- `carry.md:26`: the valuation formula counts every power p^e and matches Kummer's theorem.
- `carry.md:77-93`:
  - Primes p ≤ Y appear in M to power e+1, so n ≡ −1 on every digit an index j ≤ K can use.
  - For p > Y, p² > K. So only two digits matter, and omitted primes divide L_K exactly once.
  - p ∥ M for retained primes, so t ↦ second digit is a bijection mod p.
  - For omitted primes, r_p + h < p means no wraparound and ⌊j/p⌋ = ⌊k/p⌋.
  - The two rejection lists are disjoint, and the density u_p is correct.
- `carry.md:97, 116`: independence is not smuggled in.
  - It holds exactly over a full CRT period.
  - Each monomial of the X_p is a union of at most K^j residue classes. Counting the mixed mod-p/mod-p² list, a_p·p − (a_p − 1)s_p is correct and at most K.
  - So the error on any T consecutive t is at most K^j/T, and nothing beyond CRT is assumed.

**#1095: the polynomial minorant (b)**
- `carry.md:100-104`: the full sum of P_d over all subsets is 1{B=0}. At X = 0, G = Pr(B ≤ d)² ≤ 1, and elsewhere (1 − B) ≤ 0. So G ≤ 1{B=0} holds.
- `carry.md:107-112`: I re-derived both identities.
  - Orthogonality: E[P_d²] = δ·Pr(B ≤ d).
  - On X_p = 1, P_d = (1 − u_p)·(degree-exactly-d part). Hence E[X_p P_d²] = δ·u_p(1 − u_p)·Pr(B − X_p = d).
  - The sign is right: E G = E P² − E[B P²].
- `carry.md:114`:
  - The boundary bound Σ u_p(1−u_p)Pr(B−X_p=d) ≤ (d+1)Pr(B=d+1) ≤ N·Pr(B>d) uses independence. This is valid in the full-period model.
  - The fourth moment is at most N + 3N². So Pr(B − μ > N^{5/6}) = O(N^{−4/3}), giving E G ≥ δ/2.
- `carry.md:118-124`:
  - The absolute coefficient sums are at most 2^N for P_d and (N+1)·4^N for G. The degree is at most 2d+1, and reducing X² = X only shrinks these.
  - With the stated T, the discrepancy is at most δ/4, so some t in any window has B = 0.

**#1095: costs and constants (c)**
- `carry.md:128-131`: no hidden blowups.
  - 4^N = e^{o(k)}, log(1/δ) = O(N) because u_p ≤ ½ + K/Y², and N^{5/6}·log K = o(k).
  - Retained primes and second-digit terms add only o(N) to μ. ∏_{p≤Y} p costs o(k).
- `carry.md:137-141`: omitting p saves log p − 2u_p·log K, which is about log k·(1 − 2f(p/k)). The rule "omit when r_p + h < p/2" is exactly the condition that this is positive.
  - Primes below ηk contribute O(η), even though their individual savings can be negative.
- `carry.md:143-149`: I redid the integral on [j, j + ½) and get 1/j − 2·log(1 + 1/(2j)). The Γ-product and Stirling step give exactly γ + log(π/4), using Γ(3/2) = √π/2.
- `independent.py:106-109`: stopping the alternating series at the negative i = 15 term gives a valid lower bound above 1/3. All summands are positive, so C < 2/3 is rigorous. The margin is 0.0023.
- `carry.md:153-163`: the U(K) bounds of ½ and 2·log(3/2) ≈ 0.81 check out. The integral is ∫_{2/3}^{1} (3 − 2/t) dt.
- `carry.md:31-73`: the divisibility and obstruction claims are all correct:
  - the ratio set {1/3, 1/2, 2/3, 1, 2};
  - b | k and a | k+1;
  - m | (a−b)(2a−b);
  - the two valuation identities for the k → k+1 step.
- Editorial only:
  - `carry.md:71`: the Newton-polygon sentence adds nothing and should be cut.
  - `carry.md:5`: state C ≈ 0.6644.

**#1100: lower bound**
- I multiplied out the factorisation by hand and it equals 87 199 022 572 422 827. I checked 1613 and 1951 for primality by trial division.
- The score of 62 is checked two ways that I read: mask-AND in `verify.py:47-59` and actual gcds in `independent.py:113-120`. The logic of both is correct. I did not execute them.

**#1100: upper bound**
- `chambers.md:20-22`: the order is strict, and by permuting atoms we may assume increasing weights. Complementation reverses the order. Two masks above the midpoint both exceed W/2, so they cannot be disjoint. Hence score = 1 + (disjoint steps in the first half).
- `chambers.md:38-45`: the merge has exactly two choices per step.
  - The completion is consistent: the complement of X_k is Y_{N−1−k}.
  - I checked that j ≤ hi[i] ≤ i keeps the emitted prefix closed under subsets. So the reduced entries in the intersecting case (`cpp:169-173`) have always been placed, and their positions are current.
- `chambers.cpp:189-199`: the translated constraints (b_p ≤ q, or b_p ≥ q+1) are necessary conditions, and the conflict tests are correct.
  - Skipping p + q ≥ N, and never pinning lo/hi for already-placed X_p, can only weaken pruning. Both are sound.
- I looked for a missing symmetry case: none. Every realisable 8-order restricts to a realisable 7-order with increasing weights, so coverage holds by induction.
- Pruning that is only justified for realisable orders (the cap, and hi = 0 up to {h}) can only remove orders that are not realisable anyway.
- `chambers.md:51-57`, `cpp:30`: each of the three cap conditions is necessary. For Y_63 I re-derived w(a_64) ≤ w(a_63) + w_h < w(Y_63).
- `chambers.md:59-68`, `cpp:43-44`: the dual-potential recurrence is right:
  - D(old, a_j ∪ t) = D(old, a_j), and two shifted entries always intersect;
  - a forbidden Y move is dominated by the X move;
  - the terminal value 1 accounts for the central edge.
  - So pruning when score + potential < 63 is sound.
- Farkas certificate: I counted bits by hand. The masks {18, 136, 81, 39} and {33, 19, 134, 88} cover each atom with the same multiplicity, so the four strict inequalities sum to 0 < 0.
- For leaf 0 of `certificate.json` I decoded bytes 15→16, 33→34, 61→62 and 83→84. They are 33<18, 19<136, 134<81 and 88<39, as claimed.
  - `verify.py:84-87` repeats this check for all 128 leaves and checks each score is exactly 63.
- Census numbers: 1, 1, 2, 14, 516 realisable orders for 1–5 atoms match Maclagan's counts of boolean term orders. 214 580 603 matches farilyaz's count at 7 atoms. The relaxation counts (546 at 5 atoms, and so on) are supersets of these, as they should be.
- `fibonacci.md`: I only sanity-checked it, not audited it. D_3 = 54 ≤ 62 and F_{m+5} = 8F_m + 5F_{m−1} are consistent, and the Bertrand prime choice preserves the integer order.
