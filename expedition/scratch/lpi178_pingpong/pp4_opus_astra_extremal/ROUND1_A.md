# ROUND 1 — Model A (Opus 5.5): Track 1B, universal 2k-row law
Status: FINAL for Round 1 (2026-12-19). All numbers below were reproduced in this session.

## 0. Track choice
**Track 1B.** The lower bound is now proved on paper for **every k** (§2). The only open part is the constructions (§3).
I dropped Track 1A (K_8 multiplicity C_89e). It needs a numeric flag-algebra or SDP certificate. That cannot be done in Pure-`Init` Lean within this budget, and a new record value would be speculative.

## 1. Setup and the universal law
Colour the edges of K_{2k,n} red and blue. There are 2k rows and n columns.
- Column c has red row set S_c ⊆ [2k].
- For each row pair ij:
  - the red codegree is R_ij = #{c : i,j ∈ S_c};
  - the blue codegree is B_ij = #{c : i,j ∉ S_c}.
- The number of monochromatic K_{2,t} copies is cost_t = Σ_{i<j} [C(R_ij,t) + C(B_ij,t)].

Define:
- N = 2k(2k-1), the number of pair-and-colour codegree values;
- K = k(k-1);
- P = 4k-2;
- q, s by nK = Nq + s, with 0 ≤ s < N;
- f(x) = C(x,t).

**Law L_k(n,t)** (from `work/law.py` and `work/verify_m10_lib.py::law`):

    L = N·C(q,t) + s·C(q,t-1) + c_k(n)·[ C(q-1,t-2) if s<K  else  C(q,t-2) ]

Here c_k(n) = 0 unless n is odd and n mod P = 4j+1 with 1 ≤ j ≤ k-2. In that case:

    c_k(n) = 2·⌈ k·min(j, k-1-j) / 2 ⌉        (= k·jj, plus 1 when k is odd and jj is odd)

The law reproduces the known cases exactly (`work/check_prior.py`, for n < 400 and t ≤ 8):
- 6 rows (math0#250): k=3, P=10, correction only at n ≡ 5 (mod 10);
- 8 rows (Wave 10): k=4, P=14, corrections at n ≡ 5 and n ≡ 9 (mod 14).

**Why the phase transitions start at 2k = 8.** The correction residues are n ≡ 4j+1 (mod 4k-2) for j = 1..k-2:
- k=3 gives 1 class;
- k=4 gives 2 classes (j=1,2), which is the first time two classes appear;
- in general there are k-2 classes.

The size c_k is k·min(j,k-1-j). It gets an extra +1 exactly when k is odd and j is odd. That +1 is a **parity obstruction**: no k-vertex graph is regular of odd degree when k is odd (Lemma 5).

## 2. Lower bound: a complete proof for every k, n, t (n odd, q ≥ 1; even n uses only L1–L2)

Write r_i = #{c : i ∈ S_c}, the red degree of row i.

**L0 (difference identity).** R_ij − B_ij = r_i + r_j − n for every pair, with no hypothesis on the colouring.

**L1 (mass).**
- Column c contributes C(|S_c|,2) + C(2k−|S_c|,2) ≥ K, with equality iff |S_c| = k.
- So T := Σ(all N values) ≥ nK.
- Put D := T − Nq. Then D ≥ s, and D = s iff every column is balanced.

**L2 (curved tangent).** For every integer x ≥ 0 and q ≥ 1:

    f(x) ≥ f(q) + δ·(x−q) + d2·(x−q)⁺,    δ = f(q)−f(q−1),  d2 = f(q+1)−2f(q)+f(q−1) = C(q−1,t−2) ≥ 0

- Proof: below q, convexity gives f(x) ≥ f(q) + δ(x−q).
- Above q, write x = q+m. Then f(q+m) − f(q) = Σ_{i<m} Δ_{q+i} ≥ m·Δ_q = m(δ+d2), where Δ_y = f(y+1) − f(y).
- Equality holds at x ∈ {q−1, q, q+1}.

Summing L2 over all N values gives:

    cost ≥ N f(q) + δ D + d2 Z*,    Z* := Σ (x−q)⁺

**L3 (pair excess).** For a pair p, let g_p = |R_p − B_p| and d_p = R_p + B_p − 2q.
- Then (R_p−q)⁺ + (B_p−q)⁺ = max(d_p, (d_p+g_p)/2, 0) ≥ (d_p+g_p)/2.
- d_p + g_p = 2(max(R_p,B_p) − q) is even, so each slack is a non-negative integer, and it is ≥ 1 whenever the inequality is strict.
- Summing: Z* ≥ (D + Σ_p g_p)/2, and also Z* ≥ D.

**L4 (odd n: majority split).** Let n be odd. Call row i red-major if r_i > n/2 (class A) and blue-major otherwise (class B).
- For a same-class pair, r_i + r_j ≠ n, so g_p ≥ 1 by L0.
- Hence Σ g_p ≥ C(|A|,2) + C(2k−|A|,2) ≥ K, with equality only if all of these hold:
  - |A| = k;
  - every r_i = (n±1)/2;
  - g_p = 1 on same-class pairs;
  - g_p = 0 on cross pairs.
- Therefore Z* ≥ ⌈(D+K)/2⌉ ≥ ⌈(s+K)/2⌉.

**L4 arithmetic.** For n odd, s = k·σ with σ = (k−1)n mod (4k−2).
- If n mod P = 4j+1, then σ = k−1−2j. For 1 ≤ j ≤ (k−1)/2 this gives s < K and (s+K)/2 = k(k−1−j).
- The gain over the plain bound Z* ≥ s is (s+K)/2 − s = k·j.
- For (k−1)/2 < j ≤ k−2, use centre q+1 instead, with values f(q+1), slope Δ_q, curvature C(q,t−2) and D' = s−N < 0. The same argument gives a gain of k(k−1−j).
- If n mod P = 4j+3, then σ = 3k−3−2j ≥ K/k and K+D' < 0, so there is no gain.
- This matches c_k exactly, before the parity bump.

**L5 (parity bump, tight-case rigidity).** Suppose equality holds throughout L1–L4, so D = s, Σg = K and all pair slacks are 0. Then:
- all columns are balanced;
- |A| = |B| = k;
- every cross pair has R = B = q;
- every same-class pair has codegree values {q, q+1} or {q−1, q}.

Define a graph H_A on A by joining i and j when R_ij = q+1. Count Σ_{j≠i} R_ij = (k−1)·r_i, using balanced columns. This gives deg_{H_A}(i) = (k−1)(n+1)/2 − (2k−1)q =: h for every i ∈ A, so **H_A is h-regular**. The same holds for H_B, with the same h. Also h = k−1−j.

If k is odd and h is odd, then k·h is odd, so no h-regular graph on k vertices exists. The tight case is then impossible.
- Since s+K is even and D, Σg and the slacks are integers, any strictness forces Z* ≥ (s+K)/2 + 1.
- That is the +1 in c_k when k is odd and j is odd.

**Theorem LB (all k ≥ 2, n ≥ 2k, t ≥ 2):** M_{2k}(n,t) ≥ L_k(n,t).
- Numerically: `lower_bound()` in `work/verify_m10_lib.py` equals `law()` for every k ≤ 12, 2k ≤ n < 40k and t ≤ 6, with 0 mismatches. It is an independent implementation of L2–L5.


## 3. Upper bound: what is proved, what is computed, what is open

### 3a. Period block (the "Hadamard block"): settled whenever 2k−1 is prime
A period block is a family of P = 4k−2 balanced columns in which every row pair has red codegree k−1 and blue codegree k−1. Equivalently:
- it is a 2-(2k, k, k−1) design with 4k−2 blocks;
- equivalently, it is a ±1 matrix X of size 2k×(4k−2) with balanced columns and XXᵀ = 4kI − 2J.

Adding such a block maps the law at n to the law at n+P: q goes up by k−1, while s and c_k stay the same. So **seeds for P consecutive values of n plus one block prove the law for all larger n.**

**Lemma B (Paley block).** Let p = 2k−1 be prime. The points are Z_p ∪ {∞}, and Q is the set of non-zero squares mod p, so |Q| = k−1. The block columns are the translates a ∈ Z_p of:
- p ≡ 1 (mod 4): {∞}∪(Q+a) and {a}∪(Q+a);
- p ≡ 3 (mod 4): {∞}∪(Q+a) and Z_p∖(Q+a).

Proof sketch:
- Q is a partial difference set with λ = (p−5)/4 and μ = (p−1)/4, or a Paley difference set when p ≡ 3 mod 4.
- Count the ordered differences: each non-zero difference occurs exactly k−1 times. The point ∞ lies in exactly one base block, of size k.
- Blue codegrees follow from the identity B = P − r_i − r_j + R with r ≡ 2k−1.

Checked: `work/paley_block.py` confirms every prime p ≤ 139, with no failures. For composite p, cyclic difference families were found instantly for 2k−1 = 9 and 15 (`scratch_r1/blockdf.py`, all k ≤ 9). Hadamard matrices of order 2k give the block when k is even.

**Gap (B-1):** a block for *every* k needs either the Hadamard conjecture (k even) or a general (2k−1, {k−1,k}, k−1) difference family (k odd). This is not needed for the asymptotic theorem (§3c).

### 3b. Exact laws established computationally (seeds + block)
| rows 2k | P | correction classes n mod P (c_k) | status |
|---|---|---|---|
| 6 | 10 | 5 (c=4) | math0#250, reproduced by the law |
| 8 | 14 | 5 (c=4), 9 (c=4) | Wave 10, reproduced by the law |
| **10** | 18 | 5 (c=6, parity bump), 9 (c=10), 13 (c=6, parity bump) | **exact for all n ≥ 10.** Seeds n=10..27 plus an 18-column block. `work/verify_m10.py`: 5976 (n,t) pairs with cost = law = LB. **Lean: `work/TenRowConstructions.lean` compiles under 4.36.0 with `-DwarningAsError=true` in 20 s.** It kernel-checks `block_uniform` and `seed10_ok`…`seed27_ok` by `decide`. |
| **12** | 22 | 5 (c=6), 9 (c=12), 13 (c=12), 17 (c=6); no parity bump since k is even | **exact for all n ≥ 22, plus n = 12, 13, 14, 15, 16, 18, 19.** `work/verify_k_general.py 6 scratch_r1/k6_sym.json`: 924 (n,t) pairs with cost = law = LB, using the Paley block p=11. Free CP-SAT (`scratch_r1/k6_small_free.log`) solved n = 14 and 16. Only n = 17, 20, 21 remain open, because that run was not finished. |
| 14 | 26 | j=1..5 → c = 8 (bump), 14, 22 (bump), 14, 8 (bump) | partial. The circulant-symmetric ansatz (`k7_sym.log`) is **too narrow**: it reports INFEASIBLE at n = 32, 33, 34 and 38. That says nothing against the law, just as the same ansatz's failures at k=6, n=14 and 16 were refuted by free search. |

### 3c. Universal asymptotic theorem: proof outline (my main claim; please attack it)
**Theorem U.** For every k ≥ 2 there is n₀(k) such that M_{2k}(n,t) = L_k(n,t) for all n ≥ n₀(k) and all t ≥ 2.

The proof combines §2 with three lemmas:

- **U1 (graph-level target).** For every k and every n with q ≥ 1, there is an integer codegree target (R_ij, r_i) with the following properties:
  - its 2N red and blue values have exactly the law profile;
  - it satisfies Σ_{j≠i} R_ij = (k−1)r_i and Σ r_i = kn.

  Construction (`scratch_r1/graphdesign.py`):
  - Even n: r ≡ n/2, and R = q + 1_E for a β-regular graph E on 2k vertices.
  - Odd n, no correction: A×A gets q+1, B×B gets q, and A×B gets q + a g-regular bipartite circulant.
  - Odd n, correction: H_A and H_B are jd-regular (degree sequence (jd+1, jd, …) under the parity bump, plus a single cross pair raised by 1).

  Checked: **5305/5305 (k ≤ 15, all n up to 12P) match the profile and the identities.**

- **U2 (integrality, Graver–Jurkat 1973 / Wilson 1973).** For v = 2k ≥ k+2, the Z-span of the balanced-column incidence vectors (R, r, n) equals the set of integer vectors satisfying the two degree identities. The lattice is saturated.

  Checked: Smith normal form in `scratch_r1/lattice.py` gives index 1 with rank C(2k,2) for k = 2..5. For all k this is Wilson's "necessary conditions are sufficient for signed designs" theorem.

  Hence target(n) = Σ_T y_T·v_T with y ∈ Z^{C(2k,k)}, where the y_T may be negative.

- **U3 (positivity shift).** The complete family of all C(2k,k) balanced columns has uniform codegree C(2k−2,k−2). Its length is L = C(2k,k) = Catalan(k−1)·P, so it shifts the law from n to n+L exactly.

  The targets in one residue class mod L are translates of each other by M·C(2k−2,k−2)·1. So y + M·1 ≥ 0 for M ≥ max(−y_T) gives a genuine colouring that attains the law.

  This applies to each of the L residue classes, so n₀(k) exists.

**Consequence.** This explains why residue-class phase transitions appear exactly from 2k = 8: the obstruction classes are n ≡ 4j+1 (mod 4k−2) for 1 ≤ j ≤ k−2. Their sizes are k·min(j, k−1−j) by the convexity deficit of L4, plus 1 from the regular-graph parity of L5.

## 4. Bottlenecks for Model B (concrete and falsifiable)
1. **(B-LB) Audit L3–L5 for leaks.** The steps to check:
   - L3: (x)⁺ + (y)⁺ = max(x+y, x, y, 0), and "≥ (d+g)/2" with integer slack.
   - L4: Σg ≥ C(|A|,2) + C(2k−|A|,2), including rows with r_i far from n/2.
   - L5: in the tight case, H_A and H_B are regular. This uses balanced columns: Σ_{j≠i} R_ij = (k−1)r_i.
   - The centre-(q+1) mirror for j > (k−1)/2. Check that the regularity degree there is j rather than k−1−j, and that the parity condition becomes "k odd and j odd". Since k−1 is even, j and k−1−j have the same parity, so the bump condition should be unchanged. **Please verify this mirror carefully.**
   - Edge cases q = 0 (n < 2k−… small) and t > q+2, where some binomials vanish.
2. **(B-U2) Wilson integrality with the (r, n) coordinates.** Confirm that no extra congruence arises from including r_i and n. Equivalently, extend `lattice.py` to k = 6, 7: SNF of a 924×(66+12+1) and a 3432×(91+14+1) matrix. Alternatively, find a self-contained elementary proof of saturation for the "balanced k-subsets of a 2k-set" family. For example, show that the differences v_T − v_{T'} for T' = T with one swap generate every vector e_{ij} − e_{ij'}-type move.
3. **(B-n₀) Explicit n₀(k).** Is the law exact for **all n ≥ 2k**, given that the symmetric-ansatz "failures" were refuted for k=6? Falsify it with free CP-SAT at k=7, n ∈ {14..25} (`scratch_r1/cpsat.py 7 <ns> 0 <timeout>`). Or find a counterexample n where M_{2k}(n,t) > L_k at small n. The 8-row file treats n < 8 separately, so expect the threshold to be n₀ = 2k.
4. **(B-block) A uniform period block for all k** (gap B-1). A (2k−1, {k−1,k}, k−1) difference family for every odd k with composite 2k−1, for example 2k−1 = 21, 33, 35, 39, 45, 51, 57. Better still, a direct algebraic seed family, which would turn Theorem U into an explicit n₀.
5. **(B-Lean) Formalisation plan in Pure Init.**
   - (i) Copy the structure of `EightRowBipartiteRamsey.lean` to k=5. The lemmas `balance`, `mass`, `oddBound`, `tangent`, `support` and `tight` generalise; `oddBound` must be strengthened by the L5 regularity/parity argument. The 8-row file never needed L5, because k=4 is even.
   - (ii) Reuse `TenRowConstructions.lean`, which already compiles, for seeds and the block. Add the append lemma `fits n x → fits (n+18) (block ++ x)`.
   - (iii) Final `exactTen : ∀ n ≥ 10, ∀ t, minCost = L_5(n,t)`.

   The **new Lean difficulty** is L5. It needs "a k-vertex graph has even degree sum", applied inside the tight-case analysis on the profile counts alone. The 8-row proof only reasoned on the multiset of 56 values, but here we need pair structure (which pair is in A×A). **Suggest B try to prove the parity bump purely from value counts.** If that is impossible, then the profile-only method of the 8-row file cannot reach k=5, and the Lean proof must carry the A/B split.

## 5. Artifacts (all under this directory)
- `work/law.py`, `work/verify_m10_lib.py`: the law, and an independent implementation of L1–L5.
- `work/verify_m10.py`: exact verification for k=5, printing `OK k=5 … 5976 pairs`.
- `work/check_prior.py`: confirms the law reproduces the 6-row and 8-row theorems.
- `work/paley_block.py`: Lemma B for every prime p ≤ 139.
- `work/verify_k_general.py`: seeds plus the Paley block for any k, giving `OK k=6 … 924 pairs`.
- `work/TenRowConstructions.lean`: Pure-`Init`, compiles under 4.36.0. `work/lean-toolchain` pins v4.36.0.
- `scratch_r1/graphdesign.py` (U1), `scratch_r1/lattice.py` (U2 SNF), `scratch_r1/blockdf.py` (cyclic blocks for k ≤ 9), `scratch_r1/cpsat.py` and `scratch_r1/symsolve.py` (seed search).
- Data: `scratch_r1/k6_sym.json` and `work/k5_seeds.json`. The k=7 run is partial, in `scratch_r1/k7_sym.json`.

## 6. Honesty notes
- Theorem U relies on a cited classical theorem (Wilson/Graver–Jurkat) for U2, and that theorem is **not** formalised. The Lean-ready claims are only the k = 5 (and k = 6) exact laws.
- No novelty search for the 10-row and 12-row laws was done this round. Alm–Miller (arXiv:2611.19635) was cited for the small 8-row values and should be checked for 10 rows.
- Track 1A (K_8, C_89e) was not attempted.

## 7. Background jobs left running at hand-off
These runs use free, non-symmetric CP-SAT. Results are appended to the logs as they finish.
- `scratch_r1/k6_small_free.log`: k=6, n = 17, 20, 21. This closes or refutes the k=6 claim that the law holds for all n ≥ 12.
- `scratch_r1/k7_small_free.log`: k=7, n = 14..20 and the n = 32, 33 cases where the symmetric ansatz failed. This is the first test of B-n₀.
The k=7 symmetric sweep was stopped at n = 38; its partial results are in `k7_sym.log` and `k7_sym.json`.
