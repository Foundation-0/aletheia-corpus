# Blinded referee verdict: Fang–Huang Question 7.1 disproof and extensions (issue 3644)

## Top-line verdict: **`PASS_WITH_FIXES`**

The main result is correct. For every m ≥ 7, the complement of the prism C_m □ K_2 is a connected vertex-transitive graph H_m. For every n ≥ 2m, some H_m-intersecting family has density strictly above 2^{-e(H_m)}. So vertex-transitivity is **not** sufficient for the all-orders equality asked about in Fang–Huang Question 7.1.

I re-derived every hand proof in Claims A–F line by line and found no mathematical error, gap or counterexample. An independent verifier shares no code with the submission and uses only `int`/`Fraction` arithmetic. It reproduces every finite number that I checked. That includes an independent recomputation of the full 47,132-decision census.

There are **no blocking issues**. The required fixes are minor. They concern packaging and links (artifacts referenced but not shipped in the blinded package), one wording error in the priority paragraph, and one unexplained internal label copied into the source record.

---

## 1. Integrity and reproducibility receipts

| Item | Result |
|---|---|
| `sha256sum -c SHA256SUMS_BLINDED` in the read-only snapshot | **11/11 OK**. Run inside the snapshot, which was never modified. |
| The same check on the working copy `review/work/` | 11/11 OK |
| The submission's own three-mode harness, re-run on the working copy | 9/9 pass. The per-program stdout hashes equal those recorded in the shipped `R4.json`, with Python 3.14.8. |
| Discovery regeneration (`explore_fh3644.py`) | `scratch/recreated.json` is byte-identical to `survey.json` and took 31 s. |
| **Independent referee verifier** `review/referee_recheck.py` | **3/3 modes pass**: `-I -B`, `-I -O -B` and `-I -B -W error`. Each exits 0 with 0 bytes of stderr. Stdout is byte-identical across modes, 2,802 bytes, SHA-256 `f4f130aeef67d94c7e10d6c6a53ebcb804562138deff8eb9d02d0225fea21ebb`. Verifier SHA-256 `0121d3e5ddc1bc83eb700a71291b5b4e719a851d6b485f656ac2ab1c3947262d`. The full receipt and stdout are in `review/referee_r4.json`. |
| Verifier hygiene | 0 bare `assert` statements, because every check goes through `ok(cond, msg)`. No floats: JSON is parsed with `parse_float` set to reject them, and all arithmetic is `int`/`Fraction`. Only the stdlib is used. Nothing is imported from the submission. All runs used `-B`, so no bytecode was written. |

**Referee-side fix to the draft verifier.** The drafted vertex-transitivity check for Claim C used generic backtracking. It ran over 15 minutes without finishing even at 28 vertices, and a stray process from that attempt was found and terminated. I replaced it with an explicit automorphism certificate (`vt_by_generators`). Each generator is checked to be a permutation preserving the edge set, and the orbit of vertex 0 is checked to be all 14a vertices. A negative control (a cross-block transposition) must be rejected, and it is. I also added a `--no-c8` flag, explained under Claim D. The parity receipt was produced with `--no-c8`. Everything else in the receipt is full mode, not quick mode.

### Mapping of claim letters

The audit brief letters claims differently from the submission's `CLAIMS_SPEC.md`. This verdict uses the brief's letters.

| Brief | Content | `CLAIMS_SPEC.md` row | Report section |
|---|---|---|---|
| A | Prism complement disproof (N0) | A (L15) | §2A, L24–39 |
| B | Orders 14 even / 33 odd, square family s ≥ 32 | B (L16) | §2B, L43–54 |
| C | Bounded-degree exponential gap | B (L16, third sentence) | §2B, L56–62 |
| D | Exact spanning optimum | C (L17) | §3C, L66–74 |
| E | k+4 junta theorem for regular targets, and the spectral obstruction | D (L18) and F (L20) | §3D, L76–125, and §4F, L151–177 |
| F | Prior art and scope | — | `PRIOR_ART_FH3644.md`, report L10–12 and L241–243 |

The figures "113 target types / 47,132 decisions" that the brief attaches to E belong to the bounded census (CLAIMS_SPEC row G, report §5G). The junta theorem itself rests on **41** finite decisions. Both were checked, as described under Claim E.

---

## 2. Claim-by-claim audit

### Claim A: prism-complement disproof (N0). **Verified.**

* **Count.** I_14 = 2,390,480 > 2^21 = 2,097,152. The recurrence I_j = I_{j-1} + (j-1)I_{j-2} and the closed form agree for all j ≤ 60 (P1). Also I_14 / 2^21 = 149405/131072, and 2^91 = 2^21 · 2^70, so the headline density at report L3–8 is exact.
* **Induction (L39).** I_{j+2} = I_{j+1} + (j+1)I_j > (j+1)I_j because I_{j+1} > 0. For m ≥ 4 this gives a factor of 2m+1 > 8, so I_{2m} > 2^{3m} for every m ≥ 7. This was checked numerically for 7 ≤ m < 30 in P1.
* **Graph properties (L26).** H_m is (2m−4)-regular with e(H_m) = C(2m,2) − 3m. Every component has at least 2m−3 vertices, and 2(2m−3) > 2m for m ≥ 4, so H_m is connected. Simultaneous rotation and rail swap preserve L_m and hence its complement. P2 checks connectivity, regularity, edge count and vertex-transitivity by exhaustive automorphism search for m = 7–10.
* **Pair condition (L28–30).** A union of two matchings consists of isolated vertices, isolated edges (shared edges), alternating paths and even cycles of length at least 4. The ladder argument is correct: cycles go into disjoint column intervals, and the leftover snake path is cut into segments. The wraparound edges are never needed, and the 2a-cycle on a ≥ 2 columns is valid. P2 enumerates all **243** component types on 14 vertices and embeds each into L_7 **by generic subgraph search**, not by replaying the submission's placement. Its labelled ordered-pair counts sum to exactly I_14^2 = 5,714,394,630,400, which matches report L233. P2 also brute-forces all 583,696 ordered matching pairs at m = 4 as an independent sanity check of the type method.
* **Lifting (L18).** Patterns on a fixed coordinate set, with all other coordinates free, keep the same density and the same pair property for every n ≥ 2m. Correct.
* **Priority.** The public issue (opened 27 Dec 2026, which predates the report) was fetched. Its body already states the H_m construction for m ≥ 7 and n ≥ 2m, the 14-vertex, 70-edge base case, and "2390480 > 2097152". It describes its own proof as awaiting independent review. Report L10 and PRIOR_ART L5 and L36 correctly claim **no priority** (N0) for the negative answer.

### Claim B: square family, and least orders 14 and 33 within the matching construction. **Verified.**

* **Admissibility criterion (L43).** For D on s vertices, containing every "even cycles of length ≥ 4 plus one leftover path" configuration is necessary, since each such configuration is itself a union of two matchings. It is also sufficient, by splitting the path. Correct.
* **Cycle-packing lemma (L45).** The order 0, 1, 3, 5, …, then descending evens, …, 4, 2, 0 uses steps of 1 or 2 inside a segment of b ≥ 4 consecutive vertices. This holds for every even b, and P3 checks every segment explicitly. P3 embeds **all 28,947** union types at s = 32 and **all 36,161** at s = 33 into C_s^2, edge by edge. e(C_s^2) = 2s for s ≥ 5.
* **Vertex-transitivity and connectivity.** The graph is a circulant, so rotation is an automorphism (checked). The complement is (s−5)-regular and connected (checked at s = 32, 33, 37, 41). Nit: the degree argument actually gives connectivity for all s ≥ 9, not just s ≥ 32 (see N1).
* **Exact counts (L47–49).** I_32 = 22,481,059,424,730,751,232 > 4^32 and I_33 = 139,813,029,266,338,603,264 > 4^33, both exact. I_s > 4^s holds for 32 ≤ s < 60, and I_{s+2} > (s+1)I_s gives every s ≥ 32. In particular this covers every prime order p ≥ 37.
* **Sharpness (L54).** The argument is correct. For s ≥ 5, D contains a Hamilton path, so it is connected. D also contains C_4 ∪ P_{s−4}. A transitive complement forces D to be regular. Degree 2 would mean D = C_s, which has no C_4 (checked for s = 5–11). So the degree is at least 3, and at odd order it must be even, so at least 4. The thresholds are I_{2j} ≤ 8^j for j ≤ 6 (I_12 = 140,152 < 2^18) and I_s ≤ 4^s for s ≤ 31. The small cases s ≤ 4 are handled correctly. P1 recomputes the least orders by direct search: **14 (even) and 33 (odd)**. Both are attained, by H_7 and by the complement of C_33^2. The claim is correctly scoped to "this construction" (L54, CLAIMS_SPEC L16: "No unrestricted minimality claim").

### Claim C: bounded-degree exponential gap. **Verified.**

* The target is the lexicographic product C_a[H_7]. Its degree is 10 + 2·14 = **38** for every a ≥ 3 (P4 checks a = 3–6; a = 2 gives 24). It has 14a vertices and is connected (checked).
* **Vertex-transitivity.** Block rotation, together with Aut(H_7) acting independently on each block, is valid because the links between blocks are complete. This is certified for a = 2–6 by explicit generators with full orbit (P4).
* **Ratio.** The edge count is 70a + 196a. The density divided by the fixed-copy value is exactly (I_14/2^21)^a = **(149405/131072)^a** for a = 2–6, compared as `Fraction`s.
* **Pair condition.** Per-block embeddings combine because all required inter-block edges are present. This was verified edge by edge on the combined 14a-vertex embedding for 400 deterministic member pairs at each of a = 3 and a = 4, including the all-empty and all-maximal extremes.
* The restriction a ≥ 4 in report L56 is conservative, since a = 3 also works (nit N3).

### Claim D: exact spanning optimum at n = h. **Verified. No hidden edge case found.**

I checked the parity-vector argument case by case.
* **Tree.** An even subgraph of a forest is empty, so A = B whenever the parity vectors agree. That gives at most 2^{h−1} = 2^{e(D)}. Correct. "Tree" here necessarily means a spanning tree on h vertices. A non-spanning forest would break the equality e(D) = h−1, but it cannot arise as written.
* **Connected odd-unicyclic.** The nonempty even subgraph of any copy is that copy's odd cycle. So distinct members of one class differ in edge-count parity, each class has at most 2 members, and the total is at most 2^h = 2^{e(D)}. Correct. The argument does not depend on which copy σ witnesses a pair.
* **D = C_h.** Distinct members of one class are edge-disjoint and their union is a Hamilton cycle. Three members in one class have degree 1 everywhere, so they are pairwise disjoint perfect matchings. Every other member is then a matching: a vertex of degree 2 would need all three distinct matching edges. There is at most one matching per proper support and at most h−1 pairwise disjoint perfect matchings, so the bound 2^{h−1} − 1 + h − 1 ≤ 2^h holds. Correct. For odd h no perfect matching exists, and the "at most 2 per class" case applies.
* **Machine check (P5).** These checks do not assume the proof's lemmas. They compute exact maximum families by clique search over all omission graphs fitting D. They attain but never exceed 2^{e(D)} for all **12** trees with h ≤ 6, four odd-unicyclic graphs with h ≤ 5, C_4 and C_5. At h = 6 a rigorous two-case bound is used: either all classes have at most 2 members, or a compatible triple exists plus an exact clique of common neighbours. With generic compatibility, it gives at most 64 = 2^6 for C_3 with a 3-path tail, for C_5 with a pendant, and for C_6. For C_6 the triple case gives exactly 36 = 2^5 − 1 + 5, matching the proof's count. The symmetric-difference shortcut agrees with generic compatibility at h = 6.
* **C_8 (optional, outside the parity receipt).** The h = 8 parity-class bound for C_8 has 28 coordinates and is too slow for three parallel runs. See §4 for its separate status. It does not affect the verdict, because the C_h case is a complete hand proof that I re-derived above.
* **Scope is honest.** The result is stated only at n = h (L66, L74, CLAIMS_SPEC L17). The report explicitly says these upper bounds do not extend by juntas. The control D = C_4 plus a pendant (an even unicyclic graph, outside the claim) happens to satisfy 2^5 at h = 5 as well. That is consistent with the claim, which only asserts sufficiency.

### Claim E (part 1): junta theorem for r-regular H, r ≥ 2, on at most k+4 coordinates. **Verified.**

I checked every reduction step.
* **Projection (L80).** Each fibre has size at most 2^{|S|−|S′|}, so density does not decrease, and every common copy survives. Each surviving non-isolated vertex lies in a copy, so its degree is at least r. Correct.
* **Identity (1) (L87–91).** deg_M(i) = deg_G(i) − deg_Q(i) = b_i + r·1_U(i), and Σ b_i = 2d − rp uses 2k = rh. Correct. It follows that b_i ≤ d and p ≤ d (since rp ≤ 2d), and d ≥ r when p > 0. Cases d ≤ 1 are trivial. For r ≥ 3 and p ≥ 2 the cost is at least 2r − 1 ≥ 5, so they are excluded. The remaining parameter set is exactly (r,p) ∈ {(·,0), (2,1..d), (3,1) for d ≥ 3, (4,1) for d = 4}. The case p = 0 is independent of r, which covers every r ≥ 5.
* **Low-vertex reduction (L95–102).**
  * p = 0 or 1: immediate.
  * p = 4: everything is low, and U is a C_4 component.
  * p = 3: cost analysis gives Σ deg = 6 with a connected G[U], or 7 with a triangle.
  * p = 2 with more than two exposed lows: no member touches two exposed lows, and every exposed low is a singleton component, hence pairwise non-adjacent. Then d = 4 and b = 1_{N(x)} + 1_{N(y)}. All neighbourhoods are equal, so there are exactly two high vertices, each of degree 4. A completion that leaves an exposed low and a high vertex unused costs at least 5, which rules out high–high omissions. The direct bound is at most 13 < 16 members.

  Each step is valid. The step "comparison of pairs" (L102) uses the fact that any two exposed lows are touched by *distinct* members. That follows from "no member can touch two" but is not stated (nit N4).
* **Slot relabelling (L104).** This is correct. An exposed low whose slot is borrowed is used and low in that completion, so deg_M = 0 there and A ∪ B has no edge at it. The map is injective on every vertex that carries an edge of M. Members touch only high vertices and exposed lows, so their labels are fixed.
* **Finite step (L106–125).** P6a independently enumerates all partitions and p-subsets. It recomputes the mask-count table, which matches report L108–123 and `witnesses.json` `degree_cases` exactly. It counts **41** nonempty cases and decides all 41 negative with its own colour-bounded clique solver.
* **Direct cross-check that bypasses the reduction (P6b).** For C_3, C_4, C_5, C_6, 2C_3, C_7, K_4, K_{3,3}, the triangular prism, Q_3, K_5 and the octahedron, P6b checked every host of the form H + p new vertices + d ≤ 4 extra edges. That is 136,108 hosts across all p allowed by the parameter analysis; for C_7 it covers p ≤ 3, and p = 4 is a lone C_4 component, settled by hand. Each host gets an exact clique decision, and there are **0 counterexamples**.
* **Edge cases.** For r = 2, cycles and 2C_3 are covered both by the proof and directly. For disconnected H, the proof never uses connectivity, and 2C_3 was checked directly. For small h, C_3 was checked directly for p = 0–4.

### Claim E (part 2): spectral (Fourier) obstruction. **Verified.**

* **Eigenvalue g(S).** It follows from substituting T = E∖(A△B) (L161). P8 checks the identity exactly on a 64×64 integer instance. The normalised quadratic form yields μ ≤ 2^{−k}. Correct.
* **Identity (2) (L167–171).** Σ_{X⊆L} χ_{T^c}(X) vanishes unless L ⊆ T, and there f̂(T) = 0. This was checked exactly for a two-edge-path target on K_4.
* **Saturation propagation (L173).** This uses edge-transitivity: every proper subset of a copy Q of J lies in some Q − a ≅ H. Correct.
* **Four-copy toggle (L175).** The symmetric difference of the four copies is the 4-cycle u_i v_j. P8 checks this for J = K_4, K_5, K_{3,3}, Q_3 and Petersen, and checks edge-transitivity by mutual embedding. The Petersen graph minus an edge contains no C_4, which confirms that the C_4 hypothesis is genuinely needed. The resulting contradiction is valid for n ≥ |V(J)| + 2. The claim is correctly limited to the method (L177, CLAIMS_SPEC L20).
* **Coverage note.** I did not re-check the specific numbers of the `diamond_test` vector (L177). The general identities that the argument rests on were checked independently.

### Census figures (113 types / 47,132 decisions), recomputed because the brief cites them under E

* Pólya counting (by cycle index over partitions) confirms that the 1,500-host catalogue matches the unlabelled count in every (order, edges) cell. It is duplicate-free (invariant buckets plus isomorphism tests). There are **113 = 99 + 14** isolate-free target types with at most 6 edges.
* The census was **independently recomputed in full**: 47,132 decisions and 639 strict. The per-order rows (1/0, 21/0, 207/4, 2105/39, 11698/125, 33100/471) equal report L187–193. There are 31 hit types, broken down by edge count as 0, 2, 3, 7, 9, 10. All 99 per-target host counts equal `survey.json`.
* All 3,542 witness pairs were re-validated by subgraph search: the 31 hits, the 17/64 seven-vertex example and the 14 long targets. The connected vertex-transitive types with at most 6 edges are exactly K_2, K_3, C_4, C_5, C_6 and K_4, as stated at L209.

### Claim F: prior art and scope. **Verified, with minor fixes.**

* I fetched the primary sources and confirmed the bibliographic facts.
  * arXiv:2611.27793v1 is Fang–Huang, *Extremal K_t-intersecting graph families for large t*, submitted 20 Nov 2026.
  * Public issue 3644 was opened 27 Dec 2026. Its body contains the prism answer, as discussed under Claim A.
  * Titles and authors also match for Ellis–Filmus–Friedgut (1010.4909), Berger–Zhao (2103.12671) and Keller–Lifshitz (1609.01884, *A Note on Large H-Intersecting Families*). The latter's abstract contains the p > 1/2 construction as attributed at PRIOR_ART L27.
  * Titles and authors also match for Balogh–Linz (2104.00778), Hamrick–Hu (2510.18064), Gillott (2606.30351) and Han–Wang (2609.13145).
* **No conflicting priority found in the cited literature.** The Balogh–Linz and Hamrick–Hu multipartite improvements (PRIOR_ART L31–32) need a part of size t > 2^{2s} − 2s − 1, or t ≥ 2^s. A vertex-transitive complete multipartite graph has all parts of equal size t, which forces s ≥ t, so neither condition can hold. Neither paper therefore yields a vertex-transitive counterexample. The submission is right to treat them as background.
* **No overclaiming.**
  * N0 is stated for the negative answer, including the whole prism family.
  * Everything else is N1_provisional, with an explicit disclaimer that this is not an exhaustive novelty claim (PRIOR_ART L36).
  * Minimality is scoped to the matching construction.
  * The spanning bounds are scoped to n = h, the junta theorem to k+4 coordinates, the Fourier result to a method obstruction, and the census to its box ("negative rows do not establish global optimality", L207).
  * Open problems are stated plainly: C_4, the converse, and the exact optimum of the prism example (L12, L243).

---

## 3. Confirmed issues

### Blocking

None.

### Minor (required for `PASS_WITH_FIXES`)

| ID | Location | Issue | Concrete fix |
|---|---|---|---|
| M1 | `CLAIMS_SPEC.md` L5, L15, L43. `PRIOR_ART_FH3644.md` L5–L32 (all `prior_art_sources/…` links). `FANG_HUANG_3644_REPORT.md` L239 (`R4_logs/`). | The submitted package references artifacts it does not contain. `prior_art_sources/` (local PDFs, `issue.json`, `issue.txt`, `issue-comments.txt`) and `R4_logs/` are absent from the blinded snapshot. The reproduction block runs `sha256sum -c SHA256SUMS`, but the package ships `SHA256SUMS_BLINDED`. As shipped, a reader following CLAIMS_SPEC L43 gets a missing-file error. | Either ship `prior_art_sources/` and `R4_logs/` and list them in the manifest, or mark them as "withheld from the blinded package; public URLs given". Change L43 to the manifest filename that is actually shipped. |
| M2 | `PRIOR_ART_FH3644.md` L5 | The source record copies an unexplained internal claimant label from the issue body ("credits a … claim"). It also includes an opaque sentence about a "planned research directory … at the default-branch path". Neither helps a reader judge priority, and the label is internal jargon. | Replace with "the issue body credits an unnamed claimant in that repository and describes its proof as awaiting independent review". Delete or explain the research-directory sentence. |
| M3 | `FANG_HUANG_3644_REPORT.md` L10 | The paragraph calls the §3D result "the four-extra-edge **obstruction**". It is an upper-bound theorem. The word "obstruction" belongs to the §4F Fourier result, so the sentence conflates the two N1_provisional items. | Write "the four-extra-coordinate upper bound for regular targets and the spectral obstruction". |

### Nits (optional)

| ID | Location | Remark |
|---|---|---|
| N1 | Report L45 | The complement of C_s^2 is connected for every s ≥ 9, by the same degree argument. "For s ≥ 32" is true but undersells the lemma. |
| N2 | Report L52 | The prime-order remark (no nontrivial block systems) is not used by any claim. Either say why primitivity matters, for example that it rules out lexicographic constructions like §2B, or drop it. |
| N3 | Report L56 | a ≥ 4 is conservative. a = 3, whose base is the triangle, also gives a connected 38-regular vertex-transitive target with ratio (149405/131072)^3, as verified in P4. |
| N4 | Report L102 | Add one sentence: exposed lows are singleton low components, hence pairwise non-adjacent. Every two of them are touched by distinct members, since no member touches two. This makes "comparison of pairs" fully explicit. |
| N5 | Report L104 | The slot-borrowing step would read more easily if it said explicitly that a borrowed slot's original vertex has deg_M = 0 in that completion. The current sentence, "only unused lows have positive degree", implies this. |

---

## 4. Residual limitations of this audit

* **C_8 parity-class bound: not completed.** This optional h = 8 computation is only an extra numeric check of the hand-proved C_h case. It ran standalone for more than 23 minutes with flat memory use, which indicates an exponential clique search inside the triple case. I terminated it. It produced no result, either for or against. The receipt was therefore produced with `--no-c8`. The C_h case rests on the re-derived hand proof, the exact h = 4, 5 maxima and the h = 6 bound, which reproduces the proof's count of 36. A faster version would enumerate only the matchings case of the proof. That was not needed for the verdict.
* **Not re-checked.** I did not authenticate the locally cited PDFs, which were not shipped. I did not re-check the Simonovits–Sós 1980 survey, the 1978 proceedings or the Alon–Spencer page reference, which the source record itself flags as indirect. I did not re-check the specific `diamond_test` or `panels` vectors in `witnesses.json`. The mathematics those vectors illustrate was checked independently, as described above.
* **What the census does not establish.** The census verification covers only the stated box: isolate-free targets, at most 8 host vertices, d ≤ 4. As the report itself says, negative rows establish no global optimum.
