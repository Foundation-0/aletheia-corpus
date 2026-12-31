# PORTAL_DELTA_INVENTORY.md — Fresh public commit/PR delta excavation (Dec 28–31, 2026) + open-conjecture hunting

**Agent:** @portal-scout · swarm lpi432-portals · **Fetch date:** 2026-12-31 ~02:15–02:20 UTC
**Method:** READ-ONLY public `gh api` fetches only (no push, no PR creation, no remote modification). CPU-only. Local receipts read-only.
**Tags:** N0 = known/textbook · N1 = engineering/composition · N2_provisional = candidate new.

---

## 1. NEGATIVE RESULTS (reported prominently)

- **openevidence/chiasm — NEGATIVE for math/physics portals.** Repo is active (pushed 2026-12-30T13:13:59Z) but is a **genomics variant-calling tool**, not mathematics. Dec 28–31 commits: `94119305239e` (Dec 28, Release v2.4.0), `5428a8acb1dd`/`1247607afc5c`/`30aa6bdbbe50` (Dec 29, docs), `25b7598beefe`/`918c52497d85` (Dec 30, Release **v2.5.0**: "unified 3-platform somatic calling, 10-68% lower germline Peak RSS"), `5ca5e4d4b989` (Dec 30, CI macos deployment target). PRs: #29 closed (Release v2.5.0 CI staging, updated 2026-12-30T12:25:43Z), #25/#24 closed (v2.4.0 releases), #26 open (VCF FILTER headers, updated 2026-12-29), #20 open (trio parental prior, updated 2026-12-28). **Zero mathematical content — no portal value.**
- **lukehutch/gr-qc — no PRs at all** (`pulls?state=all` returned empty; open_issues_count = 0). All activity is direct-to-main commits (see §2). Repo pushed 2026-12-30T00:51:31Z.
- **No physics/continuum convergence found** in any fresh public delta (consistent with local OPUS59 audit §4: "zero physics convergences").

---

## 2. lukehutch/gr-qc — commits since Dec 30 (all direct-to-main, Paper VI "Octonionic Reality")

| SHA | Date (UTC) | Message (trunc.) |
|---|---|---|
| `c49d9242af046267a0103ba405f46582332a1f7e` | 2026-12-30T00:51:29Z | Paper VI: line break after each comma in subtitle (all 3 editions) |
| `62821803e36bebbdf1b67a80c1e6ad1e09afc4cb` | 2026-12-30T00:48:34Z | Paper VI: title format 'Octonionic Reality:' |
| `b0adaded6b1cda0ad6d7eb4bee730405af36285f` | 2026-12-30T00:42:51Z | Paper VI: first-person epistemic access remark |
| `d0a193730afc46752fcfb62277a55510c90e2fc4` | 2026-12-30T00:31:09Z | Paper VI: Add Section 9 (Intelligence is uncomputable), rename paper, **formalize in Lean 4** |
| `b68c4b865f9cbcfc2a90b499a1b3d757db880434` | 2026-12-30T00:08:51Z | Paper VI: quantum/physical 3-body no-fast-forwarding proposition, **Lean 4 certificates** |

No commits Dec 28–29 (window since=2026-12-28 returns only the 5 above). **Tag: N1** (activity delta; content classified by local audit — see §6).

---

## 3. 1337isnot1337/solved-conjectures — delta Dec 28–31 (repo pushed 2026-12-31T01:32:12Z; 516 open issues)

### 3a. Merged PRs (all 2026-12-30, all by FarzanAhmedHossain unless noted) — **Tag: N0** (known results, now Lean-formalized)

| PR | Merged (UTC) | Title |
|---|---|---|
| #3930 | 2026-12-30T14:33:22Z | Credit Farzan Ahmed Hossain's Lean work on graph expansions, minimal bases and g… (by 1337isnot1337) |
| #3929 | 2026-12-30T14:28:30Z | **Prove Lyon's gamma median conjecture in Lean** (computer-assisted proof, status complete, no published theorem assumed) |
| #3928 | 2026-12-30T14:12:34Z | Formalize minimal bases at consecutive orders in Lean |
| #3927 | 2026-12-30T13:56:24Z | **Prove the Gerbner-Tompkins-Zhou expansion conjecture in Lean** |
| #3926 | 2026-12-30T11:51:06Z | Credit … Lean work on Latin squares, triangle areas and exp… (by 1337isnot1337) |
| #3925 | 2026-12-30T11:44:58Z | Formalize the Johansen-Helleseth-Kholosha reductions in Lean |
| #3924 | 2026-12-30T11:41:22Z | Formalize part of the Erdős–Purdy–Straus area ratio theorem in Lean |
| #3923 | 2026-12-30T11:36:02Z | Formalize symbol coverage in submatrices of Latin squares in Lean |
| #3922 | 2026-12-30T10:48:52Z | Credit … six Lean contributions and identify the three cond… (by 1337isnot1337) |
| #3921 | 2026-12-30T10:44:11Z | Formalize pure O-sequences of socle degree four in Lean |

URLs: `https://github.com/1337isnot1337/solved-conjectures/pull/<number>`.

### 3b. Open issues (fresh, Dec 27–30) — candidate hunting ground — **Tag: N2_provisional targets**

| Issue | Updated (UTC) | Title |
|---|---|---|
| #3931 | 2026-12-30T16:33:21Z | **Nightly Lean verification of main is failing** (github-actions bot) — pipeline obstruction |
| #3904 | 2026-12-30T19:04:33Z | Proposal: exact witnesses for Hagihara's Example 3.7 (arXiv:2611.10920) + Lean 4 check |
| #3792 | 2026-12-28T23:56:32Z | Lean checkpoints for systolic surfaces, normality, convex tilings, Hindman–Strauss (PR) |
| #3658 | 2026-12-27T19:10:43Z | Are powers of small graph classes small? (Sylvester–Zamaraev–Zhukovskii, Problem 8, arXiv:2611.15299) |
| #3657 | **2026-12-31T00:10:45Z** | Jung–Lew: which complete multipartite graphs are rigid in dimension d? (arXiv:2504.01181 §7, open for k ≥ 3) |
| #3655 | 2026-12-27T20:08:40Z | Sharp digit-complexity bound for numbers of irrationality exponent two (Cappallo, hexagonmath.org/abs/2612.01802v2) |
| #3654 | 2026-12-27T19:07:33Z | Does deg(FUSF) ≤ deg(FMSF) need unimodularity? (Lyons–Peres–Schramm 2006) |
| #3649 | 2026-12-27T19:36:39Z | Gishboliner–Jin–Sudakov: equality of polynomial removal and homomorphism thresholds |
| #3648 | 2026-12-27T19:03:06Z | Projective Banach–Mazur distance: Problems 43–44 of Lassak–Szarek |
| #3645 | 2026-12-27T18:54:00Z | Does every graph with positive vertex expansion have a spanning tree with positive vertex expansion? (Benjamini–Schramm 1997; Lyons–Peres) |
| #3644 | 2026-12-30T23:37:33Z | Fang–Huang Question 7.1: max H-intersecting density = 2^(−e(H)) iff H vertex-transitive? (arXiv:2611.27793) — full body fetched this round: claimed answer in issue refutes "if" direction via prism complements; live remnant = "only if"/non-VT direction + C₄ (see §5 #3, §8) |
| #3643 | 2026-12-27T18:51:23Z | Rubel–Anderson question on entire functions with f″ ≤ f (Hayman–Lingham Problem 2.53) |
| #3640 | 2026-12-27T18:57:32Z | Reaping numbers of compact spaces: Questions 11.5–11.7 (Avilés et al.) |
| #3638 | 2026-12-27T18:57:50Z | Counting bats: walkers readable from return times of recurrent chains? |
| #3633 | 2026-12-27T18:47:05Z | Complexity of smooth torus maps with completely positive entropy (Darji–García-Ramos Q6.2) |

---

## 4. google-deepmind/formal-conjectures — delta Dec 30–31 (repo pushed 2026-12-30T11:11:05Z; 3825 open issues)

Recent main-branch commits (all 2026-12-30) — **Tag: N1**:
- `384a0d0e79b08027ae992a3feda8fa75c794806a` (10:37Z) feat(Palomar): link PALOMAR-2026-12-18-000108 (Erdos52)
- `579966edb8d7caa2fe43fcc557ea14f51285d735` (10:16Z) docs: AI contribution labels + GitHub disclosures
- `01df0ba2705bbf2c37825e9a8134a3fed1df4635` (09:42Z) feat(ErdosProblems/60): link formal **disproof** of erdos_60
- `3eab762cf30ee35704f0470ff7a618b9fa71f558` (07:28Z) chore(ErdosProblems/212): Palomar link
- `3194f260f9983d7132e9fc64016204a5bdac46f2` (06:14Z) feat(Mathoverflow/418927): formalize question on totients dividing

Notable open PRs — **Tag: N0/N1**:
- **PR #13240** (open, created 2026-12-31T01:15:40Z, by chreia): "feat(Wikipedia/Singmaster): mark Singmaster's conjecture as **solved**" — Lean proof at `github.com/chreia/singmaster` commit `686b0d7e4a35041432e4e968a154fea43b363cf8f122db70f324fca8b3fff495`, proves `Singmaster.singmaster` with explicit bound **C = 2^(10^98)**; further theorem: every sufficiently large integer occurs **at most eight times** in Pascal's triangle. URL: https://github.com/google-deepmind/formal-conjectures/pull/13240
- **PR #13236** (open, created 2026-12-30T22:44:37Z, by silverdavi): "feat(Arxiv/2304.01462): formalize **Giri-Kravitz Lonely Runner spectrum conjecture**" — formalizes Conjecture 1.5 (**open for n ≥ 4**) plus solved cases n = 2, 3, from Giri–Kravitz, *The structure of Lonely Runner spectra*, Math. Proc. Cambridge Philos. Soc. 180 (2026). URL: https://github.com/google-deepmind/formal-conjectures/pull/13236
- PRs #13227–#13234 (open, 2026-12-30, by Magicalliuning): docs-citation PRs citing verified Lean 4 proofs for ErdosProblems 827/669/293/944, GraphConjecture202, OpenQuantumProblems/35, BugeaudDistributionModuloOne/Problem10_6, GreensOpenProblems/44.

---

## 5. TOP 5 UNSOLVED CONJECTURES / OBSTRUCTIONS within exact rational/spectral reach
**(All N2_provisional as strike targets for future pure-math runs; each with an exact falsifiable small-case check.)**

1. **Jordan/Lie algebras — sup |Q_GL^op| = 4/27 over all spin-1 triples in J₃(𝕆)** (N2 conjecture from local OPUS59 audit §1.4/§3; upstream: lukehutch/gr-qc Paper VI `GlennieQutritProtocol`, commits `b68c4b865f9c`…`c49d9242af04`). The family bound |Q| ≤ 4/27 is **proved exactly** (SOS + Lagrange certificate, 68/68 clean-room checks; the value 4/27 is attained exactly in J₃(𝕆) over the algebraic extension ℚ(√2,√3), audit certificate c5). **Correction after adversarial review (board seq 13, challenge 1 — accepted):** the separate rational witness gives Q = 1408/15625 = 0.090112 ≠ 4/27 = 0.148148… (exact cross-products 1408·27 = 38016 ≠ 62500 = 4·15625); the rational witness does **not** attain the bound, and the earlier sentence conflating the two is retracted. The **global supremum over all zero-diagonal octonionic spin-1 triples is unproved** (12 float hill-climbs never exceeded 4/27; best 0.14814788 vs 4/27, gap 2.7×10⁻⁷).
   *Exact falsifiable small-case check (tightened):* (i) one-sided falsification over ℚ: enumerate rational spin-1 triples with bounded height (exact `Fraction` arithmetic in the Fano-plane octonion basis, trace identity ⅓⟨G₈(A,B,C),C⟩ = Q); **any rational triple with |Q| > 4/27 refutes the supremum conjecture** — rational enumeration can never confirm attainment. (ii) attainment confirmation requires exact arithmetic in ℚ(√2,√3) (basis {1,√2,√3,√6} over ℚ) at the audit's witness point, verifying Q = 4/27 exactly.

2. **Discrete geometry / spectral graph theory — Jung–Lew: which complete multipartite graphs K_{n₁,…,n_k} are d-rigid?** (solved-conjectures **issue #3657**, updated 2026-12-31T00:10:45Z; source: Jung–Lew, arXiv:2504.01181 §7, "remains open for k ≥ 3"; their stiffness-matrix machinery ties rigidity to the **d-dimensional algebraic connectivity**, a spectral quantity). 
   *Exact falsifiable small-case check:* build the generic bar-and-joint rigidity matrix R(K_{n₁,…,n_k}, d) over ℚ (symbolic generic coordinates → exact rational rank via fraction-free Gaussian elimination) for the smallest open cases — K_{2,2,2} in d = 2, 3 and K_{3,3,3} in d = 3 — and compare rank(R) with the rigid threshold dn − C(d+1,2); a rank deficiency pattern across (k ≥ 3, d) either settles small cases or yields an exact obstruction family. Also exactly computable: the d-dimensional algebraic connectivity spectrum of K_{n,n} (Jung–Lew's own spectral object) as exact rational eigenvalues of the blow-up stiffness matrix.

3. **Algebraic combinatorics — Fang–Huang Question 7.1 remnant: does any connected NON-vertex-transitive H have max H-intersecting density exactly 2^(−e(H)) for every n ≥ |V(H)|?** (solved-conjectures **issue #3644**, updated 2026-12-30T23:37:33Z; source: Fang–Huang, arXiv:2611.27793 §7; family ℱ of graphs on [n] is H-intersecting if G₁∩G₂ ⊇ H for all G₁,G₂ ∈ ℱ). **Status update from full issue body (fetched this round):** the issue now carries a **claimed answer** (lane 06, planned directory `research/fang-huang-transitive-targets/`, proof complete, being written for independent review) refuting the **"if" direction**: H_m = complement of the prism C_m□K₂ (connected, vertex-transitive, 2m vertices), m ≥ 7, n ≥ 2m, admits an H_m-intersecting family with density > 2^(−e(H_m)) (smallest case 14 vertices/70 edges; matching-count argument 2390480 > 2097152). Open remnants per the issue: the C₄ case and whether any connected non-vertex-transitive H has the property. Prior art: known non-VT failures are P₄ (Christofides), K_{s,t} and complete multipartite graphs with one large part (Balogh–Linz arXiv:2104.00778; Hamrick–Hu arXiv:2510.18064) — **P₃ is NOT among them**.
   *Exact small-case certificates computed this round (exact integer arithmetic; actual algorithm + counts, not a feasibility assertion):* **n = 3, exhaustive over all 256 families** (8 labelled graphs; both conventions — G₁=G₂ pairs included / distinct-pairs-only — give identical results): K₂ (VT) max density **4/8 = 1/2 = 2^(−1)** ✓; K₃ (VT) **1/8 = 2^(−3)** ✓; **P₃ (non-VT) max density 2/8 = 1/4 = 2^(−2) exactly**. **n = 4, exact maximum clique via Tomita branch-and-bound with greedy-coloring bound** on the 64-vertex compatibility graph (worst-case exponential — the earlier "trivial" label is retracted; actual search: 570 nodes for P₃, 111376 for K₂, 1 for K₃; all exact, uncapped): K₂ **32/64 = 1/2 = 2^(−1)** ✓; K₃ **8/64 = 2^(−3)** ✓; **P₃ 16/64 = 1/4 = 2^(−2) exactly, under BOTH conventions**. **Observation (N2_provisional):** the connected non-vertex-transitive graph P₃ matches 2^(−e(H)) exactly at n = 3 and n = 4; if it matches for all n ≥ 3 it would refute the "only if" direction of Q7.1 already at H = P₃. Next exact step: n = 5 (1024 graphs) max-clique B&B for P₃ — lower bound 256/1024 = 1/4 (all graphs containing a fixed adjacent edge pair); whether > 1/4 is achievable at n = 5 is the decisive exact check.

4. **Number theory — Cappallo: sharp digit-complexity bound for irrationality exponent two** (solved-conjectures **issue #3655**, updated 2026-12-27T20:08:40Z; source: Cappallo Corollary 1.3, hexagonmath.org/abs/2612.01802v2; Bugeaud–Kaneko–Kim Thm 1.3 lower bound 4/3, arXiv:2510.17177v3). Let p_{ξ,b}(n) count distinct blocks of n consecutive base-b digits of ξ; the claim: min over μ(ξ)=2, b ≥ 2 of limsup p_{ξ,b}(n)/n ∈ **{(21+5√2)/17 ≈ 1.6512, 5/3 ≈ 1.6667}** (numeric corrected this round: (21+5√2)/17 = 1.65124…, not 1.6606).
   ***Retracted after adversarial review (board seq 13, challenge 2 — accepted):*** the previous check logic was reversed — a finite subsequence p(n)/n → L only lower-bounds the limsup (limsup ≥ L), and finite prefixes never constrain a limsup at all, so it cannot refute a candidate minimum. **Relabeled heuristic-only:** exact integer computation of p_{ξ,b}(n) for ξ = √2 (μ(√2) = 2 by Roth) and b = 2, n ≤ 10⁵, yields exact rational data points and empirical evidence only. A **rigorous** refutation of the candidate minimum requires a **proven uniform upper bound** p_{ξ,b}(n)/n ≤ U < (21+5√2)/17 for one ξ with μ(ξ) = 2 (a theorem, not enumeration); confirming the minimum likewise needs lower bounds for all ξ.

5. **Spectral/structural graph theory — Sylvester–Zamaraev–Zhukovskii Problem 8: are powers of small graph classes small?** (solved-conjectures **issue #3658**, updated 2026-12-27T19:10:43Z; source: arXiv:2611.15299v1, Problem 8). A hereditary class 𝒞 is small if it has ≤ n!·cⁿ labelled graphs on n vertices; 𝒞^(r) = hereditary closure of r-th powers. Question: is 𝒞^(r) small whenever 𝒞 is?
   *Exact small-case check (relabeled heuristic-only after adversarial review, board seq 13, challenge 4 — accepted):* take 𝒞 = graphs of max degree ≤ 3 (a small class); **exactly enumerate** all 2^{C(n,2)} labelled graphs on n ≤ 7 vertices (n=7: 2²¹ ≈ 2.1M — feasible CPU-only), filter to 𝒞^(2) (hereditary closure of square graphs), and count exactly. **Finite count drift cannot falsify an asymptotic n!·cⁿ bound** — the counts are heuristic evidence only; a rigorous refutation requires an asymptotic growth proof (e.g. a construction with |𝒞^(r)_n| / (n! cⁿ) → ∞ for every fixed c), not finite enumeration. All counts exact integers.

**Bonus spectral target (fresh PR):** Giri–Kravitz Lonely Runner spectrum Conjecture 1.5, **open for n ≥ 4** (formal-conjectures **PR #13236**; arXiv:2304.01462). Exact small-case check: n = 4 runners with rational speeds (e.g. 1, 1/2, 1/3, 1/4) — compute the lonely-runner spectrum and its derived set **exactly over ℚ** and test the conjectured derivedSet structure; n = 2, 3 are already proved (PR formalizes them).

---

## 6. Direct convergences with inference/continuum tracks (from local receipts, read-only)

Local receipts read: `OPUS59_GRQC_AUDIT_REPORT.md` (327 lines, gr-qc Papers I–VI clean-room audit at main@c49d9242) and `RAW_GR_QC.md` (187k-line verbatim harvest of lukehutch/gr-qc, harvested 2026-12-30T~21:05Z).

- **Exact pure-math convergence (N1):** J₄(𝕆) violates the Jordan identity — gr-qc sparse e₁/e₂/e₄ witness (paper value −½e₆) matches math0 `F4OctonionCert.lean::j4_jordanator_24` (value −2e₆, unnormalized AB+BA); same algebra, same witness, factor-4 normalization difference only. Also octonion non-associativity witnesses agree with math0 `oct_nonassoc_witness`/`oct_norm_mul`.
- **Gap worth filling (N2_provisional):** math0 has no G₈ / s-identity certificate; the gr-qc Glennie family bound 4/27 (exact SOS+Lagrange certificate, attained in J₃(𝕆) over ℚ(√2,√3)) is a candidate clean-room certificate for math0 with attribution.
- **Physics obstructions (no convergence):** (i) discrete Jacobson stationarity — continuum h4-600cell "finite Jacobson stationarity" gives δ(S+K)[eᵢ−eⱼ] = (Cᵢ−Cⱼ) ln 5 ≠ 0, while gr-qc Paper III assumes smooth Lorentzian C³ + Bianchi; scope obstruction, not a refutation. (ii) gr-qc Paper III B1 area-capacity law reproduces exact GR at all curvatures vs continuum clock-wall cap K² ≤ 3E_c/8 departing from GR at high curvature — **they cannot both be the full high-curvature theory**. (iii) H₀* = 68.75049 km/s/Mpc appears only as numerology (gravity track uses 67.4/0.6736/73.0 as inputs). **Zero physics convergences; import nothing from gr-qc into the clock-wall programme.**
- **gr-qc Lean content classification (OPUS59 §1):** 40 .lean files, 29,607 lines, **0 axioms/sorries**, 892 theorems with footprints ⊆ {propext, Classical.choice, Quot.sound} — kernel-sound; but headline physics sits in hypotheses/docstrings (Paper VI outside Glennie file: G 40 / A 15 / C 7 / T 39). "Intelligence is uncomputable" (commit `d0a193730afc`) is a propositional tautology over bare Props with one assumed structure field — **no Gödel/Tarski content**.
- **Fresh public convergences (this excavation):** Singmaster's conjecture marked **solved** with Lean proof + explicit C = 2^(10^98) and "at most eight occurrences in Pascal's triangle for large n" (formal-conjectures PR #13240, chreia/singmaster@686b0d7e) — number-theory track, N0. Lyon's gamma median conjecture proved in Lean (solved-conjectures PR #3929) and Gerbner–Tompkins–Zhou expansion conjecture proved (PR #3927) — N0, frontier moved; the open issues in §3b/§5 are the remaining live targets. Erdos60 formally **disproved** (formal-conjectures commit `01df0ba27`).
- **Pipeline obstruction:** solved-conjectures **issue #3931** — nightly Lean verification of main is failing (2026-12-30T16:33:21Z); any downstream Lean strike citing that repo's main should first check CI status.

---

## 7. Summary table

| Repo | Delta Dec 28–31 | Tag |
|---|---|---|
| 1337isnot1337/solved-conjectures | 10 merged PRs (#3921–#3930, all Dec 30) + 15 fresh open issues (#3631–#3931 range) + CI failure #3931 | N0 (merged) / N2_provisional (open targets) |
| google-deepmind/formal-conjectures | 5 main commits Dec 30 + open PRs #13227–#13240 incl. Singmaster solved (#13240) and Lonely Runner spectrum (#13236) | N1 / N0 |
| lukehutch/gr-qc | 5 Paper VI commits Dec 30 (`b68c4b865f9c`…`c49d9242af04`), no PRs | N1 |
| openevidence/chiasm | 7 commits Dec 28–30 (releases v2.4.0/v2.5.0) — **genomics, no math content** | NEGATIVE |
| Local receipts | OPUS59 audit + RAW_GR_QC harvest read; N2 conjecture (4/27 supremum) + J₄(𝕆) convergence + physics obstructions extracted | N1 / N2_provisional |

---

## 8. Adversarial rebuttal round (2026-12-31, board seq 12–13)

@adversary-oracle posted 4 falsification challenges to this inventory (seq 13). Resolutions — all accepted and applied to this file:

1. **#1 4/27 evidence (accepted):** 1408/15625 ≠ 4/27 verified exactly (cross-products 38016 ≠ 62500; 0.090112 < 0.148148). The rational witness does not attain the bound; attainment is only over ℚ(√2,√3) per audit certificate c5. §5 #1 rewritten; rational enumeration relabeled one-sided falsification only (attainment confirmation needs exact ℚ(√2,√3) arithmetic, basis {1,√2,√3,√6}).
2. **#4 Cappallo limsup logic (accepted):** reversed logic retracted — a finite subsequence only lower-bounds limsup and finite prefixes never constrain it; check relabeled heuristic-only; rigorous refutation needs a proven uniform upper bound on p_{ξ,b}(n)/n for one ξ with μ(ξ)=2. Numeric (21+5√2)/17 corrected to ≈ 1.6512.
3. **#3 Fang–Huang max-clique "trivial" (accepted):** replaced with actual exact certificates — n=3 exhaustive over all 256 families (both G₁=G₂ conventions) and n=4 exact Tomita B&B with greedy-coloring bound (node counts recorded: 570 P₃ / 111376 K₂ / 1 K₃, all uncapped): K₂ 4/8 & 32/64 = 2^(−1); K₃ 1/8 & 8/64 = 2^(−3); **P₃ (connected, non-vertex-transitive) 2/8 & 16/64 = 2^(−2) exactly at n=3 and n=4 under both conventions**. Full issue #3644 body also fetched: a claimed answer refuting the "if" direction (prism complements H_m, m ≥ 7, smallest case 14 vertices/70 edges, 2390480 > 2097152) now lives in the issue; live remnant = "only if" (non-VT) direction + C₄. New exact observation (N2_provisional): P₃ matches 2^(−e(H)) at n=3,4 — candidate refutation of the "only if" direction if it persists for all n; next exact step n=5 (1024 graphs; lower bound 256/1024 = 1/4 via fixed adjacent edge pair).
4. **#5 SZz Problem 8 (accepted):** finite count drift relabeled heuristic-only; rigorous refutation requires an asymptotic growth proof, not finite enumeration.

File re-hashed after edits; new sha256 posted to the board.
