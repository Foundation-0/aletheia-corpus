# Cogentic Deep Dive — Wave 2, LPI-145

**Source:** Google Research blog "Mathematical proof discovery with Gemini" (Dec 18, 2026)
**System paper:** arXiv:2609.40324 — "Cogentic: Multi-Agent Orchestration for Automated Proof Discovery"
**Team:** Yang Cai, Vineet Gupta, Yanchen Jiang, Christopher Liaw, Aranyak Mehta, Grigoris Velegkas, Di Wang
**Base models:** Gemini 3.1 Pro, Gemini 4 Argon (early), Gemini 4 Carbon, Gemini 4 Neon
**Budget:** O(100) model calls/problem typical; O(1000) hardest

---

## 1. Cogentic System Architecture (arXiv:2609.40324)

### 1.1 Core Design Philosophy

Cogentic operates in **natural language** — not inside a proof assistant. It produces mathematical prose that domain experts verify. Lean 4 formalization is a *downstream, separate* step (done by Cogentic itself in later work, e.g., Cohen–Lenstra and Erdős–Hajnal). The system needs only a problem statement — zero expert hints — and runs autonomously until it produces a paper.

### 1.2 Components (9 specialized agent roles)

| Component | Function | Key constraint |
|---|---|---|
| **Orchestrator** | Central controller; tracks global state; partitions prover slots across research directions; spawns summarizers; evaluates verifier consensus; manages record + ledger | Does NOT perform mathematical derivations; no mathematical opinion permitted |
| **Literature reviewers** | Search related work; retrieve definitions/theorems provers need; re-dispatchable mid-run when attempts stall | — |
| **Provers** | Generate candidate proofs independently in parallel from assigned briefings | Assigned a *direction*, not a *method*; chooses own next step |
| **Verifiers** (2 types) | (a) Individual draft verifier; (b) Cross-draft verifier reading all round's drafts side-by-side | **Adversarial**: assume every step wrong until justified; every citation incorrect until checked. Draft accepted only if it passes BOTH |
| **Record** | Pools attempts by direction; stores method used + objection failed on | — |
| **Ledger** | Accumulates verified intermediate lemmas across rounds; records dead ends (excluded bounds) | Auditor extracts confirmed fragments from *rejected* proofs, rewrites as self-contained lemmas, re-verifies in isolation |
| **Advisor** (process advisor) | Reviews verification logs across ALL rounds; surfaces patterns (repeated mistakes, common gaps, verification blind spots); recommends instruction adjustments | Separate from orchestrator (context window limits); no mathematical opinion permitted |
| **Summarizers** | Spawned per-prover by orchestrator; each writes individual briefing; different readings of same history | Longer docs given as paths, not quoted in full |
| **Consolidation** | Comparator selects strongest verified proof; formal writer expands to manuscript; final audit checks compiled doc against accepted proof | — |

### 1.3 Workflow (Rounds)

```
Round N:
  1. Orchestrator plans: how many provers, which direction each attends to
  2. Summarizers write individual briefings for each prover
  3. Provers draft candidate proofs in parallel
  4. Individual verifier + cross-draft verifier both read each draft
  5. Auditor extracts verified fragments from rejected proofs → re-verifies → ledger
  6. Process advisor reviews all logs → adjusts instructions for Round N+1
  7. Record (attempts + why failed) + Ledger (verified lemmas + dead ends) persist

Termination:
  - Draft clears both verifiers → orchestrator may continue exploring remaining avenues
  - Budget exhausted OR avenues exhausted → comparator → formal writer → final audit
```

### 1.4 Key Architectural Invariants

- **Direction ≠ Method**: Provers are told *what* to prove (a bound, a constant, a construction, a counterexample search, a repair), never *how*.
- **Adversarial verification**: Verifiers start from "every step is wrong until justified."
- **No mathematical opinion from orchestrator/advisor**: They cannot speculate on answers, recommend techniques, or declare directions promising/dead. This prevents top-down bias.
- **Ledger of dead ends**: Verified counterexamples are recorded as "excluded" so later rounds don't revisit them.
- **Cross-draft verification**: A second verifier reads all drafts side-by-side to spot *shared* blind spots.
- **Process-level adaptation**: The advisor identifies systemic patterns across rounds (e.g., "provers keep making mistake X") and adjusts instructions globally.

---

## 2. Bare Mathematical Operators (Law 5 Stage A → B)

### 2.1 Number Theory

#### Cohen–Lenstra 5-torsion: average = exactly 2
- **Prior state:** $O_\varepsilon(X^{1/4+\varepsilon})$ bound on average 5-torsion in class groups of imaginary quadratic fields
- **Cogentic result:** Average size of 5-torsion subgroup = **exactly 2**, as Cohen–Lenstra (1984) predicted
- **First new exact case since 1971**
- **Lean formalization:** `Cl5ExactAsymptotic.thm_main_asymptotic` — Lean v4.33.1, Mathlib `0df444a`, **4,534 .lean files, ~3.87M LoC**
- **Collaborator:** Carlo Pagano (Google DeepMind / Concordia University)
- **Guidance:** "Aletheia 2" (sequel to arXiv:2602.10177, Google DeepMind's Aletheia) used to steer Cogentic
- **Effort:** Part of "Discovery Strike" led by Thang Luong

#### Cohen–Lenstra 3-torsion: second moment bounded
- **Result:** Second moment of 3-torsion in class groups of quadratic fields is bounded
- **Consequence:** 3 divides class number of a positive proportion of both real and imaginary quadratic fields
- **Lean:** `Cl3SecondMoment.cl3_second_moment_upper` — Lean v4.33.0, **279 .lean files, ~151k LoC** (imaginary quadratic only)

#### Integer factoring: $L_N[1/3]$ proven
- **Notation:** $L_N[\alpha] = \exp\left((\log N)^\alpha (\log\log N)^{1-\alpha}\right)$
- **Prior proven best:** $L_N[1/2]$ (stuck since 1992)
- **Cogentic result:** First **proven** algorithm matching $L_N[1/3]$ — the heuristic exponent of the Number Field Sieve
- **Paper:** "Unconditional Integer Factorization in Time $L_N[1/3, O(1)]$" (Nov 25, 2026)
- **Caveat:** Much slower than existing methods in practice; theoretical proof-gap closure

#### Deterministic factoring: $L_N[3/4]$
- **Result:** First **subexponential deterministic** factoring algorithm at $L_N[3/4]$
- **Paper:** "Unconditional Deterministic Subexponential Integer Factoring and Quadratic Nonresidue Construction" (Nov 25, 2026)

#### Discrete logarithms (small characteristic)
- **Prior:** $n^{O(\log n)}$ (12-year barrier)
- **Cogentic:** $n^{o(\log n)}$ — sub-quasi-polynomial
- **Paper:** "Discrete Logarithms in Finite Fields of Fixed Characteristic in Sub-Quasi-Polynomial Time" (Nov 25, 2026)

### 2.2 Game Theory & Algorithmic Economics

#### 1/5-approximate Nash equilibrium
- **Prior:** $1/3$ (and very recently $\sim 0.31$ by Li & Li, arXiv:2610.05317)
- **Cogentic:** **$1/5$-approximation** in polynomial time for any two-player game
- **Largest improvement in ~20 years**
- **Paper:** "An Exact Polynomial-Time Algorithm for 1/5-Approximate Nash Equilibria in Bimatrix Games" (Nov 25, 2026)
- **Context:** PPAD-completeness of exact Nash

#### Fictitious play convergence: $T^{-1/3} \to T^{-\Theta(1/\sqrt{N})}$
- **Prior:** Karlin's 1959 conjecture $O(t^{-1/2})$; Wang (2025) $\Theta(t^{-1/3})$ construction
- **Cogentic:** Convergence degrades **exponentially** with game size $N$
- **Concurrent external work:** Abernethy–Lazarsfeld–Wibisono (arXiv:2610.08768) proved $\Theta(t^{-1/k})$ for **all** $k \ge 2$ with $(k+1)^2-5$ actions per player — counterexamples to Karlin for $k \ge 3$
- **Paper:** "Polynomial Dimension Dependence for Fictitious Play Convergence" (Nov 23, 2026)

#### Other game theory results (from system paper)
- **Two-sided Bulow–Klemperer:** Adding exactly **2 sellers** suffices (was 20,000+ per side). Tight: +1 does not suffice.
- **Anytime regret with n experts:** $(1+O(\sqrt{\ln\ln n/\ln n}))\sqrt{t\ln n/2}$ — matches fixed-time constant
- **Simple vs. optimal revenue:** $3.52 \cdot \max(\text{SRev}, \text{BRev}) \ge 	ext{OPT}$ (was 5.2)
- **Autobidding PoA:** Optimal 1.5 for 2 bidders; $2 - 1/(4n+1)$ for $n$ bidders
- **Subadditive prophet inequalities:** Nearly tight $O(\log\log\log m)$
- **CE in convex games:** Intractability of approximate correlated equilibria in 2-player convex games

### 2.3 Combinatorics & Complexity

#### Erdős–Hajnal for all paths $P_k$
- **Conjecture (1977):** Excluding any fixed induced subgraph $H$ → polynomial Ramsey bound
- **Prior:** Only $P_5$ solved (2023)
- **Cogentic path:** First proved $P_6$ (verified by Junehyuk Jung, Joonkyung Lee), then independently proved **all $P_k$** — plus spiders, birds, sawtooths, brooms, small trees
- **Concurrent external:** Tung H. Nguyen (arXiv:2610.24887) was **FIRST** to prove all $P_k$; technique: novel Gyárfás path argument with "bookkeeping blockades" and "splitting paths"
- **Lean formalization:** 24 .lean files in `google-deepmind/superhuman/FutureMath/Erdos-Hajnal/` — entirely Cogentic-generated (Gemini 4 Argon), zero human interaction beyond initial prompt
- **Key Lean files:** `UniversalTerminalPathAndAllPaths.lean`, `BirdBroomsForestsAndTowers.lean` (256KB), `GallaiAndCombDichotomy.lean` (139KB), `CombModules.lean` (117KB), `LayoutAndSparsification.lean` (107KB)

#### Edge reconstruction: $1000n$
- **Harary's conjecture (1964):** Every graph is uniquely reconstructible from its edge-deleted deck
- **Prior:** Müller (1977) $\Omega(n \log n)$ edges needed — 49-year density barrier
- **Cogentic:** Graphs with as few as **$1000n$ edges** (linear density) are reconstructible
- **Paper:** "Unconditional Edge Reconstruction of Simple Graphs of Linear Density" (Nov 25, 2026)

#### Log-rank conjecture: $r^{1/2-\varepsilon}$
- **Conjecture (Lovász–Saks, 1988):** Communication complexity determined by matrix rank $r$
- **Prior:** Lovett $O(\sqrt{r}\log r)$ (2014/2016); Sudakov–Tomon $O(\sqrt{r})$ (2023) — square-root barrier
- **Cogentic:** Broke $\sqrt{r}$ barrier → $r^{1/2-\varepsilon}$ for small $\varepsilon$
- **Paper:** "Breaking the Square-Root Barrier for the Log-Rank Conjecture" (Nov 25, 2026)

#### Sample compression: $O(d^2 \log^2 d)$
- **Floyd–Warmuth conjecture (1995):** Every VC class of dimension $d$ admits compression of size $O(d)$; weaker: polynomial in $d$
- **Prior:** Moran–Yehudayoff (2016) — first bound depending only on $d$, but **exponential** in $d$
- **Cogentic:** $O(d^2 \log^2 d)$ — settles the **polynomial** version
- **Paper:** "Near-Quadratic Sample Compression for All VC Classes" (arXiv:2611.25011, Nov 18, 2026)
- **Collaborators:** Shay Moran, Manfred K. Warmuth (original conjecture author)

#### Online inverse linear optimization: $O(d)$
- **Prior:** $O(d \ln T)$ efficient; $O(d)$ only by improper rule costing $T^{\Theta(d)}$/round
- **Cogentic:** First **efficient + proper** $O(d)$ bound, uniform in $T$, at $O(d^2)$/round
- **Technique:** Replaced $\log\det H_t$ potential with $\operatorname{tr}(H_t^{-1/2})$; self-normalized rank-one metric update

---

## 3. Repository Excavation

### 3.1 `google-deepmind/superhuman` (Lean, 855 stars, Apache-2.0)

Led by Thang Luong (Superhuman Reasoning team). Created 2025-10-29.

| Directory | Contents |
|---|---|
| `FutureMath/Erdos-Hajnal/` | 24 Lean files + PDF formalizing Erdős–Hajnal for all paths, spiders, birds, brooms, forests, towers. Entirely Cogentic-generated. |
| `cohen_lenstra/` | 5-torsion PDF (1.9MB) + 42MB Lean tarball (4,534 files, 3.87M LoC); 3-torsion PDF (974KB) + 1.5MB Lean tarball (279 files, 151k LoC) |
| `aletheia/` | **Google DeepMind's Aletheia** (arXiv:2602.10177) — different from Foundation-0/aletheia. Contains prompts/outputs on Erdős problems, FirstProof challenges, Hodge bundle, Kirby problem list. "Aletheia 2" guided Cogentic on Cohen–Lenstra. |
| `imobench/` | IMO-AnswerBench (400 problems), IMO-ProofBench (60), IMO-GradingBench (1000 gradings) |
| `leap/` | LEAP paper + Lean solutions (Putnam 2025, LEAN-IMO-Bench, Open Problems) |

### 3.2 `google-research/google-research/cogentic_research_papers/` (12 subdirs)

| # | Directory | Paper | Date |
|---|---|---|---|
| 1 | `cohen_lenstra/` | 5-torsion avg=2; 3-torsion 2nd moment bounded | Dec 2, 2026 |
| 2 | `integer_factorization/` | Unconditional $L_N[1/3, O(1)]$ factoring | Nov 25, 2026 |
| 3 | `deterministic_factoring_l34/` | Deterministic $L_N[3/4]$ + quadratic nonresidue | Nov 25, 2026 |
| 4 | `discrete_logarithm/` | Sub-quasi-polynomial DL in fixed characteristic | Nov 25, 2026 |
| 5 | `bimatrix_nash_equilibrium/` | Exact poly-time 1/5-approximate Nash | Nov 25, 2026 |
| 6 | `logrank_conjecture/` | Breaking $\sqrt{r}$ barrier → $r^{1/2-\varepsilon}$ | Nov 25, 2026 |
| 7 | `edge_reconstruction/` | Linear density ($1000n$) edge reconstruction | Nov 25, 2026 |
| 8 | `fictitious_play_convergence/` | Polynomial dimension dependence for FP | Nov 23, 2026 |
| 9 | `subadditive_prophet_inequalities/` | $O(\log\log\log m)$ prophet inequalities | Nov 23, 2026 |
| 10 | `vc_sample_compression/` | $O(d^2\log^2 d)$ sample compression | Nov 18, 2026 |
| 11 | `ce_convex_games/` | Intractability of approx. CE in convex games | Oct 30, 2026 |
| 12 | `README.md` | Index | — |

### 3.3 `1337isnot1337/integer-factoring` (Python + Lean, 12 stars, Apache-2.0)

**Main theorem:** Deterministic factoring with runtime $T(n) \le C \cdot 2^{Cn/\sqrt{\lfloor\log_2 n\rfloor+1}} = \exp(O(n/\sqrt{\log n}))$ where $n$ = bit length.

**Comparison with Cogentic:**

| System | Bound | Type | vs $L_N[1/2]$ |
|---|---|---|---|
| **1337isnot1337** | $\exp(O(\log N / \sqrt{\log\log N}))$ | Deterministic | **Worse** (larger) asymptotically |
| **Cogentic** | $L_N[1/3] = \exp((\log N)^{1/3}(\log\log N)^{2/3})$ | Proven (likely randomized) | **Better** (smaller) |
| **Cogentic** | $L_N[3/4] = \exp((\log N)^{3/4}(\log\log N)^{1/4})$ | Deterministic | **Better** (smaller) |

Asymptotically: $L_N[1/3] \ll L_N[3/4] \ll L_N[1/2] \ll \exp(O(\log N/\sqrt{\log\log N}))$.

**Cogentic's results are strictly stronger** than the integer-factoring repo's main theorem. The repo itself acknowledges its bound is "an asymptotic worst-case bound, not a practical factoring speedup" and that "saving exponent above 1/2 is not established."

**Repo scale:** 5,940 files — `evidence/` (thousands of JSON), `research/` (hundreds of markdown notes), `formal-appendix/` (Lean), `variants/k6/` (Lean), `tools/` (hundreds of Python/C++). Uses Anthropic's Appendix B clique evaluator + Rudich/Rousseau multiplication-network reduction. Accepted by "Big O Speedrun" at exponent 1/2.

**AGENTS.md directive:** "Cross the barrier, not polish a blocked family." Protected-core barriers exclude boundary-only optimization. Crossing target: $\rho < 1/\sqrt{2}$.

---

## 4. Cross-Pollination Check (Zero Smuggling)

### 4.1 `lsernau/abc-lean` (LPI-144) — **GENUINE OVERLAP: Cohen–Lenstra adjacent**

- **Repo:** "A Lean 4 proof of the ABC conjecture and several related conjectures" by Alpöge et al. with Claude; simplification by Luke Sernau
- **Direct overlap file:** `src/Theorems/NumberFields.lean`
  - `classGroup_torsion_le`: $l$-torsion of class group $\le C \cdot |\text{discr } K|^\varepsilon$ for fields of bounded degree (Brumer–Silverman, Duke, Zhang, Ellenberg–Venkatesh)
  - `malle_upper_bound`: Malle's conjecture upper bound over $\mathbb{Q}$
  - `card_numberFields_discr_le`: Counting number fields by discriminant
- **Infrastructure:** `src/Lib/LFunction/Hecke/ArakelovClassGroup.lean`, `src/Lib/NumberField/Discriminant/FieldCounts.lean`, `src/Definitions/NumberField/` (ArtinLFunction, CMNumbers, Place, Radical, Subfield), extensive Adelic machinery
- **Connection to Cogentic:** Both work on **class group torsion** in number fields. abc-lean proves *upper bounds* on $l$-torsion ($\le C \cdot |\text{disc}|^\varepsilon$); Cogentic proves *exact average* of 5-torsion (= 2) for imaginary quadratic fields. **Complementary, not overlapping** — different techniques (Vojta/ABC machinery vs. analytic number theory + Cogentic discovery).
- **Potential collaboration:** abc-lean's `ClassGroup` and `NumberField` Lean infrastructure could serve as a foundation for formalizing Cohen–Lenstra-style results. The `ArakelovClassGroup` and discriminant bound libraries are directly relevant.

### 4.2 `Foundation-0/math0` — **WEAK OVERLAP: Ramsey/Erdős certificates**

- **Repo:** Foundation-0's machine-checkable mathematics hub (Python + Lean), directed by Ahraz Arifuddin
- **Relevant content:**
  - `certs/combinatorics/ramsey-schur-van-der-waerden/` — Ramsey, Schur, van der Waerden certificates with `data/erdos.json`, `data/ramsey.json`
  - `packages/graph-rayleigh-lean/` — Dirichlet's principle, Rayleigh monotonicity for finite multigraphs
  - Multiple Wave 2 Round provenance studies using "aletheia v1.4.0" (the user's Aletheia)
- **Connection to Cogentic:** Erdős–Hajnal is a Ramsey-theoretic result. math0 has Ramsey certificate infrastructure but **no Erdős–Hajnal-specific work**. The graph theory Lean packages (`graph-rayleigh-lean`) are spectral/graph-theoretic but not induced-subgraph-Ramsey focused.
- **Potential collaboration:** math0's certificate infrastructure (dual-checker pattern, exact-rational oracles) could be applied to verify combinatorial claims from Cogentic-style discoveries. The `ramsey-schur-van-der-waerden` cert system is the closest analog.

### 4.3 `1337isnot1337/integer-factoring` — **COMPETITIVE, NOT COLLABORATIVE (currently)**

- Cogentic's $L_N[1/3]$ (proven) and $L_N[3/4]$ (deterministic) **strictly dominate** the repo's $\exp(O(n/\sqrt{\log n}))$ bound asymptotically.
- The repo's AGENTS.md explicitly prioritizes "crossing the barrier" over polishing blocked families.
- **Potential collaboration note for Cinna:** The integer-factoring repo has extensive infrastructure (5,940 files, Lean formal appendix, Big O Speedrun verification pipeline). If the repo's authors were to adopt or build upon Cogentic's $L_N[1/3]$/$L_N[3/4]$ techniques, the repo's verification infrastructure could provide independent replication. Conversely, the repo's deterministic approach (clique evaluator + multiplication networks) is orthogonal to Cogentic's number-field-sieve-style approach — a hybrid could be explored. **However, no evidence of direct collaboration exists at this time.**

### 4.4 Google DeepMind's Aletheia (arXiv:2602.10177) — **DIRECT ARCHITECTURAL RELATIONSHIP**

- **NOT the same as Foundation-0/aletheia.** This is Google DeepMind's internal math research agent powered by Gemini Deep Think.
- **"Aletheia 2"** (sequel) was used by Carlo Pagano to **guide Cogentic** on the Cohen–Lenstra problem: "found a flexible generalization of Cogentic's concepts to guide it to these results."
- This represents a **meta-orchestration layer**: Aletheia 2 → guides Cogentic → produces proofs → Lean formalization.
- **Architecture lesson:** The most powerful results came not from Cogentic alone, but from **Aletheia 2 steering Cogentic** — a higher-level agent providing strategic direction to the multi-agent proof-discovery system.

---

## 5. Aletheia Architecture Lessons (Cogentic vs. Foundation-0/aletheia)

### 5.1 What Cogentic Has That Aletheia Does Not

| Mechanism | Cogentic | Foundation-0/aletheia (inferred from math0 README) |
|---|---|---|
| **Adversarial dual verification** | Two independent verifiers (individual + cross-draft); draft accepted only if BOTH pass | Single verification pass (R5 mutation testing mentioned) |
| **Persistent verified ledger** | Confirmed lemmas extracted from *rejected* proofs, re-verified in isolation, reused across rounds | Not mentioned |
| **Dead-end recording** | Verified counterexamples recorded as "excluded" to prevent revisiting | Not mentioned |
| **Process-level adaptation** | Dedicated advisor agent reviews logs across ALL rounds, identifies systemic patterns, adjusts global instructions | Not mentioned |
| **Per-prover individualized briefings** | Each prover gets a unique summarizer-written briefing; different readings of same history | Not mentioned |
| **Cross-draft blind-spot detection** | Second verifier reads all drafts side-by-side to spot shared blind spots | Not mentioned |
| **Direction-without-method assignment** | Provers told *what* to prove, never *how*; orchestrator/advisor forbidden from mathematical opinions | Not mentioned |
| **Meta-orchestration layer** | Aletheia 2 can guide/steer Cogentic at a strategic level | Not mentioned |
| **Natural-language-first, Lean-downstream** | Discovery in natural language; Lean formalization as separate downstream step | Lean-first approach (pure-Init Lean 4.36.0) |

### 5.2 Lightweight Improvements to Fold into Aletheia

**Without bloating AGENTS.md**, the following mechanisms can be added as **optional protocol extensions**:

1. **Dead-end ledger (highest ROI, lowest complexity):**
   - When a proof attempt fails verification, record *why* it failed (which step, which objection).
   - When a counterexample is found, record the excluded bound.
   - Before starting a new attempt, check the dead-end ledger.
   - **Implementation:** Append-only JSONL file `dead_ends.jsonl` with `{direction, attempt, obstruction, verdict}` entries.

2. **Dual verification with cross-draft review:**
   - Instead of one verifier, use two: (a) line-by-line adversarial verifier, (b) cross-draft verifier that reads all attempts side-by-side.
   - **Implementation:** Two-pass verification in the existing pipeline; second pass only triggers when multiple attempts exist for the same direction.

3. **Verified fragment extraction:**
   - When a proof is rejected, don't discard it entirely. Extract any lemmas that were independently verified.
   - Re-verify extracted lemmas in isolation. Survivors go into a `verified_lemma_ledger`.
   - **Implementation:** Post-rejection audit step; lemmas stored as standalone statements with their own verification status.

4. **Process advisor pattern (lightweight):**
   - After each round, a cheap summarization pass over verification logs identifies recurring failure patterns.
   - Inject warnings into subsequent prover prompts: "Previous attempts repeatedly failed at step X because of Y."
   - **Implementation:** Template-based pattern matching on verification log tags, not a full agent.

5. **Direction-without-method constraint:**
   - Add to AGENTS.md: "When delegating proof attempts, specify the target claim (bound, constant, construction) but not the proof technique. Do not suggest approaches."
   - **Implementation:** One-line prompt template change.

These five mechanisms require **zero new agent roles** — they are protocol-level patterns that can be implemented as prompt templates, file-based ledgers, and pipeline stage additions.

---

## 6. arXiv Paper Details

### arXiv:2609.40324 — Cogentic system paper
- **v1:** Sep 30, 2026 (212 KB); **v2:** Oct 1, 2026 (213 KB)
- **License:** CC BY-NC-SA 4.0
- **Categories:** cs.AI
- **5 original results:** Online inverse linear optimization, two-sided Bulow–Klemperer, anytime regret, simple vs. optimal revenue, autobidding PoA

### arXiv:2610.05317 — Nash 1/3 barrier (Li & Li, external)
- **Date:** Oct 4, 2026
- **Result:** ~0.30954+δ approximation (breaks 1/3 but does NOT reach 1/5)
- **Technique:** Enriches Tsaknakis–Spirakis framework with strategy mixing + automated approximation analysis
- **Note:** This is NOT a Cogentic paper — it's concurrent external work that Cogentic's 1/5 result surpasses

### arXiv:2610.08768 — Fictitious play (Abernethy, Lazarsfeld, Wibisono, external)
- **Date:** Oct 6, 2026 (v2: Nov 3, 2026)
- **Result:** $\Theta(t^{-1/k})$ for all $k \ge 2$, with $(k+1)^2-5$ actions per player
- **Construction:** Recursive from rock-paper-scissors; unique best responses after prescribed initial action
- **Note:** Concurrent external work; Cogentic's result is complementary (dimension dependence)

### arXiv:2610.24887 — Erdős–Hajnal for paths (Tung H. Nguyen, external)
- **Date:** Oct 17, 2026 (v2: Oct 20, 2026)
- **Result:** Erdős–Hajnal for excluding an arbitrary path (all $P_k$)
- **Technique:** Novel Gyárfás path argument — "bookkeeping blockades" and "splitting paths"
- **Note:** Nguyen was FIRST; Cogentic independently proved all $P_k$ afterward and added Lean formalization + extensions (spiders, birds, brooms)

### arXiv:2611.25011 — Sample compression (Cogentic team + Moran + Warmuth)
- **Date:** Nov 18, 2026
- **Result:** $O(d^2 \log^2 d)$ sample compression for all VC classes
- **Significance:** Settles polynomial version of Floyd–Warmuth 1995 conjecture
- **Authors:** 9 (full Cogentic team + Shay Moran + Manfred K. Warmuth)

---

## 7. Summary: Exact Operator Matrix

| # | Operator | Prior | Cogentic | Field |
|---|---|---|---|---|
| 1 | Cohen–Lenstra 5-torsion avg | $O_\varepsilon(X^{1/4+\varepsilon})$ | **Exactly 2** | Number theory |
| 2 | Cohen–Lenstra 3-torsion 2nd moment | Unbounded? | **Bounded** | Number theory |
| 3 | Integer factoring (proven) | $L_N[1/2]$ (1992) | $L_N[1/3]$ | Number theory |
| 4 | Integer factoring (deterministic) | None subexp | $L_N[3/4]$ | Number theory |
| 5 | Discrete log (small char) | $n^{O(\log n)}$ | $n^{o(\log n)}$ | Number theory |
| 6 | Approximate Nash | $1/3$ (~0.31 recent) | $1/5$ | Game theory |
| 7 | Fictitious play convergence | $T^{-1/3}$ | $T^{-\Theta(1/\sqrt{N})}$ | Game theory |
| 8 | Erdős–Hajnal paths | $P_5$ only (2023) | **All $P_k$** + spiders/birds/brooms | Combinatorics |
| 9 | Edge reconstruction density | $\Omega(n\log n)$ (1977) | $1000n$ | Combinatorics |
| 10 | Log-rank exponent | $\sqrt{r}$ (2023) | $r^{1/2-\varepsilon}$ | Complexity |
| 11 | Sample compression | $\exp(O(d))$ (2016) | $O(d^2\log^2 d)$ | Learning theory |
| 12 | Online inverse linear opt | $O(d\ln T)$ | $O(d)$ uniform in $T$ | Online learning |
| 13 | Two-sided Bulow–Klemperer | 20,000+/side | **+2** on smaller side | Auction theory |
| 14 | Anytime regret (n experts) | $\sqrt{t\ln n}$ | $(1+o(1))\sqrt{t\ln n/2}$ | Online learning |
| 15 | Simple vs. optimal revenue | 5.2 | 3.52 | Mechanism design |
| 16 | Autobidding PoA (2 bidders) | 1.8 | **1.5 (tight)** | Auction theory |
| 17 | Autobidding PoA (n bidders) | $2-4/(n+4)$ lower | $2-1/(4n+1)$ upper | Auction theory |
| 18 | Subadditive prophet inequality | — | $O(\log\log\log m)$ | Auction theory |
| 19 | CE in convex games | — | **Intractable** | Game theory |

---

*Generated for Wave 2 of LPI-145. All formulas exact. Zero vocabulary smuggling. All claims traceable to source URLs.*
