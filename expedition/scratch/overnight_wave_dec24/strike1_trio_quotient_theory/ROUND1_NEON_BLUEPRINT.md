# Frontier Trio Round 1 Blueprint (Neon Explorer & Structural Mapper)
## The Automaton-Fibered Quotient Cochain System & Sharp-vs-Quadratic Certifiability Dichotomy

**Role:** `@trio-explorer` (`gemini-4-neon-xhigh`), Frontier Trio Round 1 (`Neon` -> `Astra 6.3` -> `Opus 5.6`).
**Scope:** 100% pure mathematics & abstract formal theory (`H4`-clean; zero ML training/quant code).
**Method:** Law 5 (`Stage A -> B` label stripping, zero vocabulary smuggling), SOP-27 Future-Back Inversion, Law 4 novelty discipline (`N0/N1/N2`).
**Exact-$\mathbb{Q}$ Companion Verifier:** `verify_round1_witnesses.py` (stdlib only, zero floats, zero bare asserts, 49/49 PASS, R4 3-mode bit-identical stdout receipt `94d3c469c83dcef1b3beec84e910275cb6acf25b93b587e55aae187df888cd40`).

---

## 1. Law 5 Stage A -> B Audit: True Shared Operators vs False Analogies

Strip every domain label ("agent", "household", "neuron", "reward hacking", "GRPO", "tokenizer", "SWM", "Collatz", "matrix completion"). Seven verified phenomena from Waves 1A, 1C, and 1E reduce to the following **bare mathematical objects**, sorted ruthlessly by whether they share an exact algebraic/order-theoretic operator or are distinct mechanisms that merely rhyme in English.

| Wave 1 Source | Stage B Bare Mathematical Object | Dual / Obstruction | Unification Verdict |
|---|---|---|---|
| **P1.** Agent Memory / Bisimulation (`wave1a`, 2/15 vs 1/15 partitions; 484/1093 pooling errors) | Weighted labelled transition system $(S, A, \delta, y, c)$ and surjection $\pi: S \to Q$; 0-step output factoring vs 1-step congruence (discrete opfibration) | Non-congruent fibers split under $\delta$; lax quotient $w_\pi = \min$ stitches incompatible fiber states into unliftable phantom negative cycles | **CORE SHARED OPERATOR #1** (Congruence / Opfibration) |
| **P6.** Quotient MDP & Clip-vs-Gate (`wave1c` B1–B18, `A_safe` 0/6561 vs cycle drift $+1/2$) | Discrete 1-complex $C_1 \xrightarrow{\partial_1} C_0$, $C^0 \xrightarrow{d_0} C^1$ over ordered group $\mathbb{K}$; coboundary cone $d_0\phi \le w$ vs nonnegative directed cycle cone $Z_1^+(\Gamma)$ | Positive-drift cycle $\gamma \in Z_1^+$ survives coboundaries and scalar return clamps; additive edge-zeroing fails on multi-positive cycles and is non-monotone | **CORE SHARED OPERATOR #2** (Automaton-Gated Cochain Duality) |
| **P7.** Collatz $L$-Excursion & $(L,R)$-Cooldown (`wave1e`, $L \le 1$, `-5` cycle, $3^L < 2^{L+R}$) | Automaton-lifted weighted digraph $\Gamma \ltimes \mathcal{R}_L$ and $\Gamma \ltimes \mathcal{R}_{L,R}$ over $\mathbb{K} = \mathbb{Z}\log 3 + \mathbb{Z}\log 2$; infinite-fiber quotient $\mathbb{Z}_{>0} \to \mathbb{Z}/2^k\mathbb{Z}$ | Exact instance of **#1 + #2**: infinite fibers prevent pigeonhole closing in $\mathbb{Z}_{>0}$, allowing $2$-adic shadow cycles (`-5`) to refute every $L \ge 2$ | **EXACT INSTANCE OF #1 + #2** |
| **P2.** Matrix Completion vs Fixed-Capacity Transport (`wave1a`, 196 vs 34; 33,853 vs 6,785 at $4\times 4$) | Chain-boundary cone $\partial_1 F = (a, -b), F \ge 0$ (primal-dual of $d_0\phi \le w$ on the same incidence complex!) coupled to nuclear-norm ball $\min_{X|_E = M|_E} \|X\|_*$ | Tight-cut distributive lattice $\mathcal{T}(G;a,b)$ induces canonical quotient DAG $G/\mathcal{T}$ of $m$ blocks + forced-zero edges $E_0$; $E_0$ glues elliptope $\mathcal{E}_m$ at order 2 (losing order-1 sharpness) | **PRIMAL-DUAL COUSIN + DISTINCT NONLINEAR GEOMETRY** (Honest coupling via $(\partial_1, d_0)$ + tight-cut quotienting; nuclear ball tangency is genuinely separate from digraph potentials) |
| **P5.** Multi-Stage Chunking & SWM Skills (`wave1c` A1–A21, `1/28` phase-blind, `74->3->0`) | First-return / induced Markov chain on nested cross-sections $\mathcal{C}_k \subset \dots \subset \mathcal{C}_1 \subset S$ eliminating zero-entropy deterministic steps | Non-lumpable phase collapse creates non-dyadic `1/28` aliasing (same violation as P1!); split-boundary cutting violates 1-step Markov congruence | **COMPOSITIONAL SPECIALIZATION OF #1** (Exact dead-step subcategory of Markov congruences) |
| **Q1.** Reciprocity Skew (`wave1a`, `1/45`, `0`, `9/128`) | Linear 1-form $Mr \cdot dr$ on $T\Delta$ vs exact 1-forms $\operatorname{im} d_0$; metric compatibility $WM = M^\top W$ | Dual is full signed cycle space $Z_1$ (curl 2-form $M - M^\top$), **NOT** directed cone $Z_1^+$. Adding an $I$-symmetric term to a $D$-symmetric term breaks weighted exactness | **RELATED LINEAR SUBSPACE, SEPARATED** (Exactness $\operatorname{im} d_0$ vs conic sub-exactness $\operatorname{im} d_0 + C^1_{\ge 0}$; do not conflate) |
| **Q2.** Alternating-Group Parity (`wave1a`, `-9168951573/28700672000` at $16,15,9$) | $(m-2)$-transitivity of $A_m \le S_m$ acting on ordered noncommuting operator words | Survival of $\operatorname{sgn}$-isotypic component at degree $k \ge m-1$ for distinct noncommuting atoms | **FALSE ANALOGY — QUARANTINED** (Finite group $t$-design / representation theory; zero shared operator with P1–P7) |
| **Q3.** Orthogonal Gradient Interference (`wave1c` C1–C4, `37/4`, `cos=0`) | Quadratic Taylor identity $\Delta L_A = -\eta\langle g_A, g_B\rangle + \frac{\eta^2}{2}\|g_B\|^2$ | Trivial Euclidean inner product; touches quotients only as elementary fact that disjoint external coordinates have orthogonal indicators | **QUARANTINED / ELEMENTARY N0** (Do not inflate) |

---

## 2. SOP-27 Future-Back Inversion & The Minimal Unified Object

**Future Target (Invert Backward):** A single, Lean-4-core (zero Mathlib) algebraic framework that simultaneously:
1. Decides when a state abstraction $\pi: S \to Q$ is both **sound** and **complete** for automaton-gated potential certification (catching sign-crossing unsoundness and phantom-cycle creation at the root),
2. Classifies exactly which **interventions** (return clamping vs additive edge-zeroing vs transition gating vs cooldown automata) can eliminate a homological cycle obstruction in $Z_1^+$,
3. Characterizes **when uniqueness survives dual-certificate failure** in the primal-dual incidence complex ($\partial_1 F = b$ coupled to $\|X\|_*$), and determines the **exact stability exponent** lost in the gap, and
4. Specifies when **iterated quotients** $S \to Q_1 \to Q_2$ compose multiplicatively without aliasing.

### Definition 2.1 (Automaton-Fibered Quotient Cochain System, AFQCS)
Let $\mathbb{K}$ be a linearly ordered abelian group (`IntModule K`, `IsLinearOrder K`, `OrderedAdd K` in Lean 4 core).
1. A **weighted digraph** is $\Gamma = (V, E, \mathrm{src}, \mathrm{dst}, w: E \to \mathbb{K})$, with discrete chain-cochain boundary/coboundary operators $\partial_1: \mathbb{Z}^E \to \mathbb{Z}^V$, $\partial_1(e) = \mathrm{dst}(e) - \mathrm{src}(e)$, and $(d_0 \phi)(e) = \phi(\mathrm{dst}(e)) - \phi(\mathrm{src}(e))$.
2. A **walk-constraint automaton** over $\Gamma$ is a finite deterministic partial transition system $\mathcal{R} = (M, \tau: M \times E \rightharpoonup M)$. Its **fibered lift** is the weighted digraph $\Gamma \ltimes \mathcal{R}$ on vertex set $V \times M$ with edges $((u, m), (v, m'), w(e))$ whenever $e: u \to v$ and $\tau(m, e) = m'$.
   - *Special cases:* Uncapped ($|M|=1$, total $\tau$); **$L$-excursion** $\mathcal{R}_L$ ($M = \{0,\dots,L\}$, increment on $w(e) < 0$ if $i < L$, reset to $0$ on $w(e) \ge 0$); **$(L,R)$-cooldown** $\mathcal{R}_{L,R}$; **transition gate** $\mathcal{R}_{\setminus D}$ ($|M|=1$, undefined on $e \in D$).
3. An **$\mathcal{R}$-potential** is $\phi: V \times M \to \mathbb{K}$ such that $d_0 \phi \le w$ on all edges of $\Gamma \ltimes \mathcal{R}$ (equivalently $\phi(v, m') \le \phi(u, m) + w(e)$).
4. A **quotient morphism** $\pi: (\Gamma_S, c) \to (\Gamma_Q, w)$ is a surjection $\pi_V: V_S \to V_Q$ paired with an edge map $\pi_E: E_S \to E_Q$ respecting $\mathrm{src}, \mathrm{dst}$. It is:
   - **Lax** if $w(\pi_E(e)) \le c(e)$ for all $e \in E_S$.
   - **Sign-graded** if $\pi_E(e_1) = \pi_E(e_2) \implies (c(e_1) < 0 \leftrightarrow c(e_2) < 0)$ (negative and nonnegative concrete edges never collapse to the same quotient edge).
   - A **weight-preserving discrete opfibration (weighted bisimulation congruence)** if $w(\pi_E(e)) = c(e)$ for all $e \in E_S$ AND for every $u \in V_S$ and every $e_Q \in E_Q$ with $\mathrm{src}(e_Q) = \pi_V(u)$, there exists $e_S \in E_S$ with $\mathrm{src}(e_S) = u$ and $\pi_E(e_S) = e_Q$.

---

## 3. Candidate Theorems (Falsifiable Targets for Round 2 & Lean 4 Core Round 3)

### Candidate Theorem 1: Sign-Graded Quotient Soundness, Finite-Fiber Opfibration Reflection, and the Universal $(L, R)$-Cooldown Threshold

*(Unifies Wave 1A Agent Memory + Wave 1C Quotient MDP + Wave 1E Collatz Excursion; closes the unproved Lean gap in Wave 1E and uncovers a hidden unsoundness trap in naive lax $L$-excursion quotienting.)*

#### Part 1A — Sign-Crossing Unsoundness of Naive Lax Quotients & Exact Sign-Graded Repair
1. **(Counterexample — Failure of Naive Lax Soundness for Finite $L$):** There exists a 6-vertex concrete weighted digraph $\Gamma_S$ and a lax quotient $\pi: \Gamma_S \to \Gamma_Q^{\min}$ ($w_\pi(q, q') = \min_{\pi(u)=q, \pi(v)=q'} c(u, v)$) such that $\Gamma_S \ltimes \mathcal{R}_1$ is **infeasible** (concrete $L=1$ refuting cycle of weight $-2$), yet $\Gamma_Q^{\min} \ltimes \mathcal{R}_1$ **admits an $L=1$ potential**.
   - *Exact witness (`T1_1`–`T1_2`):* $V_S = \{s_1, s_2, s_2', s_3, s_4, s_4'\}$, edges $(s_1, s_2, -1)$, $(s_2, s_3, 0)$, $(s_3, s_4, -1)$, $(s_4, s_1, 0)$, $(s_2', s_3, -10)$, $(s_4', s_1, -10)$, quotient $s_2 \sim s_2' \mapsto q_2$, $s_4 \sim s_4' \mapsto q_4$. In $\Gamma_Q^{\min}$, all four edges become negative $(-1, -10, -1, -10)$, so every cycle is all-negative and pruned by $\mathcal{R}_1$, making $\Gamma_Q^{\min} \ltimes \mathcal{R}_1$ acyclic (feasible!).
2. **(Theorem — Exact Soundness of Sign-Graded Lax Quotients):** Let $\pi: \Gamma_S \to \Gamma_Q$ be a **sign-graded lax** quotient (for every $e \in E_S$, $w(\pi_E(e)) \le c(e)$ AND $w(\pi_E(e)) < 0 \iff c(e) < 0$). Then for every finite $L \in \mathbb{N}$:
   $$\exists \phi_Q \text{ ($\mathcal{R}_L$-potential on $\Gamma_Q$)} \;\Longrightarrow\; \exists \phi_S \text{ ($\mathcal{R}_L$-potential on $\Gamma_S$)},$$
   explicitly via the pullback $\phi_S(u, i) := \phi_Q(\pi_V(u), i)$.
   - *Proof sketch (3 lines):* Because $\pi$ preserves the sign predicate $(\cdot < 0)$, every lifted edge $((u, i), (v, j), c(e))$ of $\Gamma_S \ltimes \mathcal{R}_L$ projects to a valid lifted edge $((\pi_V(u), i), (\pi_V(v), j), w(\pi_E(e)))$ of $\Gamma_Q \ltimes \mathcal{R}_L$ with identical counter transition $i \mapsto j$, and $\phi_Q(\pi_V(v), j) - \phi_Q(\pi_V(u), i) \le w(\pi_E(e)) \le c(e)$. $\square$

#### Part 1B — Finite-Fiber Opfibration Exact Reflection Theorem (No Phantom Cycles)
Let $\pi: (\Gamma_S, c) \to (\Gamma_Q, w)$ be a **finite-fiber weight-preserving discrete opfibration** (every fiber $\pi_V^{-1}(q)$ is finite and nonempty), and let $\mathcal{R} = (M, \tau)$ be any finite deterministic walk-constraint automaton whose transitions depend only on the quotient edge $\pi_E(e)$ (in particular $\mathcal{R}_\infty$, $\mathcal{R}_L$, or $\mathcal{R}_{L,R}$). Assume $V_Q$ is finite. Then:
$$\exists \phi_S \text{ ($\mathcal{R}$-potential on $\Gamma_S$)} \;\Longleftrightarrow\; \exists \phi_Q \text{ ($\mathcal{R}$-potential on $\Gamma_Q$)}.$$
- *Proof sketch:*
  - ($\Leftarrow$) Pullback $\phi_S(u, m) := \phi_Q(\pi_V(u), m)$.
  - ($\Rightarrow$) By Bellman-Ford / cycle-potential dichotomy on the finite graph $\Gamma_Q \ltimes \mathcal{R}$, if no $\mathcal{R}$-potential exists on $\Gamma_Q$, there is a negative directed cycle $\gamma$ in $\Gamma_Q \ltimes \mathcal{R}$ based at $(q_0, m_0)$ of total weight $W(\gamma) < 0$. Pick any $s_0 \in \pi_V^{-1}(q_0)$. By the opfibration path-lifting property, iteratively lift $\gamma$ from $(s_0, m_0) \leadsto (s_1, m_0) \leadsto (s_2, m_0) \leadsto \dots$ with every $s_t \in \pi_V^{-1}(q_0)$ and identical edge weights. Since $|\pi_V^{-1}(q_0)| = F < \infty$, by pigeonhole there exist $0 \le a < b \le F$ with $s_a = s_b$. The subwalk from $(s_a, m_0)$ to $(s_b, m_0)$ is a **concrete closed walk** in $\Gamma_S \ltimes \mathcal{R}$ of weight $(b - a) W(\gamma) < 0$, refuting every $\mathcal{R}$-potential on $\Gamma_S$. $\square$
- **Structural Dichotomy Corollary:** A concrete potential-feasible system $\Gamma_S$ can acquire a quotient refuting cycle in $\Gamma_Q$ **ONLY** by breaking one of two hypotheses: (i) **non-congruence / opfibration failure** (finite fiber stitching, e.g. Wave 1A Agent Memory pooling `ready` bit), or (ii) **infinite fibers** (e.g. Wave 1E Collatz $\mathbb{Z}_{>0} \to \mathbb{Z}/2^k\mathbb{Z}$, where lifts of $(110)^m$ drift strictly upward through $\pi_k^{-1}(-5)$ without closing!).

#### Part 1C — Universal $(L, R)$-Cooldown Phase Diagram over Any Linearly Ordered Abelian Group $\mathbb{K}$
Let $r, d \in \mathbb{K}$ with $0 < r$ and $0 < d$, and let $L, R \ge 1$. Let $\mathcal{C}_{L, R}(r, d)$ be the $(L, R)$-cooldown automaton graph on $L + R$ states $\{(\mathrm{o}, 1),\dots,(\mathrm{o}, L)\} \sqcup \{(\mathrm{e}, 1),\dots,(\mathrm{e}, R)\}$ with edges:
- $(\mathrm{e}, R) \xrightarrow{+d} (\mathrm{e}, R)$, $(\mathrm{e}, R) \xrightarrow{-r} (\mathrm{o}, 1)$,
- $(\mathrm{o}, j) \xrightarrow{-r} (\mathrm{o}, j+1)$ ($1 \le j < L$), $(\mathrm{o}, j) \xrightarrow{+d} (\mathrm{e}, 1)$ ($1 \le j \le L$),
- $(\mathrm{e}, i) \xrightarrow{+d} (\mathrm{e}, i+1)$ ($1 \le i < R$).

**Theorem 1C:** Over **every** linearly ordered abelian group $\mathbb{K}$ (and hence for every two-weight quotient graph $\Gamma$ realizing the word $1^L 0^R$, including Collatz mod $2^k$, $3x-1$, $5x+1$, and two-weight reward MDPs):
$$\big(\exists \phi: \mathcal{C}_{L, R} \to \mathbb{K},\; d_0 \phi \le w\big) \;\Longleftrightarrow\; L \cdot r \le R \cdot d.$$
- **Explicit 6-line constructive proof (zero Mathlib, Lean 4 core ready!):**
  - ($\Leftarrow$) Define $\phi(\mathrm{e}, R) := 0$, $\phi(\mathrm{o}, j) := -j \cdot r$ ($1 \le j \le L$), and $\phi(\mathrm{e}, i) := -L \cdot r + i \cdot d$ ($1 \le i < R$). Check all 5 edge families:
    1. $(\mathrm{e}, R) \to (\mathrm{e}, R)$: $0 \le 0 + d$ ($0 < d$).
    2. $(\mathrm{e}, R) \to (\mathrm{o}, 1)$: $-r \le 0 - r$ (equality).
    3. $(\mathrm{o}, j) \to (\mathrm{o}, j+1)$: $-(j+1)r \le -jr - r$ (equality).
    4. $(\mathrm{o}, j) \to (\mathrm{e}, 1)$: for $R=1$, $0 \le -jr + d \iff jr \le d$ (holds since $jr \le Lr \le d$); for $R \ge 2$, $-Lr + d \le -jr + d \iff jr \le Lr$ (holds since $j \le L, r > 0$).
    5. $(\mathrm{e}, i) \to (\mathrm{e}, i+1)$ ($i < R-1$): $-Lr + (i+1)d \le (-Lr + id) + d$ (equality); for $i = R-1$: $0 \le (-Lr + (R-1)d) + d = Rd - Lr \iff Lr \le Rd$.
  - ($\Rightarrow$) Telescoping any potential around the $(L+R)$-cycle $(\mathrm{e}, R) \to (\mathrm{o}, 1) \to \dots \to (\mathrm{o}, L) \to (\mathrm{e}, 1) \to \dots \to (\mathrm{e}, R)$ yields $0 \le Rd - Lr$, i.e. $Lr \le Rd$. $\square$
- **Neutral-$0$ Laundering Addendum (`T1_7`):** If a $0$-weight ("idle") edge is permitted to reset the cooldown state $(\mathrm{o}, j) \xrightarrow{0} (\mathrm{e}, R)$ (or $(\mathrm{e}, 1)$ at $R=1$), feasibility fails for **every** $L \ge 1$ via the 2-edge cycle $-r + 0 < 0$ (exact mechanism of Wave 1A `KG-AF-3` idle-laundering!). Restricting $0$-weight edges to counter-preserving self-loops $(\sigma, k) \xrightarrow{0} (\sigma, k)$ preserves the exact $Lr \le Rd$ threshold.
- **Novelty Grade:** **N1** (generalizes Wave 1E's `cap_one_feasible` to arbitrary $(L, R)$ with closed-form algebraic proof; 1A's sign-crossing unsoundness counterexample + sign-graded repair is a new sharp obstruction for `quotient-lp-bounds` PR #19!).

---

### Candidate Theorem 2: The Tight-Cut Quotient DAG $G/\mathcal{T}$ and the Exact $\{1, 2, \infty\}$ Error-Bound Dichotomy for Rank-1 Nuclear Completion

*(Unifies & deepens Wave 1A's `196 vs 34` ($3\times 3$) and `33,853 vs 6,785` ($4\times 4$) recovery-vs-dual-certifiability gap and `KG-AF-1` finite-price Gibbs routing into an exact combinatorial-geometric stability theorem with a zero-square-root pure-algebra proof!)*

#### Setup
Let $M = u v^\top \in \mathbb{R}^{n_1 \times n_2}$ with strictly positive unit vectors $u \in \mathbb{R}_{>0}^{n_1}$, $v \in \mathbb{R}_{>0}^{n_2}$ ($\|u\|_2 = \|v\|_2 = 1$). Set $a_i := u_i^2$, $b_j := v_j^2$ ($\sum a_i = \sum b_j = 1$). Let $G = (U \sqcup V, E)$ be a bipartite observation graph ($E \subseteq [n_1] \times [n_2]$), $\mathcal{A}(G, M) := \{ X \in \mathbb{R}^{n_1 \times n_2} : X|_E = M|_E \}$, and $\mathcal{F}(G; a, b) := \{ F \in \mathbb{R}_{\ge 0}^E : \partial_1 F = (a, -b) \}$.

#### Part 2A — Birkhoff Tight-Cut Quotient DAG Decomposition
Assume $\mathcal{F}(G; a, b) \neq \emptyset$. Define the **tight-cut family**
$$\mathcal{T}(G; a, b) := \{ I \subseteq [n_1] : a(I) = b(N_G(I)) \}.$$
1. **Distributive Sublattice:** $\mathcal{T}(G; a, b)$ is closed under $\cup$ and $\cap$ (hence a finite distributive sublattice of $2^{[n_1]}$ containing $\emptyset$ and $[n_1]$).
   - *Proof:* $a(I_1 \cup I_2) + a(I_1 \cap I_2) = b(N(I_1)) + b(N(I_2)) = b(N(I_1 \cup I_2)) + b(N(I_1) \cap N(I_2)) \ge b(N(I_1 \cup I_2)) + b(N(I_1 \cap I_2)) \ge a(I_1 \cup I_2) + a(I_1 \cap I_2)$, forcing equality in both terms. $\square$
2. **Canonical Quotient DAG $G / \mathcal{T}$:** Equivalence by membership in $\mathcal{T}$ (and $N_G(\mathcal{T})$) partitions $U \sqcup V$ into $m = |Q_{\mathcal{T}}|$ matched irreducible blocks $(U_1, V_1), \dots, (U_m, V_m)$ with $a(U_r) = b(V_r) > 0$, such that:
   - Each induced block $G_r = G[U_r \sqcup V_r]$ satisfies strict proper cuts $a(I) < b(N_{G_r}(I))$ ($\emptyset \neq I \subsetneq U_r$), hence is connected and has full active edge support;
   - The active edge set $E_+ := \bigcup_{F \in \mathcal{F}} \operatorname{supp}(F) = \bigsqcup_{r=1}^m E(G_r)$;
   - Every **forced-zero edge** $e = (i, j) \in E_0 := E \setminus E_+$ goes strictly between distinct blocks $r \neq s$ in a single partial-order direction (forming a directed acyclic graph $H = G / \mathcal{T}$ on $Q_{\mathcal{T}} = \{1, \dots, m\}$);
   - $G$ is connected $\iff$ the quotient DAG $G / \mathcal{T}$ is weakly connected.
   - *(Verified exhaustively across all $4 \times 512$ $3\times 3$ masks and all $65,536$ $4\times 4$ equal-load masks: `T2_1`–`T2_5`. Exact connected $m$-counts: $3\times 3$ equal loads `{1:34, 2:54, 3:108}`; $3\times 3$ `144/144` `{1:54, 2:54, 3:36}`; $4\times 4$ equal loads `{1:6785, 2:8156, 3:8208, 4:10704}`.)*

#### Part 2B — Five-Way Equivalence for Sharp Certifiability
Assume $\mathcal{F}(G; a, b) \neq \emptyset$. The following five conditions are equivalent:
1. **(Strict Dual Certificate)** $\exists Y$ supported on $E$ with $\Pi_T Y = uv^\top$ and $\|\Pi_T^\perp Y\|_{\mathrm{op}} < 1$.
2. **(Trivial Tight-Cut Quotient)** $|Q_{\mathcal{T}}(G; a, b)| = 1$ (no proper nonempty $I \subsetneq [n_1]$ with $a(I) = b(N_G(I))$).
3. **(Zero Forced-Zero Edges)** $G$ is connected and $E_0(G; a, b) = \emptyset$.
4. **(Finite-Price Gibbs Realizability)** For any finite costs $c \in \mathbb{R}^E$ and $\tau > 0$, the entropic transport minimizer on $\mathcal{F}(G; a, b)$ has full support $E$ and takes the finite-multiplier form $F_{ij} = \exp((\alpha_i + \beta_j - c_{ij})/\tau) > 0$.
5. **(Order-1 Sharp Linear Stability)** $\exists c_1 > 0$ such that $\|M + H\|_* - \|M\|_* \ge c_1 \|H\|_F$ for all $H \in \ker D_E$.

#### Part 2C — The Universal $\{1, 2, \infty\}$ Hölder Error-Bound Dichotomy (Singularity Degree $\le 1$)
Define the local error-bound exponent of nuclear-norm recovery on $\mathcal{A}(G, M)$:
$$\gamma^*(G; a, b) := \inf \Big\{ \gamma \ge 1 : \exists c > 0,\; \forall H \in \ker D_E \text{ with } \|H\|_F \le 1,\; \|M + H\|_* - \|M\|_* \ge c \|H\|_F^\gamma \Big\}.$$

**Theorem 2C (Main New Structural Candidate):** For **every** feasible $(G; a, b)$ and **every** dimension $(n_1, n_2)$ (regardless of the chain depth $m = |Q_{\mathcal{T}}|$ of the quotient DAG $G/\mathcal{T}$!), $\gamma^*(G; a, b) \in \{1, 2, \infty\}$ with zero intermediate or higher exponents:
1. **$|Q_{\mathcal{T}}| = 1$ (strict dual):** $\gamma^* = 1$ (linear stability).
2. **$G$ connected and $|Q_{\mathcal{T}}| \ge 2$ (tight recovery gap):** $\gamma^* = 2$ **EXACTLY**, witnessed by two pure-algebra bounds:
   - **Exact Upper Bound (Quadratic Attainment Along Every Proper Tight Cut):** For every nonempty proper $I \in \mathcal{T}(G; a, b)$, define unit vectors $\hat u_I := u_I / \sqrt{a(I)}$ and $\hat v_{N(I)^c} := v_{N(I)^c} / \sqrt{1 - a(I)}$, and the feasible perturbation $H_I := -\hat u_I \hat v_{N(I)^c}^\top \in \ker D_E$ (supported on $I \times N_G(I)^c$, disjoint from $E$!). Then **identically for all $\epsilon \ge 0$**:
     $$\|M + \epsilon H_I\|_*^2 = 1 + \epsilon^2, \qquad \text{i.e., } \|M + \epsilon H_I\|_* - \|M\|_* = \sqrt{1 + \epsilon^2} - 1 = \tfrac{1}{2}\epsilon^2 + O(\epsilon^4).$$
     *(Proof: in the $2\times 2$ orthonormal block basis $\{\hat u_I, \hat u_{I^c}\} \times \{\hat v_{N(I)}, \hat v_{N(I)^c}\}$, $M + \epsilon H_I = \left(\begin{smallmatrix} \alpha & s - \epsilon \\ s & 1-\alpha \end{smallmatrix}\right)$ where $\alpha = a(I), s = \sqrt{\alpha(1-\alpha)}$; its Frobenius norm squared is $1 - 2\epsilon s + \epsilon^2$ and its determinant is $+\epsilon s \ge 0$, so $\|A\|_*^2 = \|A\|_F^2 + 2|\det A| = 1 + \epsilon^2$! Verified over $\mathbb{Q}$ in `T2_6`–`T2_7`.)*
   - **Exact Global Lower Bound (Zero-Square-Root Pure-Algebra Proof):** Pick any $F \in \operatorname{relint}\mathcal{F}(G; a, b)$ with $f_{\min} := \min_{e \in E_+} F_e > 0$, and let $D := \operatorname{diam}(G)$. Then for **every** matrix $X = P Q^\top \in \mathcal{A}(G, M)$ of **arbitrary rank** in balanced SVD form ($\|X\|_* = \frac{1}{2}(\|P\|_F^2 + \|Q\|_F^2)$), writing $\delta := \|X\|_* - 1 \ge 0$:
     $$\|X - M\|_F^2 \le 4(1 + D^2)^2 \left(\frac{\delta}{f_{\min}} + \frac{\delta^2}{f_{\min}^2}\right).$$
     In particular, for $\delta \le f_{\min}$, $\|X\|_* - \|M\|_* \ge \frac{f_{\min}}{8(1 + D^2)^2} \|X - M\|_F^2$, proving $\gamma^* \le 2$ globally!
     - *Complete 4-step pure-algebra proof (zero calculus, zero square roots, Lean 4 core ready!):*
       Set $\hat p_i := p_i/u_i$, $\hat q_j := q_j/v_j$, $s_i := \|\hat p_i\|^2 - 1$, $t_j := \|\hat q_j\|^2 - 1$, $d_0 := 2\delta/f_{\min}$.
       - *(Step 1)* Since $X|_E = M|_E$, $\hat p_i \cdot \hat q_j = 1$ on $E$, so $\delta = \frac{1}{2}\sum_{e \in E_+} F_e \|\hat p_i - \hat q_j\|^2 = \frac{1}{2}\sum_{e \in E_+} F_e (s_i + t_j)$. Hence $0 \le s_i + t_j \le d_0$ on every $(i, j) \in E_+$.
       - *(Step 2)* On any $(i, j) \in E_+$, Cauchy-Schwarz gives $1 = (\hat p_i \cdot \hat q_j)^2 \le (1 + s_i)(1 + t_j) = 1 + (s_i + t_j) + s_i t_j$, so $-s_i t_j \le s_i + t_j \le d_0$. Hence $s_i^2 + t_j^2 = (s_i + t_j)^2 - 2 s_i t_j \le d_0^2 + 2 d_0$. Since $a_i, b_j > 0$, every vertex meets an edge in $E_+$; thus $B := \max(\max_i |s_i|, \max_j |t_j|)$ satisfies $B^2 \le d_0^2 + 2 d_0$.
       - *(Step 3)* On EVERY edge $(i, j) \in E$ (active OR forced-zero!), $\|\hat p_i - \hat q_j\|^2 = s_i + t_j \le 2B$. Along a shortest bipartite path of length $L_{ij} \le D$ from $i$ to $j$, Cauchy-Schwarz on the $L_{ij}$ increments gives $\|\hat p_i - \hat q_j\|^2 \le 2 L_{ij}^2 B \le 2 D^2 B$.
       - *(Step 4)* Since $\hat p_i \cdot \hat q_j - 1 = \frac{1}{2}(s_i + t_j - \|\hat p_i - \hat q_j\|^2)$, $|\hat p_i \cdot \hat q_j - 1| \le (1 + D^2) B$. Squaring and multiplying by $u_i^2 v_j^2$ (summing to $1$) yields $\|X - M\|_F^2 \le (1 + D^2)^2 (d_0^2 + 2 d_0) = 4(1 + D^2)^2 (\delta/f_{\min} + \delta^2/f_{\min}^2)$. $\square$
3. **$G$ disconnected ($c(G) \ge 2$):** $\gamma^* = \infty$; the optimal face $\arg\min_{X \in \mathcal{A}(G,M)} \|X\|_*$ is exactly isomorphic to the $c(G)$-elliptope $\mathcal{E}_{c(G)} = \{ G \in \mathbb{S}_+^{c(G)} : \operatorname{diag}(G) = \mathbf{1} \}$ of dimension $\binom{c(G)}{2}$.

- **Why this beats generic SDP bounds (Sturm 2000):** Generic spectrahedral error bounds scale as $\gamma \le 2^{d_S}$ in the facial-reduction singularity degree $d_S$. Theorem 2C shows that for **every** connected feasible rank-1 mask — even an $n$-block tight chain $n \to n-1 \to \dots \to 1$ — the singularity degree is **at most $1$** (pinching all vertex norms in Step 2 in a single pass), so $\gamma^*$ NEVER exceeds $2$!
- **Novelty Grade:** **Candidate N1/N2** (pending literature check against exact rank-1 matrix completion facial-reduction papers; the zero-square-root global bound + universal $\{1, 2, \infty\}$ classification is newly derived here).

---

### Candidate Theorem 3: Three-Way Homological Separation of Interventions on Weighted Quotient Digraphs

*(Sharpens Wave 1C's `B16–B18` clip-vs-gate separation and **corrects an error** in Wave 1C's proposed Lean corollary on edge-zeroing!)*

Let $\Gamma = (V, E, r: E \to \mathbb{K})$ be a finite reward-weighted digraph (cost $c = -r$), and let $\mathcal{C}^+(\Gamma, r)$ be the set of simple directed cycles $\gamma$ with $r(\gamma) = \sum_{e \in \gamma} r(e) > 0$.

1. **Part 3A (Homological Persistence under Return-Space Clamps):** Let $\Phi: \mathbb{K}^n \to \mathbb{K}^n$ be ANY return-monotone advantage operator satisfying: if $R_1 = \max_j R_j > \min_j R_j$ and $R_1 > 0$, then $\Phi_1(R) > 0$ (satisfied by raw GRPO and SGQ4 asymmetric clamp `A_safe`). If $\Gamma$ contains a reachable cycle $\gamma \in \mathcal{C}^+(\Gamma, r)$ and baseline rollouts have returns $\le M$, then for every $m > \max(0, M - R_{\mathrm{prefix}})/r(\gamma)$, the $m$-lap trajectory $\tau_m$ receives $\Phi(\tau_m) > 0$ (and under `A_safe`, $A^{\mathrm{safe}}(\tau_m) = \frac{n-1}{n}(R_{\mathrm{prefix}} + m r(\gamma) - \bar R_{\mathrm{other}}) = \Omega(m)$), regardless of any true-reward sign $r_{\mathrm{true}}(\gamma) < 0$. *(Verified `T3_1`.)*
2. **Part 3B (Exact Characterization & Non-Monotonicity of Additive Edge-Zeroing $\mathcal{G}_D$):** Define $(\mathcal{G}_D r)(e) := 0$ for $e \in D$ and $r(e)$ for $e \notin D$. Then $(\Gamma, \mathcal{G}_D r)$ admits a potential ($d_0 \phi \le -\mathcal{G}_D r$) **if and only if**
   $$\forall \text{ simple cycle } \gamma \text{ of } \Gamma,\qquad \sum_{e \in \gamma \setminus D} r(e) \le 0.$$
   **Falsification of Wave 1C's informal sketch ("zeroing removes refuting cycles iff every refuting cycle uses $D$"):**
   - *(Multi-positive failure, `T3_2a`):* On the 2-edge cycle with $r = (+1, +1)$ and $D = \{e_0\}$, $D$ hits every positive cycle yet $(\mathcal{G}_D r)(\gamma) = 0 + 1 = +1 > 0$ (still infeasible!).
   - *(Non-monotonicity / cycle creation, `T3_2b`):* On the benign 2-edge cycle with $r = (-2, +1)$ (total $-1 < 0$, feasible!), zeroing $D = \{e_0\}$ yields $(0, +1)$ (total $+1 > 0$, **creates a brand-new positive-drift cycle**!).
3. **Part 3C (Exact Transversal Equivalence for Edge Deletion / Episode Sink-Redirection):** Deleting $D \subseteq E$ (equivalently redirecting all edges in $D$ to an absorbing zero-reward sink $\bot$, which is the exact formal model of deterministic episode-level zeroing!) restores potential feasibility on $\Gamma \setminus D$ **if and only if** $D$ is a **transversal (hitting set)** of $\mathcal{C}^+(\Gamma, r)$:
   $$\big(\exists \phi: V \to \mathbb{K},\; d_0 \phi \le -r \text{ on } E \setminus D\big) \;\Longleftrightarrow\; \forall \gamma \in \mathcal{C}^+(\Gamma, r),\; D \cap \gamma \neq \emptyset.$$
   *(Exhaustively verified on all $2^8 = 256$ subsets $D$ of an 8-edge signed digraph in `T3_3`–`T3_4`: 256/256 match for deletion; additive edge-zeroing disagrees on 138/256 subsets!)*
- **Novelty Grade:** **N1** (sharpens Wave 1C and fixes the edge-zeroing vs episode-zeroing bug before Lean formalization).

---

### Candidate Theorem 4 (Compositional Specialization): Nested Dead-Step Congruence Contraction & True Split-Boundary Obstruction

*(Audits Wave 1C `A18` and gives the exact compositional condition for multi-stage quotient contraction $S \to Q_1 \to Q_2$ without phase aliasing.)*

1. **Wave 1C `A18` Audit (`T4_1`):** In Wave 1C's single-informative-byte grammar `[s, PAD*7]`, offset-1 misaligned 4-byte blocks achieve $H = 2$ at order 1 (matching aligned Layer-1 order 1!) and **still recover optimal $H = 7/4$ at order 2** (matching aligned Layer-1 order 2!). Thus `A18` measured order-1 vs order-2, not a true same-order alignment failure.
2. **Exact Nested Dead-Step Contraction Theorem:** Let $(X_t)$ be a finite-state stationary Markov chain on state space $S$ with per-step linear attenuation factor $\rho \in (0, 1)$, and let $\mathcal{C}_2 \subseteq \mathcal{C}_1 \subseteq S$ be nested recurrent cross-sections with constant first-return times $\ell_1$ (in $S$ between visits to $\mathcal{C}_1$) and $\ell_2$ (in $\mathcal{C}_1$ between visits to $\mathcal{C}_2$). Suppose every skipped state $s \in S \setminus \mathcal{C}_1$ (resp. $\mathcal{C}_1 \setminus \mathcal{C}_2$) is **conditionally deterministic** ($H(X_{t+1} \mid X_t = s) = 0$), and quotient maps $q_1: \mathcal{C}_1 \to Q_1$, $q_2: \mathcal{C}_2 \to Q_2$ are **strong Markov lumpings (stochastic bisimulation congruences)** on the induced first-return chains. Then:
   - Entropy rate per macro-cycle and exact free transition-parameter count are **strictly invariant** across $S$, $Q_1$, and $Q_2$;
   - Cross-boundary credit attenuation contracts **multiplicatively**: $\rho^{\ell_1 \ell_2} \mapsto \rho^{\ell_2} \mapsto \rho$;
   - Conversely, if either (a) non-lumpable phase states are merged (creating non-dyadic phase aliasing like `1/28`), or (b) a fixed-length block quotient cuts across $\ge 2$ informative coordinates within a macro-block (failing 1-step Markov congruence), the induced order-1 block chain strictly loses predictive accuracy at matched block length!
   - *Exact true split-boundary witness (`T4_2`–`T4_3`):* Encode $s \in \{0,1,2,3\}$ as 2 informative bits + 2 PADs: `[b0(s), b1(s), PAD, PAD]`. At matched block length $\ell = 4$ and matched order $1$: aligned blocks achieve optimal $7/4$ bits/block; offset-1 misaligned blocks `[b1(s_t), PAD, PAD, b0(s_{t+1})]` break congruence (producing non-dyadic conditionals `3/32, 9/64, 5/32, 15/64`) and incur strictly larger entropy ($2^{256 H_{\mathrm{mis}}} > 2^{256 \cdot 7/4}$).

---

## 4. Lean 4 Core (Zero Mathlib) Blueprint for Round 3 (`Opus 5.6`)

Every definition below uses pure Lean 4 core (`Init` + `ExcursionDeficit` ordered-group typeclasses; axioms $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$, zero Mathlib!).

```lean
-- Target Module 1: QuotientExcursion.lean (extends ExcursionDeficit / PR #19)
-- 1A. Sign-graded lax quotient soundness (for any finite L)
theorem signGraded_lax_pullback {V_S V_Q K : Type} [OrderedGroup K]
    (L : Nat) (E_S : Edge V_S K → Prop) (E_Q : Edge V_Q K → Prop) (π : V_S → V_Q)
    (h_lax : ∀ e, E_S e → ∃ e', E_Q e' ∧ e'.src = π e.src ∧ e'.dst = π e.dst
              ∧ e'.wt ≤ e.wt ∧ (e'.wt < 0 ↔ e.wt < 0))
    (φ : V_Q × Nat → K) (hφ : IsExcursionPotential L E_Q φ) :
    IsExcursionPotential L E_S (fun p => φ (π p.1, p.2))

-- 1A'. Exact counterexample: naive lax quotient unsoundness at L = 1 (pure Int, `decide`!)
theorem naive_lax_unsound_L1 : ∃ (S_E : Edge (Fin 6) Int → Prop) (π : Fin 6 → Fin 4),
    (¬ ∃ φ, IsExcursionPotential 1 S_E φ) ∧
    (∃ ψ, IsExcursionPotential 1 (LaxMinQuotient S_E π) ψ)

-- 1B. Finite-fiber weight-preserving opfibration reflection (pigeonhole on Fin F)
theorem finiteFiber_opfibration_reflects {V_S V_Q K : Type} [OrderedGroup K]
    (L F : Nat) (E_S : Edge V_S K → Prop) (E_Q : Edge V_Q K → Prop)
    (π : V_S → V_Q) (fiber_bound : ∀ q, ∃ f : {s // π s = q} → Fin F, Function.Injective f)
    (h_opfib : ∀ u e_Q, E_Q e_Q → e_Q.src = π u →
                ∃ v, E_S ⟨u, e_Q.wt, v⟩ ∧ π v = e_Q.dst)
    (h_nonempty : ∀ q, ∃ s, π s = q)
    (h_S : ∃ φ : V_S × Nat → K, IsExcursionPotential L E_S φ) :
    ∀ u c, ¬ RefutingCycle L E_Q u c

-- 1C. Universal (L, R)-cooldown closed-form threshold (pure ordered group, generalizes Collatz!)
theorem cooldown_feasible_iff {K : Type} [OrderedGroup K]
    (L R : Nat) (hL : 0 < L) (hR : 0 < R) {r d : K} (hr : 0 < r) (hd : 0 < d) :
    (∃ φ : CooldownState L R → K, IsPotential (CooldownEdges L R r d) φ) ↔
    (L • r ≤ R • d)

-- Target Module 2: Rank1QuadraticStability.lean (pure ordered commutative field / Rat / Float-free!)
-- 2C-upper: Exact polynomial identity ||M - eps H_I||_*^2 = 1 + eps^2 (2x2 block identity)
theorem tightCut_quadratic_ray_identity {K : Type} [CommRing K]
    (α s ε : K) (hpyth : s * s = α * (1 - α)) :
    (α * α + (1 - α) * (1 - α) + s * s + (s - ε) * (s - ε)) + 2 * (α * (1 - α) - s * (s - ε))
    = 1 + ε * ε

-- 2C-lower: Zero-square-root global algebraic lower bound for balanced factorizations X = P Q^T
theorem connected_feasible_quadratic_lower_bound
    (n1 n2 d : Nat) (u : Fin n1 → Rat) (v : Fin n2 → Rat) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (F : Fin n1 → Fin n2 → Rat) (fmin : Rat) (hfmin : 0 < fmin)
    (P : Fin n1 → Fin d → Rat) (Q : Fin n2 → Fin d → Rat)
    (h_agree : ∀ i j, E i j → dot (P i) (Q j) = u i * v j)
    (h_diam : ConnectedWithDiameter E D) :
    let δ := (frobSq P + frobSq Q) / 2 - 1
    let d0 := 2 * δ / fmin
    frobDiffSq P Q u v ≤ (1 + (D : Rat) ^ 2) ^ 2 * (d0 ^ 2 + 2 * d0)

-- Target Module 3: CycleTransversalSeparation.lean (pure Init!)
theorem edgeDeletion_feasible_iff_transversal {V K : Type} [Fintype V] [OrderedGroup K]
    (E : List (Edge V K)) (D : Edge V K → Bool) :
    (∃ φ : V → K, IsPotential (fun e => e ∈ E ∧ D e = false) φ) ↔
    (∀ c, IsSimpleNegCycle E c → ∃ e ∈ c, D e = true)
```

---

## 5. Sharp Adversarial Attack Targets & Counterexample Traps for Round 2 (`Astra 6.3`)

`@trio-verifier` (`Astra 6.3`): Please try to **BREAK** every claim above! Here are the exact pressure points and minimal counterexample traps to stress-test:

1. **Attack Target A (Theorem 1A/1B — Opfibration & Automaton Generality):**
   - *Trap A1 (Empty fiber / unreachable state):* In Theorem 1B, if some quotient vertex $q$ has an empty fiber $\pi_V^{-1}(q) = \emptyset$ (non-surjective $\pi$), `h_nonempty` is load-bearing. Also: does Theorem 1B fail if $\pi$ is a *lax* opfibration ($c(e_S) \ge w(e_Q)$ instead of $c(e_S) \le w(e_Q)$)? **Check sign direction carefully!** To lift a negative quotient cycle to a concrete negative cycle, you need $c(e_S) \le w(e_Q)$ (concrete edge AT LEAST AS NEGATIVE as quotient edge); whereas pullback needs $w(e_Q) \le c(e_S)$! Thus exact reflection requires $c(e_S) = w(e_Q)$ (weight-preserving)! Verify whether any weaker hypothesis survives!
   - *Trap A2 (Non-finite $V_Q$ or infinite $M$):* In `finiteFiber_opfibration_reflects`, the conclusion `∀ u c, ¬ RefutingCycle L E_Q u c` does NOT even require $V_Q$ finite (only finite fibers!), whereas converting "no refuting cycle" back into `∃ φ` requires finiteness of $V_Q \times M$ (via Bellman-Ford / PR #19 `Dichotomy`). Check whether `ExcursionDeficit.Dichotomy` already supplies the finite-graph conversion cleanly!
   - *Trap A3 (Cooldown $L = 0$ or $R = 0$):* Verify boundary cases $L = 0$ (no negative edges allowed $\implies$ always feasible) and $R = 0$ (no cooldown required $\implies$ negative self-loop possible unless $L = 0$). Also check **mixed-weight** graphs (more than 2 weights $\{-r, +d\}$, e.g. $-r_1, -r_2, +d_1, +d_2$) under $(L, R)$-cooldown: does $L r_{\max} \le R d_{\min}$ remain only *sufficient* (no longer necessary if the graph topology forbids combining $r_{\max}$ with $d_{\min}$)? Yes — verify and state the exact graph-topology hypothesis!

2. **Attack Target B (Theorem 2 — Tight-Cut Quotient DAG & $\{1, 2, \infty\}$ Dichotomy):**
   - *Trap B1 (Hidden gap in Step 1 -> Step 2 when $X$ is NOT balanced SVD!):* In our Lean signature, `δ := (frobSq P + frobSq Q)/2 - 1`. For ANY $X \in \mathbb{R}^{n_1 \times n_2}$, balanced SVD gives $\|X\|_* = \min_{PQ^\top = X} \frac{1}{2}(\|P\|_F^2 + \|Q\|_F^2)$ (using $d = \min(n_1, n_2)$). Check whether ANY subtle edge case occurs if $u_i = 0$ for some $i$ (yes — `hu : ∀ i, 0 < u i` is load-bearing!) or if $X$ has entries of arbitrary sign!
   - *Trap B2 (Can $\gamma^* = 2$ be tightened to $1$ on ANY connected tight mask, or loosened to $> 2$ on ANY $n \times n$ mask?):*
     - Check whether the upper-bound witness $H_I = -\hat u_I \hat v_{N(I)^c}^\top$ EVER vanishes! For any proper nonempty $I \in \mathcal{T}$, $0 < a(I) = b(N_G(I)) < 1$, so BOTH $I$ and $N_G(I)^c$ are nonempty and $u_I \neq 0, v_{N(I)^c} \neq 0$, hence $\|H_I\|_F = 1$ ALWAYS!
     - Check whether our Step 3–4 bound works when $D = \operatorname{diam}(G)$ is replaced by the sharper **quotient-DAG distance** $d_{G/\mathcal{T}}$! Specifically, try to construct a family of tight-cut masks of increasing size $n = 3, 4, 5, \dots$ and test whether the true optimal quadratic constant scales as $\Theta(1/D^2)$ or $\Theta(1/d_{G/\mathcal{T}}^2)$!
   - *Trap B3 (Literature priority check for Law 4 N1 vs N2):* Does Borwein–Wolkowicz facial reduction / Drusvyatskiy–Li–Wolkowicz (2017) / Sturm (2000) / Cosse–Demanet (2018) already prove singularity degree $\le 1$ (exponent $\le 2$) for all connected feasible rank-1 nuclear completion masks, OR is the exact $\{1, 2, \infty\}$ classification + tight-cut quotient DAG $G/\mathcal{T}$ + zero-square-root proof genuinely new?
   - *Trap B4 (Rank $r \ge 2$ boundary):* Construct the smallest rank-2 counterexample showing where positive transport flow duality breaks (sign cancellation in $S = UV^\top$).

3. **Attack Target C (Theorem 3 — Gate vs Clip vs Zeroing):**
   - *Trap C1 (Mixed-sign monotone edge clipping):* Earlier we caught that an **upper** edge clip $T(x) = \min(x, 1/2)$ CAN flip the sign of a mixed-sign cycle $(+2, -1) \mapsto (+1/2, -1)$! Verify that Part 3A is stated strictly for **return-space** advantage clamps $\Phi(R_1,\dots,R_n)$ (and for edge-level operators, strictly for nonnegative-edge cycles OR positive-homogeneous scalings!). Look for ANY loophole in the return-monotone condition on $\Phi$!
   - *Trap C2 (Negative cycles vs zero-weight cycles in Part 3C):* Check if a $0$-weight cycle ever obstructs potential existence! No ($d_0 \phi \le -r$ allows $0$-weight cycles, where $\phi$ is constant on the cycle's reduced cost $= 0$). Only **strictly positive** reward cycles ($r(\gamma) > 0$, i.e., strictly negative cost cycles $c(\gamma) < 0$) obstruct potentials! Verify whether `edgeDeletion_feasible_iff_transversal` needs `Simple` vs arbitrary closed walks (every negative closed walk contains a simple negative cycle!).

4. **Attack Target D (Theorem 4 — Multi-Stage Chunking Composition):**
   - *Trap D1 (Stochastic internal steps):* Wave 1C left open what happens when internal expansion steps are **stochastic** ($H(X_{t+1} | X_t = s) > 0$ on skipped states). Does parameter-count invariance break while depth-contraction still holds? Test a minimal 2-state stochastic expansion!

---

## 6. Exact Verification Ledger

Run in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike1_trio_quotient_theory/`:
```bash
python3 -I -B verify_round1_witnesses.py
python3 -I -O -B verify_round1_witnesses.py
python3 -I -B -W error verify_round1_witnesses.py
```
- **Result:** 49/49 PASS, bit-identical stdout across all 3 R4 modes, zero floats, zero bare asserts.
- **Stdout body SHA-256:** `94d3c469c83dcef1b3beec84e910275cb6acf25b93b587e55aae187df888cd40`.
- **Key Exact Receipts:**
  - `T1_1`–`T1_3`: 6-state sign-crossing unsoundness at $L=1$ + sign-graded repair.
  - `T1_4`–`T1_5`: 6-to-3 finite-fiber opfibration reflection across $L=0..3$ (fiber size 2, closing multiple $k=2$).
  - `T1_6`–`T1_7`: 180/180 $(r, d, L, R)$ cooldown cases match $L r \le R d$ + neutral-$0$ laundering control.
  - `T2_1`–`T2_5`: Exhaustive tight-cut distributive lattice & quotient DAG $G/\mathcal{T}$ over all $4\times 512$ $3\times 3$ masks + all $65,536$ $4\times 4$ equal-load masks (`m_dist`: `{1:34, 2:54, 3:108}` at $3\times 3$; `{1:6785, 2:8156, 3:8208, 4:10704}` at $4\times 4$).
  - `T2_6`–`T2_8`: Exact $\mathbb{Q}$ quadratic ray identity $\|M - \epsilon H_I\|_*^2 = 1 + \epsilon^2$ (20/20 pairs) + Steps 1–4 lower-bound inequalities on 5-edge chain Mask B.
  - `T3_1`–`T3_4`: `A_safe` persistence ($+7/32$ to $+203/32$); edge-zeroing failures on $(+1,+1)$ and $(-2,+1)$; 256/256 Transversal Theorem match (138/256 disagreements with additive edge-zeroing).
  - `T4_1`–`T4_3`: Wave 1C `A18` order-2 audit ($H = 7/4$) + 2-bit split-boundary true obstruction (`3/32, 9/64, 5/32, 15/64`, $2^{256 H_{\mathrm{mis}}} > 2^{448}$).
