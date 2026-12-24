# Full Paper Excavation Dossier — `arXiv:2612.21477v1` (Zero-Skim K-11 Audit)

**Portal:** `https://www.alphaxiv.org/abs/2612.21477` / `https://arxiv.org/abs/2612.21477`  
**Local Primary Sources (`T^0`):**
- LaTeX source: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/src/main.tex` (`1,260` lines, `120,555` bytes)
- Bibliography: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/src/main.bib` (`494` lines, `49` entries, `49/49` cited)
- Build manifest: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/src/00README.json` (TeXLive 2025 `pdflatex`)
- Compiled PDF: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/paper.pdf` (`35` pages, `456 KB`, cross-checked 1-to-1 against `main.tex`)
- Turn-0 Interposition JSONs: `interpose_raw.json`, `interpose_stageB.json`

---

## 1. Exact Metadata & 100% Zero-Skim (`K-11`) Section Coverage Checklist

| Field | Value |
|---|---|
| **Title** | *A motivated explanation of the negative solution to the invariant subspace problem* |
| **Author** | Terence Tao (`tao@math.ucla.edu`; arXiv listing: Terence C. Tao, UCLA) |
| **Submission Date** | Mon, 14 Dec 2026 04:41:28 UTC (`arXiv:2612.21477v1`) |
| **arXiv Subjects / MSC** | `math.FA` (Functional Analysis); MSC `47A15`, `47A16`, `00A35` |
| **Length & Structure** | **35 pages**, **15 sections**, **4 subsections** (§1.1–§1.4), **0 appendices**, **2 TikZ figures**, **49 references** (`49/49` cited) |
| **Formal Environments** | **4 Theorems**, **4 Lemmas**, **1 Proposition**, **2 Corollaries**, **8 Definitions**, **1 Problem**, **6 Examples**, **12 Remarks** |
| **Pedagogical Signposts** | **30** green forward choices (`\goodbf`), **16** red dead-end/superseded choices (`\badbf`) |
| **Funding / Disclosures** | NSF DMS-2347850, Laude Institute, DARPA `expMath` program; AI disclosure (§1.3): Claude Code assisted with literature survey, historical remarks, and TikZ diagrams, all verified by Tao |
| **Companion Links** | Original AI proof: `claude2026counterexample` (`Hexagon 2612.00240v1`, `github.com/anthropics/formal-math/tree/main/isp-hilbert-spaces`); Grant Sanderson Sept 2026 blog post (`terrytao.wordpress.com/2026/09/18/...`); Tao YouTube reading (`youtube.com/watch?v=uMrZxpr8gWE`) |
| **Novelty / Scope Tag (Law 4)** | **Paper itself:** `N0/N1` expository reconstruction + **2 genuine technical simplifications** over `claude2026counterexample` (Cayley–Hamilton over $\C[T]$; Taylor truncation of $\exp(\sum_{1\le j<d/2} z^{2j}/j)$ as $\mu\to\infty$ limit of $g^\mu$). **Our exact-$\mathbb{Q}[i]$ & Fejér–Riesz Gram-SOS unlocks in §5:** `N1` exact-oracle verified (`exact` $\mathbb{Q}/\mathbb{Q}[i]$ Python; prior-art check vs Dec-2026 papers noted). |

### Section-by-Section Coverage Verification (`100%` of `main.tex` L1–L1260 + `main.bib` L1–L494)

| Section | Title | `main.tex` Lines | Key Environments / Content Verified | Status |
|---|---|---:|---|---|
| Preamble & Abstract | AMS `amsart`, macros, abstract | L1–L89 | `\goodbf`/`\badbf`, `\Reach`, `\eps`, author macros | **100% READ** |
| **§1** | Introduction (§1.1 Previous work, §1.2 Format, §1.3 AI Disclosure, §1.4 Acknowledgments) | L90–L137 | `Thm 1.1` (`main-thm`), Remark (real Hilbert spaces `Badea2026b`), 9 Dec-2026 follow-up papers, OpenAI Sept-2026 precursor | **100% READ** |
| **§2** | A fork in the road: believe in a positive or negative solution? | L138–L155 | Why counterexample must be far from normal, far from compact, $\infty$-dim limit of finite-dim near-counterexamples | **100% READ** |
| **§3** | A fork in the road: do we normalize the Hilbert space? | L156–L161 | Keep $H$ abstract; space emerges dynamically as inductive limit / incomplete infinite tensor product | **100% READ** |
| **§4** | A fork in the road: focus on subspaces, or on reach between vectors? | L162–L184 | `Def 4.1` (`reach-def`), `Thm 4.2` (`reach-thm`) | **100% READ** |
| **§5** | A fork in the road: direct or limiting constructions? | L185–L236 | `Def 5.1` (`quant-reach-def`, red/superseded), `Thm 5.2` (`reach-quant-thm`), duality Remark, Remark `reach-lit` (dual algebras $Q_T$, Brown, Lomonosov 1991, **Tao's explicit tridiagonal open problem `Tao2013` §3.8.3**) | **100% READ** |
| **§6** | A fork in the road: soft or hard analysis? | L237–L260 | Qualitative compactness with rapidly decaying $\eps_1 > \eps_2 > \dots > 0$, absorbing $O_{\eps_{<n}}(\eps_n)$ | **100% READ** |
| **§7** | Exploring the continuity properties of reach | L261–L329 | Lipschitz in $v,w$; minimal-poly coefficient compactness; `Lem 7.1` (`lsc`), Remark `reach-perturb` (failure of USC is a feature), Remark on finite-dim minimal polynomials | **100% READ** |
| **§8** | A fork in the road: what kind of finite-dimensional shifts to use? | L330–L417 | `Ex 1` (Diagonal), `Ex 2` (`shift-right`), `Def 8.1` (Block), `Ex 3` (`right`), `Def 8.2` (`left-right`, red), `Ex 4` (`pair`), `Lem 8.3` (`block-reach`), `Cor 8.4` (`cor-reach`), Remark `block-lit` (unicellular operators) | **100% READ** |
| **§9** | A fork in the road: what kind of limits to use? | L418–L517 | `Ex 5` ($\ell^2(\mathbb{N})$), inductive limit $H_n \hookrightarrow H_{n+1}$, ampliation $\phi_n(S)=S\otimes 1$, Remark `limit-lit` (**quasidiagonality**, UHF $C^*$-algebra, incomplete infinite tensor product vs hyperfinite $\mathrm{II}_1$ factor), `Prop 9.1` (`llb`) | **100% READ** |
| **§10** | A fork in the road: what embeddings to use? | L518–L639 | Endpoint-diagonal $\iota_{n-1}(x)=(\frac{x}{\sqrt2},0,\dots,0,\frac{x}{\sqrt2})$, left-inverses $V_n^\pm$, **Fig 1 & Fig 2** (TikZ), Remark `embed-lit` | **100% READ** |
| **§11** | A fork in the road: how to connect small shifts with large shifts? (`\label{ninth-sec}`) | L640–L745 | Two-scale bottleneck, `Def 11.1` ($(A,\delta)$-random map), $TT^*$ equivalence, reach transfer inequality, `Lem 11.2` (`compose`) forcing $A=1$ | **100% READ** |
| **§12** | A fork in the road: choose the random maps between adjacent blocks | L746–L825 | Rejection of $\iota_n^*$ and deterministic $V^\pm$; 50/50 random $S \in \{V_{n+1}^-, V_{n+1}^+\}$ achieving $A=1$, fixed point $S\iota_n=\mathrm{id}$, block-diagonal target $\operatorname{diag}(p_-(T_n),0,\dots,0,p_+(T_n))$ | **100% READ** |
| **§13** | A toy extension problem (`\label{eleventh}`) | L826–L1008 | `Prob 13.1` (`toy`), ansatz $X=T\otimes 1$, $S=X+\eps' R$, $S^d=\eps' Y$, triangular basis $X^i Y^j e'$, failure of $Y\approx\operatorname{diag}(-1,\dots,+1)$, discovery of $Y\approx\operatorname{diag}(-T,\dots,+T)$ & quadratic ideal $z^2\C[z]$ | **100% READ** |
| **§14** | Modifying the theory of reach | L1009–L1111 | `Def 14.1` (`mod-quant-reach-def` $\Reach_2$), `Thm 14.2` (`mod-reach-suffices`), `Def 14.3` (`strong-left-right`), `Ex 6`, `Cor 14.4` (`mod-cor-reach`), `Def 14.5` (modified $(A,\delta)$-random map), Chebyshev fiber concentration, `Lem 14.6` (`keystep`) | **100% READ** |
| **§15** | Solving the modified toy problem | L1112–L1260 | Lower-bidiagonal $Y(v\otimes e_i)=u_i Tv\otimes e_i+\eps v\otimes e_{i+1}$, $D\ge 2d+1$, Cayley–Hamilton over $\C[T]$, $\prod(1-u_j z)=1+O(z^d)$, $\exp(p(z))$ truncation, **Final Remark comparing 4 constructions** (Claude, Tao, Badea/Nayak, Tradacete) | **100% READ** |
| Bibliography | `main.bib` (`amsplain`) | L1–L494 | All `49/49` bibliographic entries verified | **100% READ** |

*(Note: Two internal TeX labels `\label{ninth-sec}` on §11 and `\label{eleventh}` on §13 reflect an earlier 13-section drafting order before two sections were split out.)*

---

## 2. Complete Section-by-Section Technical Breakdown (§1–§15)

### §1 Introduction (L90–L137)
- **Setting:** Complex separable Hilbert spaces $H$, bounded operators $B(H)$ with operator norm $\|\cdot\|$. A **shift** is any pair $(H,T)$ with $T \in B(H)$.
- **Theorem 1.1 (`main-thm`, citing `claude2026counterexample`):** *There exists a shift $(H,T)$ (of dimension larger than one) which has no non-trivial closed invariant subspaces $M$ (so that $M \neq \{0\}, H$).*
- **Remark (Real Hilbert spaces):** $\dim H > 1$ excludes trivialities; over $\mathbb{R}$, $2\times 2$ rotations are trivial finite-dim counterexamples, while `Badea2026b` (`arXiv:2612.11974`) adapts the construction to infinite-dimensional real Hilbert spaces via conjugate-pair grouping.
- **§1.1 Previous Work & Complete Dec-2026 Landscape:**
  - Classical milestones: von Neumann (1930s, compact operators, unpublished), Aronszajn–Smith (1954, compact on Banach spaces), Bernstein–Robinson (1966, polynomially compact via nonstandard analysis) & Halmos (1966), Lomonosov (1973, commuting with nonzero compact), Scott Brown (1978, subnormal) & Brown–Chevreau–Pearcy (1988, contractions with dominating spectrum), Argyros–Haydon (2011, Banach spaces where every operator is scalar + compact).
  - Banach-space counterexamples: Enflo (1976/1987), Beauzamy (1985), Read (1984/1985/1988 on $\ell^1$, $c_0$, reflexive spaces), Atzmon (1983, Fréchet spaces), Grivaux–Roginskaya (2008/2013/2014).
  - 2023 incompatible claims: Enflo (`2305.15442`, negative) vs Neville (`2308.01930`, positive).
  - **AI-generated breakthrough lineage:**
    1. **OpenAI (27 Sept 2026, `openai/math` #293, analyzed in Xie `arXiv:2610.17090` §9.4.3):** Constructed a nonzero norm-quasinilpotent operator on Hilbert space with no nontrivial closed *hyperinvariant* subspace and a proper strongly closed transitive commutant (plus a hyperfinite $\mathrm{II}_1$ factor version).
    2. **Claude / Anthropic (Dec 2026, `Hexagon 2612.00240v1`, `anthropics/formal-math/isp-hilbert-spaces`):** 5-page negative solution to the Hilbert-space ISP, formally verified in Lean 4 + Mathlib + Comparator.
    3. **Nine rapid Dec-2026 follow-up papers cited by Tao:**
       - `Badea2026a` (`Hexagon 2612.00458v1`): coupled-block exposition + degree-by-degree root cancellation.
       - `Badea2026b` (`arXiv:2612.11974`): quasinilpotent & quasidiagonal counterexamples on real and complex Hilbert spaces.
       - `Nayak2026a` (`Hexagon 2612.00541v2`): cyclic nilpotents to transitive operator; degree-by-degree root cancellation (Appendix A).
       - `Nayak2026b` (`Hexagon 2612.01030v3`): quasinilpotent operators without nontrivial relative invariant subspaces in hyperfinite factors.
       - `Sendall2026` (`Hexagon 2612.00726v1`): finite cyclic gradings of transitive quasinilpotent operators & radical Banach algebras.
       - `Tomar2026` (`Hexagon 2612.01490v1`): finite attainable invariant-subspace lattices after the counterexample.
       - `BadeaCalderaroNoorVianaReis2026` (`arXiv:2612.15738`): invariant convex sets; establishes that super-quasinilpotent decay $\liminf_{d\to\infty} d^2 \|Q^d\|^{1/d} = 0$ yields counterexamples with no nontrivial closed invariant convex sets.
       - `Chan2026` (`arXiv:2612.12238`): quasinilpotent generators without nontrivial invariant projections in hyperfinite factors of types $\mathrm{II}_\infty$ and $\mathrm{III}$.
       - `Tradacete2026` (`Hexagon 2612.00658v1`): positive operator on $L^2[0,1]$ without nontrivial closed invariant subspaces via companion coupling $B_\eta$.
- **§1.2 Format:** Motivated explanation inspired by Grant Sanderson's Sept 2026 guest post; green boldface (`\goodbf`, 30 occurrences) marks surviving choices, red boldface (`\badbf`, 16 occurrences) marks plausible choices that later hit obstructions and get repaired.

### §2–§4 Orientation & Reachability Formulation (L138–L184)
- **§2 (Positive vs Negative):** Commit to negative (`\goodbf`). A counterexample must be far from normal (spectral theorem), far from compact (Lomonosov), infinite-dimensional, yet constructible as a limit of finite-dimensional near-counterexamples.
- **§3 (Normalize $H$?):** Do NOT fix $H = \ell^2(\mathbb{N})$ or $L^2([0,1])$ upfront (`\goodbf`); let $H$ emerge canonically as an inductive limit of tensor products.
- **§4 (Subspaces vs Reach):**
  - **Definition 4.1 (`reach-def`):** $v \in H$ *reaches* $w \in H$ under $(H,T)$ iff $\exists p \in \C[z]$ with $\langle p(T)v, w \rangle \neq 0$.
  - **Theorem 4.2 (`reach-thm`):** Equivalent to `Thm 1.1`: $\exists (H,T)$ ($\dim H > 1$) such that every nonzero $v \in H$ reaches every nonzero $w \in H$. (Proof: $M = \overline{\{p(T)v\}}$ is nontrivial iff $M^\perp \ni w \neq 0$.)

### §5 Quantitative Reach & Tao's Open Problem (L185–L236)
- **Direct vs Limiting:** Reject direct algebraic formula (`\badbf`) and arbitrary normalization (`\badbf`); choose operator-norm normalization (`\goodbf`, though later restricted to $z^2\C[z]$ in §14, hence marked `\badbf` in Remark at L213):
- **Definition 5.1 (`quant-reach-def`):**
  $$\Reach(H,T,v,w) \coloneqq \sup \{ |\langle p(T)v, w \rangle| : p \in \C[z],\ \|p(T)\| \leq 1 \}.$$
- **Theorem 5.2 (`reach-quant-thm`):** $\exists (H,T)$ ($\dim H > 1$) with $\Reach(H,T,v,w) > 0$ for all unit vectors $v,w \in H$.
- **Duality Remark (L227–L230):**
  $$\Reach(H,T,v,w) = \Reach(H,T^*,w,v).$$
- **Remark `reach-lit` (L232–L235) — Literature & EXPLICIT OPEN PROBLEM:**
  - Connects $\Reach(H,T,v,w) \leq \|[v \otimes w]\|_{Q_T}$ to Brown's dual algebra technique ($\mathcal{A}_T$, predual $Q_T$) and Lomonosov's 1991 extension of Burnside's theorem: every shift with $\dim H > 1$ has nonzero $v,w$ with $|\langle p(T)v,w\rangle| \leq \|p(T)\|_e$ (essential norm), forcing witnessing polynomials $p(T)$ to stay far from compact operators (explaining why Grivaux–Roginskaya 2008 operators with $\sup_n \|T^n\|_e < \infty$ had invariant subspaces in 2013).
  - **EXPLICIT OPEN PROBLEM (`Tao2013` §3.8.3):** By `Thm 1.1`, Tao's general finitary formulation of the ISP fails. **HOWEVER**, the simpler special cases in `Tao2013` §3.8.3 restrict to **contractions that are tridiagonal with respect to the standard basis of $\ell^2(\mathbb{N})$** (bandwidth-1, rank-$\le 2$ commutator $[T,P_N]$). Refuting them requires a counterexample unitarily equivalent to a tridiagonal contraction; refuting the weaker variant additionally requires a uniform lower bound on $\max_{0 \leq n \leq F(N)} |\langle T^n v, w \rangle|$ for unit vectors $v,w$ supported on the first $N$ coordinates (a degree/coefficient-normalized reach estimate, strictly stronger than operator-norm $\Reach$). **Both remain completely open.**

### §6–§7 Soft Compactness & Lower Semi-Continuity of Reach (L237–L329)
- **§6 (Soft vs Hard Analysis):** Choose soft qualitative compactness (`\goodbf`) with a rapidly decaying parameter sequence $\eps_1 > \eps_2 > \dots > 0$, allowing every stage-$n$ constant to depend arbitrarily on $\eps_{\le n}$ while $\eps_{n+1}$ is chosen small enough to kill $O_{\eps_{\le n}}(\eps_{n+1})$ errors.
- **§7 (Continuity of Reach):**
  - Lipschitz in vectors: $|\Reach(H,T,v,w) - \Reach(H,T,v',w')| \leq \|v-v'\|\|w\| + \|v'\|\|w-w'\|$.
  - If $(H,T)$ has a minimal polynomial of degree $d$ (in particular, any finite-dim $H$), then every $p(T)$ can be reduced modulo the minimal polynomial to $\deg p < d$; by finite-dimensional compactness of the unit ball $\{p(T): \|p(T)\|\le 1\}$, the coefficients satisfy $|a_j| \ll_T 1$, hence for $\|T' - T\| \le A$, $\|p(T') - p(T)\| \ll_{A,T} \|T' - T\|$.
  - **Lemma 7.1 (`lsc`, Lower semi-continuity):** If $(H,T)$ has a minimal polynomial and $\|T'-T\| \le A$, then
    $$\bigl(1 + O_{A,T}(\|T'-T\|)\bigr)\Reach(H,T',v,w) \geq \Reach(H,T,v,w) - O_{A,T}(\|T'-T\|\|v\|\|w\|).$$
  - **Remark `reach-perturb`:** Upper semi-continuity fails (e.g., $\begin{pmatrix}1 & 0 \\ \eps & 1\end{pmatrix}$ jumps from zero reach to positive reach at $\eps \neq 0$), and this failure is a **feature**, not a bug — small perturbations can create reach, never destroy existing reach at a finite-dim scale.

### §8 Finite-Dimensional Shifts, Blocks & Left/Right Pairs (L330–L417)
- **Example 1 (Diagonal):** $T = \operatorname{diag}(\lambda_1,\dots,\lambda_d)$ with distinct $\lambda_j$ has $\Reach = \sum_j |v_j||w_j|$ (orthogonal eigenvectors kill reach!).
- **Example 2 (`shift-right`):** Right shift on $\C^d$, $T(x_1,\dots,x_d) = (0,x_1,\dots,x_{d-1})$: invariant subspaces are totally ordered (nested chain), so $v$ reaches $w$ iff the first nonzero index of $v$ is $\le$ the last nonzero index of $w$. Choose nilpotent cyclic shifts (`\goodbf`).
- **Definition 8.1 (Block):** A triple $(H,T,e)$ where $\dim H = d \ge 1$, $T^d = 0$, and $e$ is cyclic ($e, Te, \dots, T^{d-1}e$ span $H$). *(Unicellular: lattice of invariant subspaces is a finite chain $\{0\} \subset \operatorname{span}(T^{d-1}e) \subset \dots \subset H$.)*
- **Definition 8.2 (`left-right`, marked `\badbf` — strengthened to `Def 14.3` later):** A *left/right pair* for block $(H,T,e)$ consists of bounded linear maps $V^- \colon H \to H_-$ and $V^+ \colon H \to H_+$ such that $\exists 0 \le j \le d-1$ with
  $$\ker(V^+)^\perp \subset \operatorname{span}(T^j e, \dots, T^{d-1}e) \subset \ker(V^-).$$
- **Lemma 8.3 (`block-reach`):** If $(V^-,V^+)$ is a left/right pair and $V^- v \neq 0$, $V^+ w \neq 0$, then $v$ reaches $w$ under $(H,T)$ (so $\Reach(H,T,v,w) > 0$).
- **Corollary 8.4 (`cor-reach`):** By compactness of $\{v,w : \|v\|,\|w\| \le 2,\ \|V^- v\|,\|V^+ w\| \ge \tfrac12\}$ and continuity of $\Reach$ in $(v,w)$, $\Reach(H,T,v,w) \gg_{H,T,V^-,V^+} 1$ uniformly on this set.
- **Remark `block-lit`:** Connects blocks to unicellular operators (Volterra integration operator, Donoghue shifts).

### §9 Inductive Limits, Ampliations, Quasidiagonality & Limiting Lower Bound (L418–L517)
- **Rejected limits (`\badbf`):** Weak operator limits (destroy polynomial control), finite-rank extension-by-zero limits (produce compact operators, killed by Lomonosov), first/last-slot isometric embeddings (collapse non-overlapping indices).
- **Chosen limit (`\goodbf`):** Inductive limit $H_1 \xhookrightarrow{\iota_1} H_2 \xhookrightarrow{\iota_2} \dots \to H$ where $H_{n+1} = H_n \otimes \C^{D_n} \cong H_n^{D_n}$, isometric diagonal embedding $\iota_n(x) = (c_1 x, \dots, c_{D_n} x)$ with $\sum_{i=1}^{D_n} |c_i|^2 = 1$, and **ampliation**
  $$\phi_n(S) \coloneqq S \otimes 1 = \operatorname{diag}(S, \dots, S) \in B(H_{n+1}),$$
  which is an isometric $C^*$-algebra homomorphism commuting with $\iota_n$: $\phi_n(S)\iota_n = \iota_n S$. Each $T_n \in B(H_n)$ extends uniquely to $\hat T_n \in B(H)$ with $\|\hat T_{n+1} - \hat T_n\| = \|T_{n+1} - \phi_n(T_n)\| \le \eps_{n+1}$, so $\hat T_n \to T$ in **operator norm**.
- **Remark `limit-lit` (L481–L502) — Operator-Algebraic Fingerprint:**
  - Because $\iota_n(H_n)$ is invariant under $\hat T_n$ (actually reducing!), the orthogonal projections $P_n$ onto $H_n \subset H$ satisfy $\|[T, P_n]\| = \|[T - \hat T_n, P_n]\| \le 2\|T - \hat T_n\| \to 0$. Hence **$T$ is quasidiagonal**!
  - $T$ lies in a **UHF $C^*$-algebra** $\varinjlim M_{d_n}(\C)$ acting irreducibly on the **incomplete infinite tensor product** $\bigotimes_n (\C^{D_n}, c^{(n)})$ (von Neumann 1939). Contrast with hyperfinite type $\mathrm{II}_1$ factor (where normalized trace prevents irreducibility on $L^2$, cf. Haagerup–Schultz, Tucci, Dykema–Haagerup DT operators, and Dec-2026 relative ISP results of Nayak `2612.01030` & Chan `2612.12238`).
- **Proposition 9.1 (`llb`, Limiting lower bound):** If $v_n, w_n \in H_n$ converge to $v, w \in H$ ($\|v\|,\|w\| < 2$) and $\|\hat T_{n+1} - \hat T_n\| \ll_{\eps_{\le n}} \eps_{n+1}$, then by iterating `Lem 7.1` across tails,
  $$\Reach(H, T, v, w) \geq \limsup_{n \to \infty} \Reach(H_n, T_n, v_n, w_n).$$

### §10 Endpoint-Diagonal Embeddings & Left-Inverse Projections (L518–L639)
- **Chosen embedding (`\goodbf`, Eq. `iota-embed`):** Put equal mass at the two endpoints of the block of $D_n$ copies:
  $$\iota_{n-1}(x) \coloneqq \left(\frac{x}{\sqrt{2}},\, 0,\, \dots,\, 0,\, \frac{x}{\sqrt{2}}\right) \in H_{n-1}^{D_n} = H_n.$$
- **Non-orthogonal left-inverse projections (`vnp-def`):**
  $$V_n^-(x_1, \dots, x_{D_n}) \coloneqq \sqrt{2}\, x_1, \qquad V_n^+(x_1, \dots, x_{D_n}) \coloneqq \sqrt{2}\, x_{D_n},$$
  satisfying $\|V_n^\pm\| = \sqrt{2}$ and the exact left-inverse identities $V_n^- \iota_{n-1} = V_n^+ \iota_{n-1} = \mathrm{id}_{H_{n-1}}$.
- **Figures 1 & 2 (TikZ):** Visualize how the first slot sits at the "left" (start) and the last slot sits at the "right" (end) of the expanded block $(H_n, T_n, e_n)$, making $(V_n^-, V_n^+)$ a left/right pair so `Cor 8.4` gives the scale-$n$ bound $\Reach(H_n, T_n, v_n, w_n) \gg_{\eps_{\le n}} 1$.
- **Critical Gap Identified:** Because the implied constant depends on $\eps_{\le n}$, taking $\limsup_{n\to\infty}$ does **not** give a positive limit! One must fix $n$ and propagate the scale-$n$ reach up to ALL $N \ge n$: $\Reach(H_N, T_N, v_N, w_N) \gg_{\eps_{\le n}} 1$ uniformly in $N \ge n$.

### §11–§12 Random Maps, $TT^*$ Duality & 50/50 Endpoint Selection (L640–L825)
- **§11 (`\label{ninth-sec}`):** Deterministic maps $S \colon H' \to H$ fail because $V_n^\pm$ have norm $\sqrt{2}$, so iterating $N-n$ times blows up $\|S\| = 2^{(N-n)/2}$ (`\badbf`).
- **Definition 11.1 (Random maps, `\goodbf`):** An **$(A,\delta)$-random map** from $(H',T')$ to $(H,T)$ is a random bounded linear map $S \colon H' \to H$ taking finitely many values $S_1,\dots,S_M$ such that:
  1. **Parseval / $TT^*$ energy bound (`ess`):**
     $$\bigl\|\E S^* S\bigr\| \leq A \iff \E \|Sv\|^2 \leq A\|v\|^2\ \forall v \in H' \iff \bigl\|\E S^* B_S S\bigr\| \leq A \sup_m \|B_{S_m}\|;$$
  2. **Polynomial intertwining (`pps-t`):** For every choice of $p_{S_1},\dots,p_{S_M} \in \C[z]$, there exists $p' \in \C[z]$ with
     $$\bigl\|p'(T') - \E\, S^* p_S(T) S\bigr\| \leq \delta \sup_m \|p_{S_m}(T)\|.$$
- **Reach Transfer Inequality (`sdel-better`):**
  $$(A + \delta)\Reach(H', T', v, w) \geq \E \Reach(H, T, Sv, Sw) - \delta \|v\|\|w\|.$$
- **Lemma 11.2 (`compose`, Composition of random maps):** If $S \colon H' \to H$ is $(A,\delta)$ and $S' \colon H'' \to H'$ is $(A',\delta')$ and they are **independent**, then $S \circ S' \colon H'' \to H$ is an
  $$\bigl(AA',\ A\delta' + A'\delta + \delta\delta'\bigr)\text{-random map}.$$
  **Structural consequence:** Iterating $N-n$ times without geometric blowup **forces $A = 1$**!
- **§12 (Choosing the Adjacent Random Map):**
  - Reject orthogonal projection $\iota_n^*$ (`\badbf`: $\iota_n^* p(T_n) \iota_n$ creates off-diagonal cross-terms $\frac12 p(T_n)$ linking slot $1$ and slot $D$, impossible to match with a single block-diagonal polynomial).
  - Reject deterministic $V_{n+1}^\pm$ (`\badbf`: $A=2$).
  - **Chosen (`\goodbf`):** Uniform 50/50 random map $S \in \{V_{n+1}^-, V_{n+1}^+\}$. Then:
    - $\E \|Sx\|^2 = \tfrac12 \|\sqrt{2} x_1\|^2 + \tfrac12 \|\sqrt{2} x_D\|^2 = \|x_1\|^2 + \|x_D\|^2 \leq \|x\|^2 \implies \mathbf{A = 1}$ (exact Parseval contraction!).
    - Deterministic fixed point on the embedded subspace: $S(\iota_n x) = x$ with probability $1$!
    - Expectation operator is **strictly block-diagonal**:
      $$\E\, S^* p_S(T_n) S = \operatorname{diag}\!\bigl(p_-(T_n),\, 0,\, \dots,\, 0,\, p_+(T_n)\bigr) \in B(H_n^D).$$

### §13 The Toy Extension Problem & Discovery of the Quadratic Ideal $z^2\C[z]$ (L826–L1008)
- **Problem 13.1 (`toy`, `\label{eleventh}`):** Given block $(H,T,e)$ of dimension $d$ and $\eps > 0$, build block $(H^D, S, e')$ such that:
  1. $\|S - T \otimes 1\| \le \eps$ (`st1`),
  2. $(V^-, V^+)$ is a left/right pair for $(H^D, S, e')$,
  3. For any $p_-, p_+ \in \C[z]$ with $\|p_\pm(T)\| \le 1$, $\exists \tilde p \in \C[z]$ with $\|\tilde p(S) - \operatorname{diag}(p_-(T), 0, \dots, 0, p_+(T))\| \le \eps$ (`approx`).
- **Ansatz (`\goodbf`):** Let $X \coloneqq T \otimes 1$ ($X^d = 0$). Perturb $S = X + \eps' R$ with tiny $\eps' \ll_\eps 1$ such that **$S^d = \eps' Y$** where $XY = YX$ and $Y^D = 0$.
  - Since $S^d = \eps' Y$, any polynomial in $X$ and $Y$ is approximately a polynomial in $S$: $S^{kd + r} \approx (\eps')^k X^r Y^k$, and the vectors $X^i Y^j e'$ ($0 \le i < d$, $0 \le j < D$) form a triangular basis of $H^D$ (`(H^D, S, e')` is a block of dimension $dD$).
- **Obstruction (`\badbf`, L958):** Trying $Y \approx \operatorname{diag}(-1, 0, \dots, 0, +1)$ gives $\frac{Y^2 \mp Y}{2} \approx \operatorname{diag}(1,0,\dots,0)$ / $\operatorname{diag}(0,\dots,0,1)$ to split $p_-$ and $p_+$, **BUT** $Y$ would have eigenvalues $-1$ and $+1$ and therefore **CANNOT be nilpotent** ($Y^D \neq 0$)!
- **Breakthrough Repair (`\goodbf`, L970 — Exact Law-2 / SOP-25 Operator Pivot):** Multiply by $T$! Take
  $$Y \approx \operatorname{diag}(-T, 0, \dots, 0, +T).$$
  Because $T$ is nilpotent ($T^d = 0$), $\operatorname{diag}(-T, 0, \dots, 0, +T)$ IS nilpotent! And the commuting combinations split the two endpoints **with a factor of $T^2$**:
  $$\frac{Y^2 - XY}{2} \approx \operatorname{diag}(T^2, 0, \dots, 0, 0), \qquad \frac{Y^2 + XY}{2} \approx \operatorname{diag}(0, 0, \dots, 0, T^2).$$
  Hence for any $p_\pm(z) = z^2 q_\pm(z) \in z^2\C[z]$, choosing
  $$\tilde p(S) = q_-(S)\,\frac{Y^2 - XY}{2} + q_+(S)\,\frac{Y^2 + XY}{2} \quad (\text{written as a polynomial in } S \text{ via } Y = (\eps')^{-1} S^d)$$
  matches $\operatorname{diag}(p_-(T), 0, \dots, 0, p_+(T))$ up to $O(\eps)$! This forces restricting reach to the **quadratic ideal $z^2\C[z]$**.

### §14 Modified Reach $\Reach_2$, Strong Left/Right Pairs & Chebyshev Concentration (L1009–L1111)
- **Definition 14.1 (`mod-quant-reach-def`):**
  $$\Reach_2(H,T,v,w) \coloneqq \sup \{ |\langle p(T)v, w \rangle| : p \in z^2\C[z],\ \|p(T)\| \leq 1 \}.$$
  *(Remark L1020: $\Reach_2(H,T,v,w) \geq \|T\|^{-2}\Reach(H,T,T^2 v,w)$ and $\Reach_2$ is scale-invariant in $T$.)*
- **Theorem 14.2 (`mod-reach-suffices`):** $\Reach_2(H,T,v,w) > 0$ for all unit $v,w \in H$ implies `Thm 1.1` (since $z^2\C[z] \subset \C[z]$).
- **Definition 14.3 (`strong-left-right`):** $(V^-, V^+)$ is a *strong left/right pair* for block $(H,T,e)$ iff $\exists 0 \le j \le d-2$ with
  $$\ker(V^+)^\perp \subset \operatorname{span}(T^{j+2}e, \dots, T^{d-1}e) \subset \operatorname{span}(T^j e, \dots, T^{d-1}e) \subset \ker(V^-).$$
  *(2-step index gap ensures reaching from $v$ to $w$ requires power $T^k$ with $k \ge 2$, i.e. $p \in z^2\C[z]$!)*
- **Corollary 14.4 (`mod-cor-reach`):** Uniform lower bound $\Reach_2(H,T,v,w) \gg_{H,T,V^-,V^+} 1$ on $\{ \|v\|,\|w\| \le 2,\ \|V^- v\|,\|V^+ w\| \ge \tfrac12 \}$.
- **Definition 14.5 (Modified $(A,\delta)$-random map):** Same as `Def 11.1` with polynomials restricted to $z^2\C[z]$. Satisfies
  $$(A + \delta)\Reach_2(H',T',v,w) \geq \E \Reach_2(H,T,Sv,Sw) - \delta\|v\|\|w\|.$$
- **Chebyshev Fiber Concentration (L1081–L1097):** Because $S(\iota x) = x$ deterministically at every step, $Sv_N = v_{n-1} + S(v_N - v_{n-1})$, hence $\E\|Sv_N - v_{n-1}\|^2 \le \|v_N - v_{n-1}\|^2$. By Chebyshev's inequality (probability $\ge 3/4$ for $v_N$ and $\ge 3/4$ for $w_N$, union bound $\ge 1/2$), for large $n$ and ALL $N \ge n$, with probability $\ge 1/2$ simultaneously $\|Sv_N\|,\|Sw_N\| \le 2$ and $\|V_n^- S v_N\|, \|V_n^+ S w_N\| \ge 1/2$, triggering `Cor 14.4` and yielding $\Reach_2(H_N,T_N,v_N,w_N) \gg_{\eps_{\le n}} 1$ uniformly in $N \ge n$.
- **Lemma 14.6 (`keystep`, cf. `claude2026counterexample` Lemma 3.2):** Reduces the entire invariant subspace problem to constructing $(H^D, S, e')$ satisfying: (1) $\|S - T\otimes 1\| \le \eps$, (2) $(V^-,V^+)$ is a strong left/right pair, (3) Split property on $z^2\C[z]$.

### §15 Solving the Modified Toy Problem & Four Multiplier Constructions (L1112–L1260)
- **Lower-Bidiagonal Operator $Y$ on $H^D = H \otimes \C^D$:** Define
  $$Y(v \otimes e_i) \coloneqq u_i\, Tv \otimes e_i + \eps\, v \otimes e_{i+1} \qquad (1 \le i \le D,\ e_{D+1} \coloneqq 0),$$
  with cyclic vector $e' = e \otimes e_1$ and scalar multipliers satisfying
  $$u_1 = -1, \qquad u_D = +1, \qquad |u_j| \le \eps \quad (2 \le j \le D-1).$$
  - Commutation $XY = YX$ holds identically (since $X = T\otimes 1$ commutes with $T \otimes \operatorname{diag}(u)$ and $1 \otimes \text{shift}$).
  - Taking $D \ge 2d + 1$ ensures $(V^-, V^+)$ is a strong left/right pair (because $Y$ shifts the slot index by at most $+1$ per power while $X$ preserves slot index, leaving $\ge 2$ steps of separation between slot $1$ and slot $D$).
  - Perturbation construction: solve $S = X + \eps' R$ with $S^d = \eps' Y$ by defining $S$ on the cyclic/triangular basis (or explicitly via $R$ shifting $T^{d-1}e \otimes e_i \mapsto Y(e \otimes e_i)$ — a rank-defect nilpotent extension giving $S^d = \eps' Y$ identically when $T^d = 0$, and $\|S - X\| = O(\eps') \le \eps$).
- **Tao's Two Technical Simplifications over `claude2026counterexample`:**
  1. **Cayley–Hamilton over the commutative ring $\C[T]$ (L1225–L1234):** Viewing $Y \in \Mat_D(\C[T])$ as a lower-triangular matrix with diagonal entries $u_1 T, \dots, u_D T$, its characteristic polynomial over $\C[T]$ is $\prod_{j=1}^D (\lambda - u_j T)$, so Cayley–Hamilton directly yields
     $$\prod_{j=1}^D (Y - u_j X) = 0.$$
     Therefore, whenever the homogeneous polynomial identity
     $$\prod_{j=1}^D (w - u_j z) = w^D + O(z^d) \quad \Longleftrightarrow \quad \prod_{j=1}^D (1 - u_j z) = 1 + O(z^d) \quad \Longleftrightarrow \quad (1 - z^2)Q(z) = 1 + O(z^d)$$
     holds with $Q(z) = \prod_{j=2}^{D-1}(1 - u_j z)$, substituting $w = Y, z = X$ and using $X^d = 0$ yields **$Y^D = 0$ in one line**! *(Replaces Claude's manual matrix/power-sum elimination.)*
  2. **Truncated Exponential Multiplier (L1244–L1249):** Taking formal logarithms $\log Q(z) = -\log(1-z^2) + O(z^d)$, define
     $$p(z) \coloneqq \sum_{1 \le j < d/2} \frac{z^{2j}}{j}.$$
     Then $\exp(p(z))$ is entire, never vanishes, equals $(1-z^2)^{-1} + O(z^d)$, and is bounded away from $0$ on $|z| \le 1/\eps$. Hence its degree-$N$ Taylor polynomial $Q_N(z)$ for large $N \ge d$ has all roots in $|z| > 1/\eps$, so its reciprocal roots $u_2,\dots,u_{D-1}$ satisfy $|u_j| < \eps$! *(Tao observes this is the $\mu \to \infty$ limit of Claude's binomial construction $Q = g^\mu$.)*
- **Final Remark (L1250–L1255) — Four Constructions Compared:**

| Construction | Formula / Mechanism | Minimal $D$ Scaling | Notes |
|---|---|---|---|
| **Claude (`2612.00240` Lem 3.1)** | $Q = g^\mu$, $g = \operatorname{Tay}_{<d}((1-z^2)^{-1/\mu})$ | $D \approx (d-1)\mu + 2$; e.g., $d=6,\eps=\frac12 \Rightarrow D=1933$ | Binomial coeffs $\le 1/\mu$; formalized in Lean 4 + Mathlib |
| **Tao (`2612.21477` §15)** | $Q = \operatorname{Tay}_{\le N}(\exp(\sum_{1\le j<d/2} z^{2j}/j))$ | Non-explicit large $N$ via uniform convergence on $|z|\le 1/\eps$ | Cleanest conceptual proof ($\mu\to\infty$ limit) |
| **Badea (`2612.00458` Lem 4.1) & Nayak (`2612.00541` App. A)** | Degree-by-degree cancellation: multiply by $(1 - \frac{c}{m} z^k)^m = \prod_{\zeta^k=1}(1 - \zeta a z)^m$, $a^k = c/m$ | Explicit multiplicative tower | Constructive root placement via $k$-th roots of unity; `Badea2026b` pairs conjugates for real $H$ |
| **Tradacete (`2612.00658` Lem 2.1)** | Cyclic companion coupling on $(\C^d)^m$ ($m=\max(2,d)$): $B_\eta(v_0,\dots,v_{m-1}) = (tv_0 + \eta t v_{m-1}, \eta v_0, \dots, \eta v_{m-2})$ | $B_\eta^m = X(B_\eta^{m-1} + \eta^m)$, $B_\eta^{md}=0$ | Gives polynomial $h_\eta \in z^m\C[z]$ with $h_\eta(B_\eta)=X$, $h_\eta(t)=0$; yields **positive** operator on $L^2[0,1]$ |

---

## 3. Outbound Links, GitHub Repos, Lean Audit & Author-Graph Excavation (`SOP-9`, `SOP-10`, `SOP-18`)

### A. `anthropics/formal-math/isp-hilbert-spaces` (Primary Formalization Repo)
- **Repo stats (`gh`, checked 2026-12-16):** `2,517★`, updated `2026-12-16T04:21:56Z`.
- **Top-level projects (6):** `3sum-apsp`, `eth`, `isp-hilbert-spaces`, `lattices`, `vp-vnp`, `zeta23`.
- **Branches (14):** `main`, `ci-palomar-structure`, `ci-per-project`, `lattice-papers`, `move-zeta23-subfolder`, `rc2`, `rfurman-patch-1`, `vp-vnp`, `xiprime-pairceiling`, `zeta23-authorship`, `zeta23-palomar-layout`, + 3 dependabot branches.
- **Open PRs (14):** `#17, #23, #39, #56, #59, #61, #62, #65, #68, #69, #74, #76, #77, #78` — **0 open PRs touch `isp-hilbert-spaces`**.
- **Files in `/isp-hilbert-spaces` (100% read verbatim via `alphaxiv` MCP, 0 Mathlib `lake build`):**
  - `lean-toolchain`: `leanprover/lean4:v4.34.1` (Mathlib-based).
  - `Statement.lean` / `Challenge.lean` / `Solution.lean`: Clean separation of target statement vs proof, checked by `comparator.json` plus multi-kernel verification (`Comparator` + `nanoda` + `con-leche` + `con-ron`).
  - `paper.tex`: 5-page paper (`Claude (Anthropic)`, `Hexagon 2612.00240v1`) with Lemma 3.1 (binomial $Q = g^\mu$), Lemma 3.2 (key extension step), and main inductive construction.
  - `DEVIATIONS.md`: High-signal formalization-fidelity audit classifying every deviation between `paper.tex` and `Solution.lean` into rigorous categories (`R1–R7` proof restructurings, `F1–F5` formalization details — zero logical gaps, zero `sorry`).

### B. `openai/math` (Precursor Repo)
- **Repo stats:** `21,232★`, updated `2026-12-16T04:40:12Z`, `1` branch (`main`), `0` open PRs.
- **Located cited precursor (`OpenAI2026`):** Entry **#293** (`lean/docs/293.md`, `preprints/Backward-intertwiners-and-a-transitive-commutant-September-27-2026/paper.pdf`) — nonzero norm-quasinilpotent operator with no nontrivial closed hyperinvariant subspace and proper strongly closed transitive commutant, plus hyperfinite type $\mathrm{II}_1$ factor variant.

### C. Author Graph (`teorth` — Terence Tao Public GitHub & AlphaXiv)
- **AlphaXiv (`terence-tao`):** `291` papers all-time; recent adjacent papers include `2612.21477` (this paper), `2610.36207` (Sidon sets), `2610.02945` (Continual Graph Memory), `2608.22209` (Kakeya), `2608.16753` (Mathematics in the age of AI), `2607.07779` (LLM-driven formal math), `2512.07087` (Equational Theories).
- **AlphaXiv Notes:** `0` user notes on `2612.21477`.
- **GitHub `teorth` (`isPrivate==false`, 28+ repos scanned):** `optimizationproblems`, `pfr`, `tao-web`, `erdosproblems`, `expdb`, `equational_theories`, `IEANTN`, `analysis`, `heegner-stark`, `oai-math-revised`, `PalomarWeb`, `sendov`, `estimate_tools`, `QED`, `estimates`, `erdos-guy-selfridge`, `MathBases`, `dbn_upper_bound`, etc. *(Notably `oai-math-revised` and `PalomarWeb` intersect our Palomar/Aletheia formal verification workflows.)*

---

## 4. Turn-0 Domain-Stripped Interposition (`SOP-19`) & 7-Pillar Law-5 Audit

### A. Automated `portal_ingest_interpose.py` Telemetry (`epistemic_rag.sqlite`)
- **Run 1 (`interpose_raw.json`, domain text):** `2/7` pillars hit: `optimization_quantization` (score `2`: `chebyshev`, `perturbed`), `architecture_silicon` (score `1`: `cayley`). Top RAG hits:
  1. `repo:Foundation-0/ramanujan` (`rrf=4/39`, `ppr=761/250000`)
  2. `track:track-s85-mesh-transformations-unlock` (`rrf=1/11`)
  3. `track:track-s84-higher-order-k16-mesh` (`rrf=4/45`)
  4. `repo:Foundation-0/cave-expedition` (`rrf=4/49`)
  5. `track:track-s87-universal-higher-order-atlas` (`rrf=2/25`)
  6. `track:track-s82-vpvnp-cross-field-propagation` (`rrf=4/51`)
  7. `track:track-s17-zone-canon-sylvester-inertia` (`rrf=1/13`)
  8. `astra:findings_astra_convergence_why_extranumeric_dec12` (`rrf=4/53`)
- **Run 2 (`interpose_stageB.json`, stripped Stage-B operators):** `3/7` pillars hit: `architecture_silicon` (score `3`: `kernel`, `cayley`, `contraction`), `pure_math_formal` (score `2`: `formalization`, `lean 4`), `optimization_quantization` (score `1`: `chebyshev`). Top RAG hits:
  1. **`track:track-s212-strongly-poly-lp-parity` (`rrf=17/135`, `ppr=313/125000`)** — Strongly-Polynomial LP (`D_+ D_- = I` / Sparse Farkas)
  2. `repo:Foundation-0/ramanujan` (`rrf=4/33`, `ppr=4139/1000000`)
  3. `repo:Foundation-0/cave-expedition` (`rrf=2/21`)
  4. `track:track-s85-mesh-transformations-unlock` (`rrf=1/11`)
  5. `astra:findings_astra_convergence_why_extranumeric_dec12` (`rrf=2/23`)
  6. `track:track-s122-xpi-wave11-network` (`rrf=4/47`)
  7. `track:track-s37-entropy-smoothing-bulk-projection` (`rrf=1/12`)
  8. `track:track-s90-heritage-exact-operators-lean4` (`rrf=4/53`)

### B. Law-5 False-Positive Keyword Rejections (Zero Vocabulary Smuggling!)
The automated keyword matcher flagged three **surface homonyms** that FAIL Law-5 exact-operator typing and are explicitly **REJECTED**:
1. **`cayley` $\not\leftrightarrow$ `HoloSphere`/`SiliKernels`:** Here "Cayley" is the **Cayley–Hamilton theorem** $\det(\lambda I - Y) = 0$ over $\C[T]$, NOT the $SO(d)$ Cayley transform $(I-A)(I+A)^{-1}$.
2. **`chebyshev` $\not\leftrightarrow$ `SiliQuant` minimax LP:** Here "Chebyshev" is **probability Markov/Chebyshev concentration** $\Pr(\|Z\|\ge c)\le c^{-2}\E\|Z\|^2$, NOT minimax Chebyshev polynomial approximation.
3. **`perturbed` $\not\leftrightarrow$ `LoRA-ES` zeroth-order ES:** Here perturbation is deterministic rank-defect nilpotent extension $S = X + \eps' R$, NOT stochastic gradient-free evolution.

### C. Strict 7-Pillar Law-5 Exact-Operator Audit

| Pillar | Verdict | Exact-Operator Mapping / Obstruction |
|---|---|---|
| **1. Pure Math & Formal Proofs** (`ISPPureInit` / `math0` / `quotient-lp-bounds` / `API Instrument #1`) | **STRONG EXACT TRANSFER (4 Unlocks)** | (a) Direct upgrade of our Dec-2 `track-s265-isp-pure-init` (`ISPPureInit`: `542` decls / `376` thms, Pure-`Init` Lean `4.36.0`, `packages=[]`, axioms $\le\{\text{propext, Quot.sound}\}$) from cyclic/shift scaffolding to the **full finite inductive step** via our constructive $\mathbb{Q}[i]$ multiplier theorem (zero FTA, zero `Classical.choice`!). (b) **Fejér–Riesz Gram-SOS Dual LP** for minimal dimension $D^*(d,\eps)$ transfers directly into `Foundation-0/quotient-lp-bounds` & `Track S212` (Farkas cone duality!). (c) Tao's **Remark 5.2 open problem** (tridiagonal contractions & degree-normalized reach) fits `API Instrument #1` (`LPI-102`) as Target D. (d) Tight $D^*(d,\eps)$ improves super-quasinilpotent decay $\liminf d^2\|Q^d\|^{1/d}=0$ (`BadeaCalderaroNoorVianaReis2026`). |
| **2. Physical Systems** (`Foundation-0/point-charges`, `OptiFab`) | **EXACT on `point-charges`; `N/A` on `OptiFab`** | Exact algebraic identity $\sum_{j=1}^D \log(1 - u_j z) = -\sum_{k\ge 1} \frac{p_k(u)}{k} z^k = O(z^d)$ with $u_1=-1, u_D=+1, |u_j|\le\eps$ IS **exact 2D positive-charge logarithmic-potential exterior-multipole shielding** to order $d-1$: neutralizing the exterior multipole moments of two unit charges at $\pm 1$ using $D-2$ positive charges inside $|u|\le\eps$! Zero transfer to `OptiFab`/gravity (`N/A`). |
| **3. Verification & Governance** (`Foundation-0/aletheia`) | **EXACT METHODOLOGICAL TRANSFER** | `anthropics/formal-math/isp-hilbert-spaces` (`Statement.lean`/`Challenge.lean`/`Solution.lean` + `DEVIATIONS.md` `R1–R7`/`F1–F5` + 4-kernel check `Comparator`/`nanoda`/`con-leche`/`con-ron`) maps directly to `LPI-101` formalization-fidelity auditing; Tao's 16 `\badbf` $\to$ 30 `\goodbf` fork tree is a textbook Law-2 / SOP-25 failure-to-operator-repair DAG. |
| **4. Architecture & Silicon** (`HoloSphere`/`SiliKernels`) | **NARROW STAGE-B MECHANISM (Reject `cayley` FP)** | Bare operator: Kronecker ampliation $X = T\otimes I_D$ + rank-defect shift coupling $\eps' R$ upgrades nilpotent Krylov memory depth $d \to dD$ at $O(\eps')$ operator-norm cost vs $O(1/\eps')$ polynomial-coefficient amplification. Worth noting as a state-space memory/condition-number tradeoff law, not a drop-in GPU kernel. |
| **5. Optimization & Quantization** (`SiliQuant`/`Weft`) | **OBSTRUCTION / LOW-PRIORITY (Reject `chebyshev`/`perturbed` FP)** | Only weak structural echo: Parseval-retraction frame condition $\E S^* S \preceq I$ ($A=1$) attained by randomizing norm-$\sqrt{2}$ left-inverses $V^\pm$. No direct quantization/ES transfer. |
| **6. Historical Corpus** (`Bayt al-Ḥikma` / `SOP-16`) | **NARROW EXACT ALGEBRAIC SUB-STEP ONLY** | Under `OWN_TERMS_FIRST`, Hilbert-space functional analysis has **zero** classical precursor. Only the inner formal-power-series inversion $(1-z^2)^{-1} = \sum z^{2k}$ & Newton symmetric-function identities touch al-Samaw'al *al-Bāhir* (`Track S90`). |
| **7. Biological & Connectome** (`Track S102`) | **HONEST `N/A`** | Zero exact-operator isomorphism. |

---

## 5. Top 5 Concrete Falsifiable Experiments, Exact-$\mathbb{Q}[i]$ Unlocks & Pure-`Init` Lean `4.36.0` Targets (Ranked by `+EV`)

All exact-$\mathbb{Q}/\mathbb{Q}[i]$ calculations below were **independently verified in Python (`fractions.Fraction`, zero floats)** against the exact matrix equations in `main.tex` §15.

### Strike 1 (`+EV #1` — Ready for Immediate Lean `4.36.0` Pure-`Init` Formalization): `ISPPureInit v2` — Constructive $\mathbb{Q}[i]$ Multiplier Theorem + Real-Scalar Obstruction + Full Finite Inductive Step (`[]` axioms)
- **Exact-Operator Breakthrough (Verified in $\mathbb{Q}[i]$):**
  By Newton's identities, $\prod_{j=1}^D (1 - u_j z) \equiv 1 \pmod{z^d}$ with $u_1=-1, u_D=+1$ is **algebraically equivalent** to the power-sum system
  $$p_k(u_2, \dots, u_{D-1}) \coloneqq \sum_{j=2}^{D-1} u_j^k = \begin{cases} 0 & k \text{ odd},\ 1 \le k < d,\\ -2 & k \text{ even},\ 2 \le k < d. \end{cases}$$
  1. **Exact Real-Scalar Obstruction (`N1` algebraic explanation of `Badea2026b`):** Over ANY ordered field (e.g., $\mathbb{R}$ or $\mathbb{Q}$), for every $d \ge 3$, $p_2 = \sum_{j=2}^{D-1} u_j^2 \ge 0 > -2$ — **strictly impossible** with scalar multipliers! Real Hilbert spaces MUST pair conjugates into $2\times 2$ real rotation blocks.
  2. **Constructive Gaussian-Rational $\mathbb{Q}[i]$ Multiplier Theorem (ZERO FTA, ZERO $\exp$, ZERO `Classical.choice`!):** Because $\operatorname{Re}\!\bigl(\sum_{m=1}^M c_m z^{2m}\bigr)$ is harmonic and vanishes at $0$, Farkas duality guarantees that nonnegative integer combinations of 4-orbits $\{u, -u, \bar u, -\bar u\} \subset \mathbb{Q}[i]$ ($|u| \le \eps$) cover the target vector $(-2, \dots, -2) \in \mathbb{R}^M$ ($M = \lfloor(d-1)/2\rfloor$). Explicit verified exact-$\mathbb{Q}[i]$ formulas for $\eps = 1/q$:
     - **$d \le 4$ ($M=1$):** $q^2$ copies of $\{i/q, -i/q\} \implies D = 2q^2 + 2$. Verified directly in $\Mat_{10}(\mathbb{Q}[i][T]/(T^4))$ at $q=2$ ($D=10$): `Y^10 == 0` (`True`), `Y^9 == 0` (`False`), `(Y^9)[9][0] = 1/512`.
     - **$d \le 6$ ($M=2$):** Explicit 4-orbit Gaussian-rational construction with $D = 8q^4 + 10q^2 + 2$. Verified at $q=2$ ($\eps=1/2$, **$D=170$** vs Claude's $D=1933$ — **$11.4\times$ smaller!**): $p_1 = p_3 = p_5 = 0$, $p_2 = p_4 = -2$ exact, $\max |u_{\text{mid}}|^2 = 1/4$ exact!
  3. **Tradacete Companion Coupling (`Hexagon 2612.00658`) Verified Exact:** In $\Mat_4(\mathbb{Q}[T]/(T^4))$ at $d=4, m=4, \eta=1/3$: `B^4 == X*(B^3 + eta^4)` (`True`) and `B^16 == 0` (`True`).
- **Concrete Lean Target:** Extend `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s265-isp-pure-init/` (`ISPPureInit`, currently `542` decls / `376` thms) with `ISPPureInit/FiniteInductiveStep.lean` proving in Pure-`Init` Lean `4.36.0` (`packages=[]`, `[]` axioms): (i) real-scalar obstruction $d \ge 3$, (ii) Cayley–Hamilton lower-triangular polynomial identity over any commutative ring $R[T]/(T^d)$, (iii) constructive $\mathbb{Q}[i]$ multiplier families ($d \le 4, d \le 6$), (iv) $S^d = \eps' Y$ & quadratic split $\frac{Y^2 \pm XY}{2}$, (v) $(A,\delta)$-random map composition semiring `(AA', A\delta'+A'\delta+\delta\delta')` with exact Parseval $A=1$, and (vi) Tradacete companion identity $B_\eta^m = X(B_\eta^{m-1} + \eta^m)$.
- **Kill Gate:** Zero `sorry`, zero Mathlib, `leanchecker --fresh` `RC=0`, `#print axioms` $\subseteq \{\text{propext}, \text{Quot.sound}\}$.

### Strike 2 (`+EV #2` — Sharp Extremal Theorem for `quotient-lp-bounds` & `math0`): Exact Minimal Dimension $D^*(d,\eps)$ via Fejér–Riesz Gram-SOS Dual LP
- **Exact-Operator Formulation:** Relaxing integer multiplicities to positive Borel measures $\mu$ on $|z| \le \eps$, by the Harmonic Maximum Principle the support concentrates on $|z| = \eps$, giving the exact infinite-dimensional LP / trigonometric-moment dual for minimal middle-block count $W^*(M, \eps) = \inf \mu(|z|=\eps) \le D^*(d,\eps) - 2$ (where $M = \lfloor(d-1)/2\rfloor$):
  $$W^*(M, \eps) = \sup \left\{ -2 \sum_{m=1}^M c_m \ :\ 1 - \sum_{m=1}^M c_m \eps^{2m} \cos(2m\theta) \geq 0\ \ \forall \theta \in [0, 2\pi] \right\}.$$
- **Verified Exact Theorems (`exact` $\mathbb{Q}$ oracle):**
  1. **Universal Lower Bound & Odd-$d$ Parity Collapse:** For all $d \ge 2$ and $\eps > 0$,
     $$D^*(d,\eps) - 2 \geq W^*(M,\eps) \geq 2\,\eps^{-2\lfloor(d-1)/2\rfloor},$$
     and $W^*(2M+1, \eps) = W^*(2M+2, \eps)$ (odd $d$ is **free** because conjugate symmetry kills all odd $p_{2k+1}$ automatically!).
  2. **Exact Closed-Form Strong Duality for $M = 2$ ($d \in \{5, 6\}$):**
     $$W^*(2, \eps) = \frac{1 + \sqrt{1 + 8\eps^4}}{\eps^4},$$
     witnessed by a rank-1 Fejér–Riesz Gram-SOS certificate $1 - c_1\eps^2\cos(2\theta) - c_2\eps^4\cos(4\theta) = |a_0 + a_1 e^{2i\theta} + a_2 e^{4i\theta}|^2 \ge 0$ and a 4-point dual atomic measure on $|z|=\eps$.
     - **Exact rational zero-gap checks (`gap = 0/1`):**
       - $\eps = 1$: $W^* = 4$ ($x_0 = -1/2$, recovering exact 6th roots of unity $1 - z^6 = (1-z^2)(1+z^2+z^4)$!).
       - $\eps = 6/7$: $W^* = 49/8$, $x_0 = -4/9$, `gap = 0/1`.
     - **Sharpness vs `claude2026counterexample` Lemma 3.1 ($d=6$):**
       - $\eps = 1/2$: $W^* = 35.5959$ (vs Claude `1,933` — **$54\times$ sharper**; our $\mathbb{Q}[i]$ formula gives `170`).
       - $\eps = 1/4$: $W^* = 515.969$ (vs Claude `122,893` — **$238\times$ sharper**).
       - $\eps = 1/10$: $W^* = 20{,}003.999$ (vs Claude `30,000,013` — **$1{,}500\times$ sharper**).
- **Falsifiable Next Experiment:** Solve the general-$M$ Fejér–Riesz SDP ($M = 3, 4, 5, 6$) in exact algebraic / high-precision arithmetic to determine the sharp leading constant $C_M = \lim_{\eps\to 0} \eps^{2M} W^*(M,\eps)$ (hypothesis: $C_M = 2$ or $C_M = \binom{2M}{M}$? Note $M=1 \Rightarrow C_1=2$, $M=2 \Rightarrow C_2 = 2$! **Conjecture to test:** Does $C_M = 2$ for ALL $M \ge 1$ as $\eps \to 0$, or does $M=3$ bifurcate?!). Formalize the $M=1,2$ rational Fejér–Riesz strong-duality witnesses in Pure-`Init` Lean `4.36.0` (`quotient-lp-bounds`).

### Strike 3 (`+EV #3` — Open Problem Attack / Candidate Target D for `API Instrument #1`, `LPI-102`): Tao's Remark 5.2 Tridiagonal Contractions & Degree-Normalized Finitary Reach
- **Exact Open Problem (`main.tex` L234–L235, `Tao2013` §3.8.3):** Does there exist a **tridiagonal contraction** $T$ on $\ell^2(\mathbb{N})$ (with respect to the standard orthonormal basis) with no nontrivial closed invariant subspace? And can $\max_{0\le n\le F(N)} |\langle T^n v, w \rangle|$ fail to have a uniform lower bound for unit vectors $v,w \in \operatorname{span}\{e_1,\dots,e_N\}$?
- **Exact-Operator Contrast:** The Claude/Tao counterexample is quasidiagonal with **unbounded block bandwidth** $d_n \to \infty$ (the commutator $[T,P_n]$ has small *norm* $\le 2\eps_{n+1}$ but unbounded *rank*!). By contrast, any tridiagonal operator has **$\operatorname{rank}([T, P_N]) \le 2$ for EVERY $N$** (strict bandwidth-1), AND any unitary reduction of a non-normal nilpotent block to tridiagonal form hits **non-Hermitian Lanczos / Arnoldi breakdown** obstructions!
- **Falsifiable Experiment (Exact-$\mathbb{Q}$ / CPU Probe):**
  1. Compute exact minimum operator-norm vs degree-$K$ reach $\sup_{0\le n\le K} |\langle T^n v, w \rangle|$ for finite $N\times N$ tridiagonal contractions (Jacobi-skew, nilpotent weighted shifts with rank-1 feedback, Hessenberg-to-tridiagonal projections) as $N$ grows.
  2. Test whether tridiagonal contractions obey a **rank-2 commutator Brown/Lomonosov barrier** (evaluating $[T, P_N]$ trace-class perturbations $T = P_N T P_N + (I-P_N)T(I-P_N) + R_N$ with $\operatorname{rank}(R_N) \le 2$).
- **Kill Gate:** Either find a finite-dim tridiagonal $(1,\delta)$-random-map block construction (refuting `Tao2013` §3.8.3) OR isolate a sharp finite-$N$ rank-2 commutator obstruction bounding $\min_{v,w} \max_{n\le F(N)} |\langle T^n v, w \rangle|$.

### Strike 4 (`+EV #4` — Quantitative Tower-Growth Acceleration): Sharp Super-Quasinilpotent Decay Rate for Invariant Convex Sets (`BadeaCalderaroNoorVianaReis2026`)
- **Context:** `arXiv:2612.15738` shows that constructing a quasinilpotent counterexample $Q$ satisfying $\liminf_{d\to\infty} d^2 \|Q^d\|^{1/d} = 0$ yields an operator with **no nontrivial closed invariant convex sets** (a strengthening of ISP).
- **Exact-Operator Hook:** The norm decay $\|Q^{d_n}\|^{1/d_n}$ along the inductive tower is governed directly by how fast $D_n = D^*(d_{n-1}, \eps_n)$ grows relative to $\eps_n^{-1}$. Plugging our sharp $W^*(M,\eps) \approx 2\eps^{-2M}$ (and testing Tradacete's $B_\eta$ companion dimension $D = d$ with $O(\eta)$ coupling!) directly attacks the fastest achievable decay rate $\liminf_{d\to\infty} f(d)\|Q^d\|^{1/d} = 0$.
- **Falsifiable Experiment:** Run exact recurrence calculation comparing super-quasinilpotent rate $f(d)$ across all 4 constructions (Claude $g^\mu$, Badea/Nayak degree-by-degree, Fejér–Riesz optimal $D^*$, and Tradacete $B_\eta$).

### Strike 5 (`+EV #5` — Governance / Formalization-Fidelity Tooling, `LPI-101`): Multi-Kernel `DEVIATIONS.md` Audit Pattern for `Aletheia`
- **Actionable Transfer:** Port the `anthropics/formal-math/isp-hilbert-spaces` verification schema (`Statement.lean` frozen specification + `Challenge.lean` interface + `DEVIATIONS.md` `R1–R7`/`F1–F5` semantic diff ledger + independent kernel verification) into our `Aletheia` `V2` Lean verification gate (`leanchecker --fresh` + spec-vs-paper deviation manifest) for all `B3/B4` formal math releases.
