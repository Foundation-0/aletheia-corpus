# Task: Write Flagship Technical Blog Post (`BLOG_CURVATURE_RIGIDITY_V1.md`) in Raz's Voice (`apros`)

## Step 0 — Mandatory Voice & Source Ingestion
Read these files FIRST before writing a single word:
1. Voice skill (MANDATORY — obey every principle):
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
2. Verified mathematical sources (every number, theorem name, file path, and boundary condition MUST come strictly from these):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/UNIVERSAL_CURVATURE_RIGIDITY_ASTRA.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/SUMMARY_LPI153_MISTRAL.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/UNIVERSAL_LAW_LCA_AUDIT_MISTRAL.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/SUMMARY_LPI152_META.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/SUMMARY_LPI154.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/STRIKE1_SUMMARY.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/STRIKE2_SUMMARY.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/STRIKE3_SUMMARY.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/STRIKE4A_SUMMARY.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/STRIKE4B_SUMMARY.md`
   - (Optional reference for clean phrasing & citation details): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/paper_abc_peel/PAPER_DRAFT_V1.md`

## Target Output
1. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/blog_writeup/BLOG_CURVATURE_RIGIDITY_V1.md` (~2,400–3,200 words).
2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/blog_writeup/SUMMARY_BLOG_V1.md` (`<=25 lines`: word count, section map, zero-leak self-audit, and list of any Lean declaration names to confirm once the companion Dirichlet–Bessel/tripod extension finishes compiling).

## Editorial Brief & Architecture
This is a **high-craft technical research blog post** to be published as a dedicated subpage on **`https://foundation-0.github.io/math0/`** (and linked straight from our `Foundation-0/math0` repo). It is NOT a stiff journal draft, and NOT hype or marketing copy. It should read like Raz walking an astute mathematician or engineer straight to the heart of `lsernau/abc-lean` — preserving dense conceptual connections, directness, causal movement of thought, honest uncertainty, British spelling (`formalised`, `behaviour`, `generalise`, `realised`, etc. where natural), and zero stock AI throat-clearing ("In this blog post, we explore...", "Let's dive in!", "Crucially, ...").

### Required Content & Narrative Arc
1. **Headline & Opening Hook:**
   - Lead immediately with the central question and discovery: when you open a 500+ module Lean 4 formalisation like `lsernau/abc-lean` (pinned at commit `6b1a33c`), it first looks like a massive jigsaw puzzle assembled edge-by-edge — sorting networks, `+1/4 mod 1` shifts, Strassen duality, Haar integrals, Gibbs measures, Witt jets. Stop checking edges and step back to look at the picture on the box: the entire shared core compresses into **one universal curvature-rigidity law** inside a $\mathrm{CAT}(0)$ cone, paired with an exact erasure boundary where the combinatorial scaffolding completely vanishes.
2. **The Universal Curvature-Rigidity Law (Headline Result — Lean 4 Verified):**
   - Present the exact Master Distance Law (`UniversalCurvatureRigidity.lean`):
     $$0 \le d(\zeta_b,\; \zeta_c \mathbin{\dot+} t\mathcal{I}(Z))^2 = \|b - c\|_{\mathrm{Haar}}^2 - 2t\big(M(b) - M(c)\big) + t^2 H(Z)$$
     for any two digit profiles $b, c \le a$ under a shared full-norm envelope `HasFullNorm a V` determined by a uniform variable $Z$ and every $t \ge 0$, vanishing iff $\zeta_b = \zeta_c \mathbin{\dot+} t\mathcal{I}(Z)$.
   - Present the complementary **dual absorption form** $\langle a, b \rangle_{d\mu/\mu} \le \langle \zeta(a, V), y \rangle_C$ at the exact lowest common ancestor (`New/Lift/Height/DigitPoints.lean` & `New/Lift/FullNorm/Interpolation.lean`), noting that all **488 upstream modules** below `New/Lift/FullNorm/Rules.lean` are 100% shared across both arithmetic highways.
   - Show the direct structural consequences compiled under standard axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`):
     * **Information Bessel & Augmented Gram PSD:** $w^\top G w - 2t w^\top m + t^2 H(Z) \ge 0$, and $H(Z) - w^\top m \ge 0$ whenever $Gw = m$ (even for singular $G$).
     * **Strictly Tightened Adelic Height Rigidity:**
       $$|h_\Lambda(\zeta_b) - h_\Lambda(\zeta_c)|^2 \le \Lambda^2 \left(\|b - c\|_{\mathrm{Haar}}^2 - \frac{\big(M(b) - M(c)\big)^2}{H(Z)}\right)$$
       — adelic height is blind to motion along the determining information direction $\mathcal{I}(Z)$, strictly improving the standard $\Lambda$-Lipschitz bound whenever masses differ.
     * **Nested-Filtration Dirichlet–Bessel Energy (Coupling the Brownian Gram Structure):** On orthogonal-increment digit filtrations (including nested indicator cuts), the Haar Gram matrix equals the Brownian covariance matrix $\min(t_i, t_j)$, whose exact inverse is tridiagonal ($v^\top G^{-1} v = \sum (v_i - v_{i-1})^2 / \delta_i$), bounding the discrete Dirichlet energy of cumulative arithmetic mass by Shannon entropy: $\sum_i (M(b_i) - M(b_{i-1}))^2 / \delta_i \le H(Z)$.
     * **Why `HasFullNorm` Is Genuinely Load-Bearing (Tripod Obstruction):** On a general $\mathrm{CAT}(0)$ cone, the Gram matrix is not even positive semidefinite — the three unit rays of the tripod in `Lib/CatZero/Basic.lean` have inner products $1$ on the diagonal and $-1$ off-diagonal, giving quadratic form $-3 < 0$ on the all-ones vector. So flat Euclidean Hilbert intuition genuinely fails without the full-norm bridge.
   - **Unified Geometric Skeleton, Branch-Specific Flesh (Honest Scope Table):** Include a clean markdown table explicitly separating what the shared geometric law supplies from what each arithmetic branch (Zeta/RH, Vojta/`abc`, Mordell, Artin) supplies independently. Be ruthlessly honest: this is NOT claiming all four theorems are literal one-line projections with zero extra arithmetic input — it identifies the exact common geometric spine AND the exact branch-specific flesh.
3. **Reading the Picture on the Box: Why Strassen + Cantor + the Erasure Boundary?**
   - Answer the deepest structural question cleanly: why do **Strassen duality** (`rel_of_forall_lt` in `Seed/Tensor/Duality.lean:244`) and **Cantor diagonalisation** (`+1/4 mod 1` paired with an $O(t^2)$ Pratt Shellsort in `Sort.lean` and `NoVertexReduction.lean`) sit at the foundation?
   - Explain the dual-piston mechanism: Strassen duality certifies non-emptiness / converts inequalities into witnesses (pushing up), while `+1/4 mod 1` (exact $2\times$ margin over the $1/8$ tolerance) + Pratt Shellsort (`4k²` distributed ring passes on bounded-genus ribbons) enforces finite combinatorial control and avoids vertex collapse (pushing down).
   - Highlight the **Erasure Boundary (`Model/Geodesic/Main.lean:3,135`)**: that single file is the *only* downstream import of `New.Seed.*`; Shellsort, Pratt passes, and `+1/4 mod 1` appear **zero times** across `Model/`, `Lift/`, `Zeta/`, and `Vojta/`. The discrete combinatorial scaffold builds the infinite-dimensional $\mathrm{CAT}(0)$ cone and completely disappears from the mathematical surface.
4. **Five Verified Unlocks (and One Honest Negative Result):**
   - **1. Unconditional `abc` at `K = 70` and Sharpened Fermat's Last Theorem (`AbcSharp70.lean`):**
     * $c \le \exp(2^{2^{70}})\operatorname{rad}(abc)^2$ and FLT for $N > 2^{2^{70}} + 6$ — a **$524{,}288\times$ reduction in the outer exponent** relative to upstream $2^{2^{89}}$, proved completely unconditionally for every prime $p \ge 2$.
     * Reveal the structural surprise: `K = 70` comes from the exact $p$-independent scale invariance $\beta \cdot 256A = \frac{\log 2}{2}$ ($A = p^{128}, r = 1800$, surplus $3A - 2 > 0$) colliding with the vanishing exponent $1{,}034{,}822{,}493{,}844{,}992{,}000{,}000 < 2^{70}$.
   - **2. Erdős Problem #977 and Full Non-Wieferich Prime Mass (`Erdos977OrderClass.lean`):**
     * Unconditional $P^+(a^n \pm 1) > n^{2-\eta}$ (closing the open target statement in `facebookresearch/atlas-lean` and sharpening Stewart's $n^{1+c/\log\log n}$), together with the full simple-prime mass law $\sum_{p \parallel a^n \pm 1,\, p > n^{2-\eta}} \log p = n\log a - o(n)$.
     * Point out the clean decoupling: the entire order-class counting engine (`filtered_order_bound`, `small_mass_tendsto`) is pure Mathlib with zero dependency on `abc`; `abc` enters only at the final line as a pluggable interface.
   - **3. Many-Term Diophantine Unlocks — and Why $k = 8$ Is a Real Wall (`ManyTermsUnlocks.lean`):**
     * Unconditional `sparse_overlap`, `four_uniform` ($x_0^k + x_1^k + x_2^k = x_3^k$ for $k = 7$ and $k \ge 9$), and `factorial_three_high` ($1 + a! + b! = y^k$ for $k \ge 4$).
     * Highlight the honest structural diagnosis of the missing case $k = 8$: it is NOT a careless gap, but a genuine geometric obstruction (`FourTerm.lean:17-19`) where lines being the only genus-$\le 1$ curves on the Fermat surface is covered by separate $N=7$ and $N \ge 9$ arguments that leave degree $8$ genuinely open.
   - **4. Exact Brownian-Gram Geometry and Discrete Dirichlet Energy (`BrownianGramDirichlet.lean`):**
     * Closed-form $G = L \operatorname{diag}(\delta) L^\top$, $\det G = \prod \delta_i > 0$, tridiagonal inverse $G^{-1}$, discrete Dirichlet energy $v^\top G^{-1} v = \sum (v_i - v_{i-1})^2/\delta_i$, and the live Gibbs clock bridge — which then plugs directly back into `UniversalCurvatureRigidity.lean`!
   - **5. Where Analogies Stop — The Gaussian GHZ Rate Negative Result:**
     * `Model/Gaussian/Layout/RateAdditivity.lean` proves both polymatroid submodularity (`ghzRateOn_submodular`) and exact Minkowski additivity (`ghzRateOn_add`), creating a striking surface resemblance to holographic strong subadditivity. We tested it explicitly against two kill gates (correlated bipartite states and tripartite mutual information) and confirmed **no holographic or Ryu–Takayanagi bridge exists** — it is a degree-1 homogeneous, Minkowski-additive valuation on compact sets. Documenting where structural analogies stop is just as valuable as documenting where they hold.
5. **Verification Table & Open Slots on the Board:**
   - Clean summary table of all 5 compiled Lean 4 modules (file path under `studies/abc-curvature-rigidity/lean/`, theorem count, verification status `Verified Lean 4 (0 sorry, standard axioms)`), pinned upstream commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, plus the crisp open slots visible once you see the picture: degree-8 Fermat genus-$\le 1$ curves, Lucas/Lehmer & elliptic-divisibility extensions of Erdős #977, quantitative defect bounds for curved cones, and compressing `K` further below `70`.

## Hard Hygiene & Formatting Constraints (ZERO EXCEPTIONS)
- **NO internal IDs or codewords:** Zero occurrences of `LPI-`, `SOP-`, `EXP-`, `AUDIT-`, `CS-`, `KG-`, `Strike `, `B1`/`B2`/`B3`/`B4`/`B5`, `Q1`/`Q2`/`Q3`, `task-`, `S1..S6`, `Astra`, `Mistral`, `Claude`, `Aletheia`, or internal prompt/workflow names.
- **NO local filesystem paths:** Zero occurrences of `/home/` or `scratch/` or `expedition/`. Use clean repository-relative paths (`studies/abc-curvature-rigidity/lean/UniversalCurvatureRigidity.lean`, `Lib/CatZero/Basic.lean`, `New/Lift/FullNorm/Rules.lean`, etc.).
- **KaTeX-safe math:** Use standard `$...$` and `$$...$$` compatible with KaTeX 0.16.11 (`\mathbin{\dot+}`, `\operatorname{rad}`, `\mathrm{Haar}`, `\mathcal{I}`). Do NOT use custom `\newcommand` macros or raw LaTeX environments unsupported by KaTeX.
- **Keep prose crisp and engaging:** No generic AI filler, no padded transitions, no inflated marketing claims. Every mathematical statement must match the verified Lean files verbatim.
