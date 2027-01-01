# Phase-1 Discovery & Design Map: `Foundation-0/bayt-al-hikma#43` × Andean *Khipu* & *Tupu–Chakana* (`SOP-28` + `#70` Closure)

**Date:** 2027-01-01 | **Author:** `@portal-ring-neon` (Strict Phase-1 Discovery Ring, `LPI-479` Two-Phase Wall — zero Lean boilerplate, zero PR drafts, zero Grok/Astra, `SOP-23` upstream `HOLD_NO_PR`)
**Workdir:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_bayt43_khipu/`
**Exact Zero-Float Oracle:** `bayt43_khipu_chakana_oracle.py` (`sha256: eec9ef4fc9bce82de3804eca45dbd116c046dc5d3c2f7a47fe5f6cf595993e25`, `0` bare asserts, `0` floats; 3-mode `-I -B` / `-I -O -B` / `-I -B -W error` byte-identical stdout `sha256: 8f0ff04476879e6763bd65e69f006943fa63c4bf574a5795222cd03d93cfbf98`)

---

## 1. Law-1 Anti-Duplication Reconnaissance (`bayt-al-hikma` Repo, Open PRs `#44–#47`, `LPI-494`/`LPI-501`, & `epistemic_rag.sqlite`)

1. **What already exists on `Foundation-0/bayt-al-hikma` (DO NOT DUPLICATE):**
   - **PR `#44` (`feat/conceptual-invariance-benchmark-43`, open):** Resolved the 3 split-isolation `HOLD` items from comment `#8281848191` on a 50-item fixture (`clci_benchmark_items.jsonl`) and proved 23 small Lean 4.37.1 lemmas (`ConceptualInvarianceCore.lean`), including 1-line `khipu_positional_conservation` (`omega`), 1-line `khipu_zero_knot_distinct` (`omega`), 1-line `quotient_erasure_no_factorization`, 1-step `renyi2_coarsening_strict` (`(a+b)^2 > a^2 + b^2`), and `three_level_split_isolation`.
   - **PR `#45` (`feat/quadrivium-riyaziyat-duality-lean4`, open):** Base-$B$ circle rank, Khayyām conic pencil, Thābit–Haytham duality.
   - **PR `#46` (`feat/suanxue-wasan-sangaku-lean4`, open):** Seki 1683 dihedral cosets, Jiuzhang pivot scaling, Sangaku Lorentz quadrics.
   - **PR `#47` (`feat/sona-yupana-symplectic-lean4`, open):** 159 theorems covering Chokwe *Sona* $\mathbb{F}_2$-symplectic bicycle rank AND Andean *Yupana* radix dichotomy (`YupanaClosed b D ↔ 3 ≤ b ∧ b+1 ≤ D`, `{1,2,3,5}` headroom, binary 3:2 CSA).
   - **`LPI-501` (`portal_ring_jan01_lpi501_andean_khipu_yupana/`):** Swarm AS crashed before writing its final synthesis map (`weaver/` empty); raw notes harvested Locke 1923, Ascher & Ascher 1981, Ascher 2005, Urton 2003, Urton–Brezine 2005, Medrano–Khosla 2025, Rostworowski, Murra, Zuidema, Bauer, and quarantined New-Age *Chakana* myths as `N0`. Neither *Khipu* nor *Tupu–Chakana* has been formalized in Lean 4 or unified into `#43`.
2. **Exact live collisions in `epistemic_rag.sqlite`:**
   - **Real operator collisions:** (i) `lpi:LPI-494` (four-issue triad protocol & audit receipt `AUDIT_RECEIPT_AH.md`), (ii) `lpi:LPI-500` Ur III *nikkassu* closure (`opening + in - out - closing = 0`, exact same global syzygy shape as Khipu 2D $\sum B_b - \sum K_c = 0$), (iii) `math0#673` & `math0#674` (where the silver ratio $\delta_S = 1 + \sqrt{2}$ / $\alpha_* = \sqrt{2} - 1 = \delta_S^{-1}$ fixes the conformal inertia half-mass point and `D=2` metallic lock — colliding directly with the 4-tradition $\mathbb{Z}[\sqrt{2}]$ ladder!), (iv) `lpi:LPI-493 U-1` Ising $\mathrm{Pal}_n^G$ log-concavity boundary.
   - **Quarantined RAG collision (`N0` artifact):** `op:khipu_tree_checksum_chirality` has noisy `PROVES_OPERATOR` edges landing on unrelated Lean files (`Skew.lean`, `Hodge.lean`, `Ramsey*.lean`); discarded under Law-5.
3. **What is STILL genuinely open & breakthrough-grade (`N2`) for `#43` + `#70`:**
   - PR `#44` proved only 1-step `a^2 + b^2 < (a+b)^2` and 1-line `rw [hmerge]`; it lacked (a) an **exact algebraic/information-theoretic characterization** of conceptual survival vs. coarsening reversal (why `raw -> rasm -> stem -> root` raises overlap while dropping purity and raising Bayes error!), (b) an **exact finite Rate-Distortion frontier $D^*(K)$** over finite representations, (c) a **shared benchmark with adversarial Swahili role-swap + negation pairs** defeating `Ctrl-4`, (d) **universal Khipu coding-theoretic theorems** (Locke bijection + 1D laminar $d_{\min}=2$ obstruction vs. attested Ascher 2D Band $\times$ Color $d_{\text{sys}}=3$ / with-grand $d_{\text{sys}}=4$ SEC-DED & `d_ker=4` + color-erasure collapse), and (e) **universal Tupu–Chakana invariants** (Radon–Nikodym AM–HM translation distortion, universal $B_1(k)$ Ising $\mathrm{Pal}_1$ gap $-4(k-1)(2k^2-2k+1)$, $45^\circ$ Gaussian conformal Laplacian, and $\mathbb{Z}[\sqrt{2}]$ octagonal crystallographic obstruction).

---

## 2. Pillar 1 (`bayt-al-hikma#43`): Exact Quotient, Coarsening Purity Reversal, & Discrete Rate-Distortion Theory

### Stage A $\to$ B Bare-Operator Strip
Let $\mathcal{X}$ be a finite corpus of expressions across languages and notational traditions, $\mathcal{T} = \{T_1, \dots, T_m\}$ a task suite, $\sim_L$ translation equivalence, and $\rho : \mathcal{X} \to \mathcal{Y}$ any representation map (`raw tokens`, `morph/root coarsened`, `concept hypergraph C`, or `selective (C, R)`), partitioning $N$ labeled samples into fibers $F_y = \rho^{-1}(y)$ with class counts $n_{y,a}$ and total size $n_y = \sum_a n_{y,a}$.

### New `N2` Theorems (Verified Exact in `Suite 1`)
1. **T1.1 — Minimal Sufficient Conceptual Quotient & No-Universal-Core Theorem (`N2`):**
   - A representation $\rho$ admits zero-error decoders on $\mathcal{T}$ **iff** $\ker(\rho) \subseteq \ker(\mathcal{T})$ (functorial factoring through $\mathcal{X}/\ker(\mathcal{T})$).
   - If $\mathcal{T}_{\text{conc}}$ respects translation ($\sim_L \subseteq \ker(\mathcal{T}_{\text{conc}})$) while $\mathcal{T}_{\text{surf}}$ contains at least one quotation/wordplay pair ($x_1 \sim_L x_2$ with $T_{\text{surf}}(x_1) \neq T_{\text{surf}}(x_2)$), then **NO translation-invariant representation $\rho$ is zero-loss on $\mathcal{T}_{\text{conc}} \cup \mathcal{T}_{\text{surf}}$**.
   - **Split-Residual Minimax Optimality (Arm D):** Pairing $C^* = \mathcal{X}/\ker(\mathcal{T}_{\text{conc}})$ with a fiber-indexed residual $R^*$ strictly attains the minimum conceptual state count $|C^*(\mathcal{X})|$ on $\mathcal{T}_{\text{conc}}$ while achieving $0$ error on $\mathcal{T}_{\text{surf}}$ at minimum fiber bit-width $\max_c |T_{\text{surf}}((C^*)^{-1}(c))|$.
2. **T1.2 — Exact Bayes-Risk Excess & Coarsening Purity Reversal Theorem (`N2` — Algebraic Bedrock of `AUDIT-091-V2`!):**
   - Every decoder (deterministic or randomized) on $\rho$ incurs at least $E_{\min}(\rho) = N - \sum_y \max_a n_{y,a}$ errors, and any coarsening $\rho_2 = g \circ \rho_1$ obeys $E_{\min}(\rho_2) \ge E_{\min}(\rho_1)$.
   - Decompose total Rényi-2 collision numerator $C_2^{\text{num}}(\rho) = \sum_y n_y^2$ into **true same-answer overlap** $W(\rho) = \sum_{y,a} n_{y,a}^2$ plus **Gini false-merge numerator** $G(\rho) = \sum_y \sum_{a \neq b} n_{y,a} n_{y,b} \ge 0$ (zero iff $\rho$ is zero-loss!).
   - Merging any two fibers $y_1, y_2$ satisfies the **exact integer conservation law**:
     $$\Delta C_2^{\text{num}} = 2 n_{y_1} n_{y_2} = \underbrace{2 \sum_a n_{y_1,a} n_{y_2,a}}_{\Delta W \ge 0} \;+\; \underbrace{2 \sum_{a \neq b} n_{y_1,a} n_{y_2,b}}_{\Delta G \ge 0}.$$
   - Define **exact collision purity** $\Pi(\rho) = W(\rho) / C_2^{\text{num}}(\rho) \in (0, 1]$. Then merging $y_1, y_2$ **strictly drops purity** ($\Pi(\rho_2) < \Pi(\rho_1)$) **if and only if**:
     $$W(\rho_1) \cdot \Delta G \;>\; G(\rho_1) \cdot \Delta W.$$
   - **Simpson Coarsening Reversal Witness (`Suite 1` exact):** Merging $(3A, 0B)$ with $(1A, 3B)$ simultaneously increases total overlap $C_2^{\text{num}}: 25 \to 49$ ($\Delta C_2 = +24$) **AND** true-paraphrase overlap $W: 19 \to 25$ ($\Delta W = +6 > 0$), while **strictly dropping purity** $\Pi: 19/25 \to 25/49$ (`342 > 36`) and **tripling Bayes error** $E_{\min}: 1 \to 3$!
3. **T1.3 — Exact Zero-Log Discrete Rate-Distortion Frontier (`N2`):**
   - On any $N$-item task with sorted answer-class multiplicities $c_1 \ge c_2 \ge \dots \ge c_M$, EVERY representation with at most $K$ distinct states incurs at least $D^*(K) = \sum_{j=K+1}^M c_j$ errors (since the union of per-fiber majority classes has cardinality $\le K$), and $D^*(K)$ is **tight** (verified exhaustively across all $K \in \{1..4\}$ on `[5, 3, 2, 1]` giving $D^* = [6, 3, 1, 0]$).
4. **Measured 4-Representation Matrix on `CLCI-v2` Prototype (`69` items, `12` languages `akk/ar/cjk/egy/el/en/ja/qu/sa/sw/vi/zh`, `14` traditions/domains, `0` world/`0` family/`0` surface leakage, Swahili WITH negation `ha-`, role-swap, & quotation controls defeating `Ctrl-4`):**

| Representation | States $K$ | $C_2^{\text{num}}$ (Raw Overlap) | $W^{\text{num}}$ (True Overlap) | $G^{\text{num}}$ (False Merge) | Purity $\Pi = W/C_2$ | $E_{\min}$ | Bayes Acc |
|---|---:|---:|---:|---:|---:|---:|---:|
| `rep0_raw_tokens` | 69 | 69 | 69 | 0 | `1` (100.0%) | 0 | `1` (100.0%) |
| `rep1_morph_root_coarsened` | **31** | **209** (highest!) | 117 | **92** | `117/209` (56.0%) | **25** | `44/69` (63.8%) |
| `rep2_armB_invariant_only` | **31** | 189 | 181 | 8 | `181/189` (95.8%) | 4 (quotes only) | `65/69` (94.2%) |
| `rep3_armD_selective_residual` | **35** | 181 | 181 | **0** | **`1` (100.0%)** | **0** | **`1` (100.0%)** |

   **Key empirical punchline:** At **identical state budget $K = 31$**, `morph/root` coarsening scores HIGHER raw overlap (`209` vs `189`) while suffering **$6.25\times$ more Bayes errors (`25` vs `4`)**; selective residual (`Arm D`) restores `0` errors (`69/69`) with `49.3%` fewer states than raw tokens (`35` vs `69`) and only `8/69` (`11.6%`) selective residual fetches!

---

## 3. Pillar 2 (`#70` Andean *Khipu*): Locke Bijection, Laminar $d_{\min}=2$ Wall, & Attested 2D Band $\times$ Color SEC-DED Product Code

**Law-5 Primary-Source Grounding:** Locke (1923) mixed-knot positional decimal codec (`E=1`, `L=2..9`, `S=1..9`, interior `empty=0`, knotless cord = `0`); Ascher & Ascher (1981) pendant-span sums, color-class sums, double-sums (`2 × sum`), top cords, matching pairs; Ascher (2005) spin/ply uniformity; Urton–Brezine (2005) Puruchuco 3-level archive; Medrano–Khosla (2025) 650-khipu Open Khipu Repository statistics. Coding-theoretic distances are explicitly labeled modern algebraic consequences of attested integer sum constraints (zero claim of intentional Hamming-code engineering or phonetic decipherment).

### New `N2` Theorems (Verified Exact in `Suite 2`)
1. **T2.1 — Locke Mixed-Knot Codec Bijection & Interior-Zero / Delimiter Dichotomy (`N2`):**
   - `locke_encode : Nat -> KnotCord` and `locke_decode : KnotCord -> Nat` form an **exact bijection** between $\mathbb{N}$ and valid Locke knot strings (verified on `2,007` integers `0..2000 + {9999..999999}`, `6` illegal knot grammars rejected). Unlike *Yupana*'s redundant `{1,2,3,5}` masks, every $n \in \mathbb{N}$ has a **unique** canonical Locke spelling.
   - Deleting any interior `empty` tier strictly reduces the decoded value (`285/285` interior-zero cases verified), whereas inserting a knotless `0` delimiter cord leaves every sum unchanged — proving formally that delimiter/color metadata cannot be reconstructed from integer sums alone.
2. **T2.2 — Universal Laminar Sum-Tree Obstruction (`d_min = 2`) vs. Aligned-Copy Lift (`N2`):**
   - For ANY rooted laminar sum tree (arbitrary depth, arbitrary branching, with ANY number of same-support duplicate top cords and $m$-scaled double-sums), every single-leaf error $\delta \neq 0$ triggers a nonzero syndrome on every ancestor, **yet** any two siblings sharing a lowest sum-parent admit the canceling error $(+\delta, -\delta)$ with identically zero syndrome across ALL laminar checks (`d_min = 2`; exhaustive `3^6 - 1 = 728` check confirms `band_only = 2`, `band + dup_top + double_sum = 2`, `band + aligned_copy = 3`, `band + dup_top + aligned_copy = 4`). Sibling localization is impossible in any 1D laminar tree.
3. **T2.3 — Attested Ascher 2D Band $\times$ Color Cross-Check Product Code (`d_sys = 3`, with-grand `d_sys = 4` SEC-DED, `d_ker = 4`, Exact Rank `R + C - 1`) (`N2` — MAJOR NEW DISCOVERY!):**
   - Combining two attested Ascher aggregations — $R$ band totals $B_r = \sum_c x_{r,c}$ AND $C$ color-class totals $K_c = \sum_r x_{r,c}$ (with optional grand total $G = \sum_r B_r = \sum_c K_c$) — yields a universal 2D product code on $R \cdot C$ data cords at only $R + C$ (or $R + C + 1$) check cords instead of $R \cdot C$ duplicate cords:
     - **Universal Linear Rank & *Nikkassu* Syzygy:** Over BOTH $\mathbb{Q}$ and $\mathbb{F}_2$, the $(R+C) \times (RC)$ incidence matrix has exact rank **$R + C - 1$** with **1-dimensional global syzygy** $\sum_r B_r - \sum_c K_c = 0$ (verified across `2×2, 2×3, 3×3, 3×4, 4×6, 6×2`). Adding an Ascher double-sum (`2 × band`) adds **0** to $\mathbb{F}_2$ parity rank (separating integer ledger algebra from binary parity!).
     - **Sharp Distance Dichotomy (Exhaustive `3^9 - 1 = 19,682` vectors on `3×3` + Universal Proof for all $R, C \ge 2$):**
       - *Without grand-sum cord:* exact systematic distance **$d_{\text{sys}} = 3$** (unique single-error correction across ALL $RC + R + C$ data+check cords!) and data-kernel distance **$d_{\text{ker}} = 4$** (`144/144` weight-2 AND `672/672` weight-3 data errors detected; minimal undetectable data errors are ONLY the $\binom{R}{2}\binom{C}{2} \cdot 2$ alternating $2\times 2$ rectangles — `18` on `3×3`!).
       - *With attested grand-sum cord $G$:* exact systematic distance **$d_{\text{sys}} = 4$ (full SEC-DED across ALL $RC + R + C + 1$ data, band, color, and grand cords!)**, with **`16/16` unique single-cord syndrome localization** on `3×3 + grand`!
     - **Direct Bridge to `bayt-al-hikma#43` (Color-Erasure Collapse):** On `12` alternating cords (`6` bands $\times$ `2` colors, red=`44`, yellow=`40`), treating cord color as "discardable expression residual $R$" collapses $d_{\text{sys}}: 4 \to 2$, drops unique 1-error localization from **`12/12` (`100%`) to `0/12` (`0%`)**, and creates **`98` colliding 6-subsets** (`126` all-size subsets) summing to `44`!

---

## 4. Pillar 3 (`#70` Andean *Tupu–Chakana*): Radon–Nikodym Distortion, $B_1(k)$ Ising Wall, & $\mathbb{Z}[\sqrt{2}]$ Conformal Lattice

**Law-5 Separation:** Agricultural *tupu* = attested yield-normalized subsistence partition (Rostworowski, Murra; distinct from colonial itinerary road *tupu*). Stepped-cross $B_1(k)$ and concentric $45^\circ$-rotated squares = exact geometric models; $\mathbb{Z}[\sqrt{2}]$ is explicitly presented as the exact algebraic ring of nested $45^\circ$ squares/octagonal symmetry, NOT claimed as an attested Inca algebraic treatise.

### New `N2` Theorems (Verified Exact in `Suite 3`)
1. **T3.1 — *Tupu* Radon–Nikodym Equal-Yield Quantile Partition & AM–HM Translation-Distortion Identity (`N2`):**
   - For ANY positive step density $\rho_1, \dots, \rho_m > 0$ across $m$ ecological floors, exact rational equal-yield quantile knots $0 = x_0 < \dots < x_m = 1$ exist uniquely in $\mathbb{Q}$ with $\int_{x_{j-1}}^{x_j} \rho = W/m$ (verified exact on `andean_3floor_10_4_1` $\to [0, 1/6, 1/3, 1]$, `dual_zone_10_1` $\to [0, 11/40, 1]$, `four_floor_12_6_3_1` $\to [0, 11/96, 11/48, 7/16, 1]$).
   - **Exact Cleared-Integer AM–HM Distortion Law:**
     $$\Bigl(\sum_{j=1}^m \rho_j\Bigr)\Bigl(\sum_{j=1}^m \frac{1}{\rho_j}\Bigr) - m^2 = \sum_{1 \le j < k \le m} \frac{(\rho_j - \rho_k)^2}{\rho_j \rho_k} \ge 0$$
     (strictly positive iff ecological floors have non-uniform yield: `45/4` on `(10,4,1)`, `81/10` on `(10,1)`, `113/6` on `(12,6,3,1)`, `0` on `(5,5,5)`). **Bridge to `#43`:** Flattening *tupu* into a constant Euclidean colonial unit erases a strictly positive Radon–Nikodym invariant!
2. **T3.2 — Stepped-Cross $B_1(k)$ Exact Invariants & Universal Ising $\mathrm{Pal}_1$ Log-Concavity Gap (`N2`):**
   - For EVERY $k \ge 1$, the $\ell_1$ stepped-cross ball $B_1(k) \subset \mathbb{Z}^2$ has exact $|V| = 2k^2 + 2k + 1$ (always odd $\implies$ **zero domino tilings for all $k \ge 1$**, separating it universally from the Aztec diamond $|V| = 2n(n+1)$), $|E| = 4k^2$, boundary perimeter $4(2k+1)$, and degree histogram $\{1: 4,\, 2: 4(k-1),\, 3: 0,\, 4: 2k^2 - 2k + 1\}$.
   - **Universal Exact Ising $\mathrm{Pal}_1$ Obstruction:** Because degree 3 never occurs ($a_2 = a_3 = |B_1(k-1)|$), weak log-concavity of $\mathrm{Pal}_1(B_1(k))$ fails for EVERY $k \ge 1$ with exact closed-form negative gap:
     $$k = 1:\; a_1^2 - a_0 a_2 = -4; \qquad \forall k \ge 2:\; a_2^2 - a_1 a_3 = -4(k-1)(2k^2 - 2k + 1) < 0$$
     (verified exact for $k = 1..15$: `-4, -20, -104, -300, -656, ..., -23576`).
3. **T3.3 — $45^\circ$ Conformal Doubling, Octagonal $\mathbb{Z}[\sqrt{2}]$ Crystallographic Obstruction, & 4-Tradition Pell-Silver Unification (`N2`):**
   - The $45^\circ$ Gaussian lattice map $T(x,y) = (x - y, x + y)$ satisfies $\|T(v)\|^2 = 2\|v\|^2$, images onto the exact index-2 even-parity sublattice $u \equiv v \pmod 2$, satisfies $T^2(x,y) = (-2y, 2x)$, and preserves discrete harmonicity identically via the rotated 5-point Laplacian $\Delta_4(f \circ T) = (\Delta_{\text{diag}} f) \circ T$ (`169/169` grid points verified on a generic cubic).
   - **Octagonal Crystallographic Restriction (3-line Cayley-Hamilton proof!):** Over $\mathbb{Z}$, **NO** matrix $M \in \mathrm{SL}_2(\mathbb{Z})$ satisfies $M^4 = -I_2$ (exact 8-fold rotation), because $(M^2 + I)^2 = t^2 M^2$ forces $(t^2 - 2) I_2 = 0$, impossible since $2$ is not a square in $\mathbb{Z}$ (exhaustively confirmed: `0/14,641` in $[-5,5]^4$). Promoting the coordinate ring to $\mathbb{Z}[1/\sqrt{2}] \subset \mathbb{Q}(\sqrt{2})$ unlocks exact 8-fold rotation $R_{45} = \frac{1}{\sqrt{2}}\begin{pmatrix}1 & -1 \\ 1 & 1\end{pmatrix}$ with $\det = 1$, $\mathrm{tr} = \sqrt{2}$, $R_{45}^4 = -I_2$, $R_{45}^8 = I_2$.
   - **4-Tradition Bare-Operator Unification:** $(1 + \sqrt{2})^n = Q_n + P_n\sqrt{2}$ (`Q_n^2 - 2 P_n^2 = (-1)^n`, verified $n = 0..16$) is the EXACT same bare operator across (i) Greek Quadrivium (Theon side-and-diagonal recurrence), (ii) Sanskrit *Śulbasūtras* (Baudhāyana $n=8 \implies 1 + \frac{1}{3} + \frac{1}{12} - \frac{1}{408} = \frac{577}{408}$, $577^2 - 2\cdot 408^2 = +1$), (iii) *Riyāḍiyyāt* octagonal *girih* / Abū al-Wafāʾ square doubling, (iv) *Chakana* concentric $45^\circ$-square scaling, AND (v) our own `math0#673` conformal half-mass unit $\alpha_* = \sqrt{2} - 1 = (1 + \sqrt{2})^{-1}$.

---

## 5. SOP-27 T1–T4 False-Bedrock Sieve & Law-5 `N0` Quarantine

| Target / Claim | Tier / Verdict | Exact Technical Finding |
|---|---|---|
| New-Age *Chakana* "sacred $\pi$", "golden ratio", or Cartan $D_4 = \mathfrak{so}(8)$ | **`N0` KILLED** | Zero primary metrology; $\|\mathrm{Dih}_4\| = 8 \neq 192 = \|W(D_4)\|$ (spelling collision, not homomorphism). |
| "*Chakana* = Aztec diamond" or "Cobo 328 *huacas* proves sidereal clock" | **`N0` KILLED** | $\|V(B_1(k))\| = 2k^2+2k+1$ odd (0 domino tilings) vs Aztec $2n(n+1)$ even; $328 = 85+78+85+80$ is a sum, $9+9+9+15=42$ breaks $D_4 \times C_3$. |
| "*Khipu* = Hamming code" or "S/Z chirality = per-cord parity bit" | **`N0` KILLED** | Ascher (2005): spin/ply uniform across cords; disjoint 1D bands stay $d_{\min}=2$ regardless of check count. |
| **Live Self-Catch:** "2D Band+Color code without grand cord has $d_{\text{sys}} = 4$" | **T2 REFINED** | Exhaustive $3^9-1$ oracle caught $d_{\text{sys}} = 3$ without grand cord (single data+row+col flip = weight 3!) vs. **$d_{\text{sys}} = 4$ WITH grand cord $G$** AND **$d_{\text{ker}} = 4$ on data cords**. |
| "Raw overlap / Jaccard measures semantic survival" (`bayt#43`) | **T1 REFUTED** | On `CLCI-v2` at $K=31$, `morph/root` has higher raw $C_2$ (`209` vs `189`) but $6.25\times$ worse Bayes error (`25` vs `4`); proved universally by $\Delta C_2 = \Delta W + \Delta G$. |

---

## 6. `Moissanite-Labs/kernels#103` & `#128` Delta vs. `#130/#131/#132` (`<=10` Lines)

1. **`kernels#103` (`#issuecomment-8278653332` + audit `#8281849047`):** **NOT answered by `#130/#131/#132`** (`#130` = skip-DAG/E8 score checks; `#131` = GPU quat-RNS + E8 kernels; `#132` = `rol_k` SRAM swizzles — zero `#103` conceptual-invariance arms!).
2. Prior CPU prototype `e2e_cost_profiler.py` received **`DO_NOT_PROMOTE`** due to 4 blocking defects: separate 220-row hand-lexicon fixture (not `#43`'s shared fixture), 5 identical seeds $\implies$ Holm $p = 0.15625 > 0.05$, `correction` parser bug (`5/10`), and Swahili `Ctrl-4` (`15/15` via surface match because Swahili lacked negation/role-swap pairs) + unreadable `RAPL`.
3. **Verdict for `#103`:** **STILL OPEN** for an encode+core+residual+decode full-cost CPU benchmark strike anchored directly on ONE shared three-level-disjoint `#43` fixture (using our Swahili negation+role-swap pairs, fixed correction parser, and paired-world exact permutation/sign tests across $\ge 10$ independent worlds/seeds!).
4. **`kernels#128` (audit `#8281847735`):** **PARTIALLY answered by open PR `#131`**, which closed the Hurwitz quaternion encode/decode fusion wall (`9`-ch 64-bit exact cold E2E `N=1024`: `8.088 ms` [`0.365` enc / `7.259` GEMM / `0.575` epil], `5.17x` vs unfused, `15.75x` vs FP64; `1`-ch mod `241`: `0.948 ms`, `5.17x` vs FP32).
5. **Verdict for `#128`:** **STILL OPEN** on the remaining `#128` algebras (`R` negative control, `Dirac Cl(1,3)`, `Cl(0,6)`, `Zorn mod 256`) + fixing the 5 `#8281847735` HOLD bugs (independent wide-`int` oracle for $N > 64$, filtering `exact=false` Ozaki FP64 rows from `speedups()`, per-stage H2D/cast/GEMM/D2H split, `K signed 32767` vs `8256` taxonomy mismatch, and `zorn 512` transfer regret).

---

## 7. `SOP-22` Forward Unlocks (`U-1..U-5`) & Phase-2 Routing (`ESCALATE_TO_PROVER` / `HOLD_NO_PR`)

- **Routing Verdict:** **`ESCALATE_TO_PROVER` (Phase-2 Pure-`Init` Lean 4.37.1 + Shared Benchmark Study for `Foundation-0/bayt-al-hikma`, referencing `#43` and closing `#70` Khipu + Tupu–Chakana — ZERO duplication with `#44` or `#47`!)**; strict **`HOLD_NO_PR`** on all 3rd-party upstream repos (`SOP-23`).
- **Exact Phase-2 Pure-`Init` Lean 4.37.1 Blueprint (`~30–36` new universal theorems, 0 Mathlib, 0 overlap with `#44`/`#47`):**
  - **Pillar 1 (`bayt#43` Conceptual Invariance & Rate-Distortion, ~10 thms):** Minimal sufficient quotient factoring iff, No-Universal-Core impossibility, Split-Residual minimax theorem, universal Bayes-error coarsening monotonicity, exact integer conservation $\Delta C_2 = \Delta W + \Delta G$, Coarsening Purity Reversal iff ($W_1 \Delta G > G_1 \Delta W$) + Simpson witness, exact discrete Rate-Distortion frontier $D^*(K) = \sum_{j>K} c_j$.
  - **Pillar 2 (*Khipu* 2D Ledger Code, ~10 thms):** Locke mixed-knot `encode`/`decode` bijection + canonical uniqueness + interior-zero omission strict drop, universal laminar $d_{\min}=2$ sibling-canceling obstruction (invariant under arbitrary duplicate top cords & double-sums), universal 2D Band $\times$ Color code: exact global *nikkassu* syzygy, exact 1-error localization for ALL $R, C \ge 2$, $d_{\text{ker}} = 4$ (all weight 1, 2, 3 data errors detected, $2\times 2$ rectangle exact witness), $d_{\text{sys}} = 3$ (no grand) vs. **$d_{\text{sys}} = 4$ SEC-DED (with grand cord $G$)**, double-sum $\mathbb{F}_2$-vanishing theorem, and color-erasure localization collapse.
  - **Pillar 3 (*Tupu–Chakana* Conformal Lattice, ~10 thms):** Universal cleared-integer AM–HM Radon–Nikodym distortion identity + equality iff constant yield, exact $B_1(k)$ vertex/edge/perimeter/degree-histogram formulas & universal odd parity (zero domino tilings for all $k \ge 1$), universal Ising $\mathrm{Pal}_1$ gap $-4(k-1)(2k^2-2k+1) < 0$, $45^\circ$ Gaussian doubling norm/parity/rotated-Laplacian theorem, 3-line Cayley-Hamilton proof of $M_2(\mathbb{Z})$ 8-fold rotation impossibility vs. $\mathrm{SO}_2(\mathbb{Z}[1/\sqrt{2}])$ realization, and 4-tradition Pell-Silver unit ladder $(1+\sqrt{2})^n$ with Baudhāyana $577/408$.
- **Forward Unlocks (`U-1..U-5`):**
  - **`U-1` (Unified `bayt#43 -> weft#104 -> kernels#103` Shared Fixture Strike):** Scale `CLCI-v2` to $\ge 200$ items with $\ge 12$ independent unseen worlds per split (including Swahili negation + role-swap + quotation) so `weft#104` and `kernels#103` consume ONE single SHA-256-pinned fixture and clear Holm $p_{\text{adj}} \le 0.05$ cleanly (or honestly falsify Arm D!).
  - **`U-2` (2D Khipu Product Codes $\to$ Hardware/KV-Cache Integrity):** Attested Ascher 2D Band $\times$ Color + Grand sum is structurally identical to a lightweight integer SEC-DED product code ($O(\sqrt{N})$ check overhead, zero XOR hardware, pure integer adders) usable for exact INT8/RNS activation & ledger checksums in `kernels#128`.
  - **`U-3` (Exact Coarsening Purity Metric for Tokenizer Evaluation):** Replace raw Jaccard/compression-ratio tokenizer diagnostics with the exact rational pair `(Bayes_acc, Purity = W / C2)` to detect rasm/BPE semantic collisions before training.
  - **`U-4` (*Tupu* Adaptive Quadrature & Quantization Bins):** Exact rational equal-mass quantile meshes apply directly to non-uniform weight quantization grids in `siliquant` / `kernels`, replacing uniform bin spacing with exact density-balanced cells.
  - **`U-5` (Octagonal $\mathbb{Z}[1/\sqrt{2}]$ Fast Conformal Rotations):** The $45^\circ$ doubling operator $T(x,y)=(x-y,x+y)$ gives an exact multiplier-free (shift-and-add!) $45^\circ$ conformal transform on integer lattices, extending Walsh–Hadamard `H_4`/`H_8` rotations to exact 8-fold discrete symmetries.
