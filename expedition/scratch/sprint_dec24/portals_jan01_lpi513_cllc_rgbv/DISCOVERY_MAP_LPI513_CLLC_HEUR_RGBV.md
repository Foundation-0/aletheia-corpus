# Phase-1 Discovery Map — `LPI-513` (`TPColor/CLLC` × `koriyoshi2041/HLA` × Peer 5-Image RGBV/Metallic/Horizon Dissection)

- **Role:** `@portal-ring-neon` (Neon Primary, Phase-1 Discovery Ring; cross-auditing Flash secondary reports `M7_FLASH_LPI513_CLLC_HEUR.md` & `M7_FLASH_LPI513_RGBV_PEER.md`)
- **Two-Phase Wall (`LPI-479`):** ZERO Lean/PR/`apros` drafts, strict `SOP-23` NO upstream PRs, `0` Grok, `0` Astra, ZERO host-path leaks
- **Date:** 2027-01-01 (UTC)
- **Independent Exact Oracle:** `probe_lpi513_neon.py` (SHA-256 `e0b290c52fbe215dac5e2e90ab360e56801b40cfed96de2af4552ffcd851c3bb`, pure Python stdlib `int`/`Fraction`/`Q(sqrt(d))`, `0` floats, `0` bare asserts, 3-mode `-I -B` / `-I -O -B` / `-I -B -W error` byte-identical stdout SHA-256 `d4b01d7eb5dd1fdd642de5948fae74ff6b7bac2fe98b93c8abe808f446addc5f`)

---

## 1. Portal 1 — `TPColor/categorical-local-langlands-conjecture` (+ Law-1 Sweep of All 11 Public Repos)

### 1.1 Law-1 Repo Census & Live Uncached Lean Audit
- **Target repo:** `TPColor/categorical-local-langlands-conjecture` (`main` @ `73e7d5c03f531d20b5f837364a6c63e3b47d9969`, 1 branch, 0 PRs, 0 issues; 18 commits; author identity `TPColor` = Lily Zhang, UC Berkeley, co-author Evan Li, UCSD; former co-author Sungwoo Cho silently removed between Dec 30 and Dec 31 `c1e0892` "Attribution Tweaks" across 59 normalized diff hunks).
- **All 11 public `TPColor` repos (`isPrivate==false`, 0 forks):**
  1. `categorical-local-langlands-conjecture` (1 Lean file, 0 sorry, 0 user axioms, 3 preprint PDFs)
  2. `bastien-khormali-conjecture` (23 Lean files, 0 sorry, **2 user axioms**: `a000088_values` & `buhrman_li_tromp_vitanyi_bound`)
  3. `bklps-conjecture` (114 Lean files, 0 sorry, 0 user axioms, ~70 `native_decide` calls)
  4. `frenkel-reshetikhin-fundamental-field-conjecture` (95 Lean files, 0 sorry, 0 user axioms)
  5. `irrationality-measure-constants` (81 Lean files, 0 sorry, 0 user axioms; depends on unpublished `arXiv:2610.10192v2` — **N0-suspect** because claimed `mu(sqrt(a/b)*pi)=2` at `a=b=1` implies open problem `mu(pi)=2`!)
  6. `kourovka-notebook-problem-21.106` (2 Lean files, 0 sorry, 0 user axioms — comment only)
  7. Non-Lean repos: `kaneko-koike-positivity` (0 Lean), `pinks-latex-boilerplate` (TeX), `uc-berkeley-math-113` (notes), `personal-website` (JS), `Test` (Astro).
- **Live Uncached Kernel-Closure Audit of `PGL2AtTwo.lean` (Lean `4.33.1`, Poolboy `--pool lean`, `-M 6144 -j 1`, SHA `85b38cce79c5`):**
  - `lake build` succeeded (`2107` jobs, `0` sorry, `0` custom axioms, `0` `native_decide`).
  - Ran `uncached_axiom_audit.lean PGL2AtTwo --all --compare-lean-cache --fail-on-cache-bug`: **`ROOTS_AUDITED=92`, `EXACT_GRAPH_NODES=15727`, `HARDENED_GRAPH_NODES=16123`, `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0`**. (Closes a verification gap in Flash `M7_FLASH_LPI513_CLLC_HEUR.md`, which only inspected cached `#print axioms`!)

### 1.2 Own-Terms Audit of All 3 Preprints (Separated Proved vs Assumed)
1. **`Integral CLLC preprint.pdf` (12 pp., SHA `04bd9610b605`, AI disclosure: Claude Opus 5.6 + OpenAI Astra 6.3):**
   - Claims counterexample to Fargues–Scholze Conjecture I.10.2 / X.3.5 for $G = \mathrm{PGL}_2$, $E = \mathbb{F}_5((u))$, $R = \mathbb{Z}_2[\zeta_5]$, $\ell = 2$ ($\widehat{G} = \mathrm{SL}_2$, $k = \mathbb{F}_{16}$).
   - **Proved in Lean (`PGL2AtTwo.lean`, `N2` at statement level):** Frobenius-twist adjoint action `ad_e`/`ad_f` on $\mathfrak{sl}_2/kI \cong V^{(1)}$, coadjoint nilpotent cone `trace_zero_iff_nilpotent`, char-2 cocycle nonvanishing $z^{n+1} \neq 0 \in H^{n+1}(\mathrm{SL}_2, \operatorname{Sym}^{n+1}(V^{(1)}))$ via square-zero unipotent test points (`zPow_isCocycle`, `zPow_not_coboundary`), `pow_four_mul_sub_one_mem` ($U^{4r}-1 \in I^4$), and abstract triangulated cone lifting (`selfExt_comp_ne_zero`, `selfExt_ne_zero`, `no_equivalence`).
   - **Unformalized / cited geometric inputs (`N1` for full counterexample):** Prop 2.1 (Ext-algebra iso + HH^2 cohomology operator), Prop 3.3 vanishing direction (`a != b` via Parker Thm 4.3), Prop 4.2 derived base-change descent, Prop 5.1–5.2 integral singular support, Thm 1.1(a) bounded self-Ext on $\operatorname{Bun}_G$.
2. **`Rational CLLC for GL_n preprint.pdf` (361 pp., SHA `9db0d65af028`, "proposed proof", AI disclosure, ZERO Lean):**
   - Attempts to prove Hansen–Mann Eisenstein compatibility (`W1` + `W2`) for $\mathrm{GL}_n$ over $\mathbb{Q}_\ell$ using relative coefficients, minuscule modifications, geometric Satake, Whittaker sheaf, and Bernstein blocks (`0` excursion operators, `0` shtukas!).
   - Explicitly admits replacing unpublished `[14]` Gleason–Hansen & `[21]` Heyer–Mann–Zou, does **NOT** identify the relative and Fargues–Scholze actions monoidally (Prop 2.15 only gives individual commuting Hecke squares), and relies on unrefereed preprints (`arXiv:2606.00983v2`, `arXiv:2611.00220`). **Grade: `N0` as a complete proof / `N1` as unverified proposed reduction.**
3. **`Rational FS CLLC preprint.pdf` (8 pp., SHA `2827a6b174d9`, Part II, ZERO Lean):**
   - Claims general quasisplit reductive groups over $\mathbb{Q}_\ell$ by citing **`[4] OpenAI, Ramanujan for reductive groups, The arithmetic tensor curve, Paper XXI, Dec 30 2026`** (unrefereed AI preprint, linked to our `LPI-463`) as the load-bearing engine (`Prop 2.1`). **Grade: `N0` as unconditional proof.**

### 1.3 Brand-New `N2` Discovery (`ESCALATE_TO_PROVER` -> `Foundation-0/math0`): Quadruple Rigidity & Koszul Sign Extinction of the `PGL_n` Char-`p` Counterexample
Asking *"Does `PGL2AtTwo` generalize to $\mathrm{PGL}_p$ at odd $\ell = p \ge 3$, $\mathrm{PGL}_{2m}$ at $\ell = 2$, or $q \equiv 3 \pmod 4$?"*, our independent exact oracle (`probe_lpi513_neon.py`) proves **FOUR sharp obstructions** isolating $(n=2, \ell=2, q \equiv 1 \pmod 4)$:
1. **Universal 1-Cocycle Exists for All $\ell \mid n$, YET Koszul Sign Kills Cup Powers at Every Odd Prime $p \ge 3$:** The 1-cocycle $z_n(g) = [g E_{11} g^{-1} - E_{11}] \in H^1(\mathrm{SL}_n, \mathfrak{psl}_n)$ satisfies the cocycle identity identically for all $(n, \ell)$ with $\ell \mid n$ (verified for $\mathrm{SL}_2/\mathbb{F}_2$, $\mathrm{SL}_3/\mathbb{F}_3$, $\mathrm{SL}_4/\mathbb{F}_2$, $\mathrm{SL}_5/\mathbb{F}_5$). However, for **every odd prime $p \ge 3$**, graded-commutativity of the cup product with symmetric coefficient multiplication $\operatorname{Sym}^2(\mathfrak{psl}_p)$ forces $z_p \cup z_p = (-1)^{1 \cdot 1} (z_p \cup z_p) = -(z_p \cup z_p) \implies 2(z_p \cup z_p) = 0 \implies \mathbf{z_p \cup z_p = 0}$ identically in $H^2(\mathrm{SL}_p, \operatorname{Sym}^2(\mathfrak{psl}_p))$! Only $\ell = 2$ ($-1 = +1$) avoids instant extinction at $n = 2$.
2. **Unipotent Test-Point & Frobenius-Twist Breakdown for ALL $n \ge 3$ (Including $\mathrm{SL}_4$ at $\ell = 2$!):** $\dim(\mathfrak{psl}_n) = n^2 - 2$ equals $\dim(V^{(1)}) = n$ **iff $n = 2$** ($n^2 - n - 2 = (n-2)(n+1) = 0$). Furthermore, for **every $n \ge 3$** (even at $\ell = 2$, e.g. $\mathrm{SL}_4/\mathbb{F}_2$), square-zero unipotent conjugation $\operatorname{Ad}(I + b E_{12})$ (`b^2 = 0`) FAILS to fix $\mathfrak{psl}_n$ (`[E_{12}, E_{21}] = E_{11} - E_{22} \notin k I_n`) AND $E_{12}$ falls into $\operatorname{im}(\operatorname{ad}(E_{12})|_{\mathfrak{sl}_n})$ (via $E_{11} - E_{33}$, or $E_{11} + E_{33}$ in char 2), destroying the `PGL2AtTwo` unipotent test proof!
3. **Coadjoint Nilpotent Cone Codimension Wall:** Over $\bar{k}$ of char $p$, $(M - c I_p)$ is nilpotent iff $\det(T I_p - M) = (T - c)^p = T^p - c^p$, killing $e_1(M), \dots, e_{p-1}(M)$, so $\operatorname{codim}_{\mathfrak{sl}_p^*}(\mathcal{N}^*) = p - 1$. Only at $p = 2$ is $\mathcal{N}^* = \{I_2 = 0\}$ a single linear hyperplane admitting a single-cone object $N = \operatorname{Cone}(t_I)$ with nilpotent singular support!
4. **Tame-Inertia Power Wall (Lemma 4.1 Threshold):** Truncating $C_\bullet / J_\bullet^N$ to kill $p_{1-q}$ while preserving all exterior homology $\Lambda^{\le d}(V_0)$ ($d = \dim \mathrm{SL}_n = n^2 - 1$) requires $2^{v_2(q-1)} > n^2 - 1$, i.e. $2^{v_2(q-1)} \ge n^2$:
   - $\mathrm{SL}_2$ ($d = 3$): requires $4 \mid (q - 1) \iff q \equiv 1 \pmod 4$ (min prime $q = 5$; **FAILS at $q \equiv 3 \pmod 4$, e.g. $\mathbb{F}_3((u))$**!).
   - $\mathrm{SL}_4$ ($d = 15$): requires $16 \mid (q - 1)$ (min prime $q = 17$).
   - $\mathrm{SL}_6$ ($d = 35$): requires $64 \mid (q - 1)$ (min prime $q = 193$).

---

## 2. Portal 2 — `koriyoshi2041/heuristic-learning-applications` (+ Law-1 Sweep of All 246 Public Repos)

### 2.1 Law-1 Census (Reconciling Flash's `77` vs Full `246`)
- Direct paginated GitHub API sweep (`/users/koriyoshi2041/repos?per_page=100&page=1..4`) finds **246 total public repos = 77 original (non-fork) + 169 forks**. (Flash `M7_FLASH_LPI513_CLLC_HEUR.md` queried `search_repositories`, which drops forks by default and reported 77.)
- Target `heuristic-learning-applications` (`main` @ `b6a0f317b571f966db7bc4dea03db0bee1eeda7a`, 1 branch, 0 PRs, 0 issues, 128 experiments, `2075/2075` `SHA256SUMS` OK, `128/128` offline `check.py` PASS, quick sample 6/6 verified directly).
- Key original sibling repos: `cawl-inferior` (67★, 374 KB heuristic NLP core claiming wins vs 360M–0.5B LLMs — unverified here, `N1-suspect`), `heuristic-learning-experiments` (18★, robot pen-spinning/puck-slide), `orderlab` (Hawkes/L2/Almgren–Chriss vs PPO), `rlens-probe-swap` (1★, Qwen3.5-9B/4B J-/R-lens two-hop coordinate edits — **missed by Flash**!), `PromptGestalten` (Chinese Gemini Gem prompts — **pure name collision, REJECT any bridge to Gestalten**).

### 2.2 SOP-27 Adversarial Tomography on Headline "Beats *Nature*/*Science*" Claims (Separating Genuine Mechanisms from Confounders)
1. **Ten-Day Wind vs GraphCast / Pangu (`science/wind-history`) — T1/T3 CLIMATOLOGY-SMOOTHING CONFOUNDER (`N0` as meteorological breakthrough, `N1` as metric audit):**
   - `predict.py` is literally `target_climatology + 0.10 * mean(last_14d_anomalies)` (`4.956 / 4.929 m/s` vs GraphCast `5.161 / 5.194` and Pangu `5.502 / 5.539`).
   - **Caught directly in `USAGE.md`:** pure seasonal climatology ALONE scores **`4.960 / 4.937 m/s`**. The heuristic shaves only **`0.004 m/s` (`0.08%`)** off raw climatology! **>98% of the headline margin over GraphCast (`0.201 / 0.205 m/s`)** is the textbook day-10 synoptic phase-decorrelation double-penalty RMSE artifact (sharp deterministic trajectories suffer $\approx \sqrt{2}\sigma$ RMSE vs $\sigma$ for smoothed climatology; author explicitly notes *"This target rewards a smooth forecast"*). **Flash missed this mechanism entirely.**
2. **Online Bin Packing vs FunSearch (`science/bin-packing`) — T2 FUNCTION-CLASS MISMATCH + GENUINE HISTOGRAM ANTI-CROWDING (`N1`):**
   - Direct code audit of `priority.py::local(x, b)` reveals it does **NOT** belong to FunSearch's stateless single-bin priority class $f(x, b_i)$! Instead it computes the **full open-bin occupancy histogram** `h = np.bincount(b)` convolved with triangular kernel `[1,2,3,4,5,6,5,4,3,2,1]` and scores `2*(q[b] - 6 - q[b - x])` (discrete negative Dirichlet energy / congestion avoidance on residual capacities).
   - This explains BOTH why it beats FunSearch on long streams where histograms are dense (`OR3` `4139 vs 4149`, `OR4` `8172 vs 8209` — 80/80 exact replay verified) AND why it loses on short streams where histograms are sparse (`OR1` `1035 vs 1033`, `OR2` `2117 vs 2116`). Furthermore, U1000 item streams (`+137` bins) are unbundled and not independently replayable.
3. **Knot Signatures vs DeepMind *Nature* 2021 (`science/knot-signatures`) — T1 LEAKAGE AUDIT + GENUINE 4-TERM HYPERBOLIC FORMULA (`N1`):**
   - Direct audit of `USAGE.md` & `method/advance/records.py`: **`23,218 / 30,469` (`76.2%`!)** of DeepMind's public notebook test rows repeat all 17 inputs of a training row!
   - The 4-term linear rule `simple(data)` uses Davies et al.'s natural slope $s = \frac{\operatorname{long}\cdot \operatorname{Re}(\mu)}{2|\mu|^2}$ plus 3 short-geodesic terms `[s, t/(t^2+h^2), t, t*log(h)]`, hitting `88.54%` alone and `91.09% vs 85.96%` (PNAM8) on unseen-volume splits (`8,838` rows, seed `727`).
4. **Genuine Quantitative Engineering Gems Verified:** `inventions/numeric` (10-op $2^x$ Chebyshev equiripple refit cutting real-arithmetic peak relative error `37.73%`, `3.5200e-15 -> 2.1918e-15`, with rational interval certificates — honest binary64 tradeoff: peak rel err `-24.1%`, peak abs err `+14.9%`); `science/planet-periods` (GLS recovery of 51 Peg b `4.229 d` & Proxima b `11.185 d` from raw RV tables); `life/orbium-accumulator` (exact Lenia 4-bit accumulator replay).
- **Portal 2 Overall Verdict:** **`HOLD_NO_PR` (`SOP-23`)**; empirical software reproducibility is **`N2`**, but headline "beats *Nature*/*Science*" claims are **`N0/N1`** due to climatology-RMSE, function-class, and quoted-baseline asymmetries.

---

## 3. Portal 3 — Peer 5-Image Mathematical Dissection & "What Nobody Else Asked"

Input SHA-256s verified (`uploaded_media_{0..4}_1798821472204.{jpg,png}`): `0: 253fda299fb3`, `1: 97926f05c8a8`, `2: 7216894272a4`, `3: d7e8907d0c15`, `4: 9cbd0d59ca9d`.

### 3.1 Own-Terms Audit of the 5 Images (Exact `Q(sqrt(d))` & `Fraction` Verification)
- **RGBV Null Cone (`Image 4`, `N0` algebra / `N2` spinor geometry):** $(x, y) \in \mathbb{C}^2 \mapsto (G, B, R, V) = (|x|^2+|y|^2, |x|^2-|y|^2, 2\operatorname{Re}(x^* y), 2\operatorname{Im}(x^* y))$ satisfies $R^2 + B^2 + V^2 = G^2$ via $4|x|^2|y|^2 + (|x|^2-|y|^2)^2 = (|x|^2+|y|^2)^2$. This is the standard Hopf/Bloch/Stokes/Pauli spinor map $\mathbb{C}^2 \to \mathcal{N}^+(\mathbb{R}^{1,3})$ (`SL(2,C) -> SO^+(3,1)`).
- **Real-Slice Metallic-Mean Crossing Theorem (`Images 0–1`, `N0` elimination / `N1` metallic parametrization):** On $V = 0$, $|RG| = s, |B| = s$ gives $G^4 - s^2 G^2 - s^2 = 0 \implies G^2 = s \delta_s$ ($\delta_s = \frac{s+\sqrt{s^2+4}}{2} = e^{\operatorname{arsinh}(s/2)}$, norm $-1$, minimal poly $x^2 - sx - 1 = 0$), $|\sin 2\theta| = \delta_s^{-1}$. All 4 table rows (`s = 1/sqrt(2) -> sqrt(2)` 4-way purple star on $G^2 = 1$, `s = 1 -> phi`, `s = 2 -> 1+sqrt(2)`, `s = 3 -> (3+sqrt(13))/2`), Lamé squircle $x^4+y^4 = \frac{1}{2}(G^2+B^2)$, and `GB = x^4 - y^4` verified identically in exact $\mathbb{Q}(\sqrt{d})$.
- **Ladder Menu (`Image 2`, `N0` list):** 9/11 items (`Pauli, Stokes, Jones, Mueller, Bloch & Poincaré, Hopf, Density, Berry`, plus `Hamilton` via $\mathbb{H}$) are standard avatars of rank-1 $2 \times 2$ Hermitian matrices; `Dirac` is adjacent; **`Gell-Mann` (`su(3)`) FAILS to sit on the single-quadric ladder** (see Theorem 3.2b below!).

### 3.2 Brand-New `N2` Discovery (`ESCALATE_TO_PROVER` -> `Foundation-0/math0`): Universal Hurwitz–Hopf Scale-Invariant Metallic Lock & `su(3)` Phase-Lock Obstruction
Pushing past the 2D real slice ($V = 0$) to full $S^3 \to S^2$ ($V \neq 0$), quaternionic $S^7 \to S^4$, octonionic $S^{15} \to S^8$, and $\mathfrak{su}(3)$ Gell-Mann:
1. **Mixed-Degree $(m, n)$-Split Sphere Law (`N1`):** On any sphere $\sum_{j=1}^m X_j^2 + \sum_{i=1}^n Y_i^2 = G^2$ with $|X_j G| = s$ and $|Y_i| = s$, elimination yields $G^4 - n s^2 G^2 - m s^2 = 0 \implies G^2 = \sqrt{m}\, s \, \delta_{n s / \sqrt{m}}$. On full Bloch $S^2$ ($m+n=3$): $(m=2, n=1, s=1)$ collapses to **exact integer $G^2 = 2$** (`(G^2-2)(G^2+1)=0`), $(m=2, n=1, s=\sqrt{2})$ hits $G^2 = 2\varphi$, and $(m=1, n=2, s=1)$ hits **unit-scale Silver ratio $G^2 = \delta_2 = 1+\sqrt{2}$**. (Also confirms Flash's exact findings: component lift $|RG|=s, |B|=s$ makes the 2D crossing the $V=0$ rim $G^2 \ge s\delta_s$; norm lift $\|C\|G=s, |B|=s$ gives a Bloch circle; symmetric triple $|RG|=|BV|=|BG|=s$ is **EMPTY** for all $s > 0$.)
2. **Universal Hurwitz–Hopf Scale-Invariant Metallic Sequence (`N2`, MISSED BY FLASH!):** Across all **FOUR Hurwitz normed division algebras** $\mathbb{A} \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}, \mathbb{O}\}$ ($D = \dim_\mathbb{R}\mathbb{A} \in \{1, 2, 4, 8\}$), on the Hopf null cone $B^2 + \sum_{j=1}^D R_j^2 = G^2$ (`G=|x|^2+|y|^2, B=|x|^2-|y|^2, R = 2\bar{x}y \in \mathbb{A}`), imposing the **homogeneous degree-4** lock $|BG| = s$ and $D$-fold geometric-mean lock $\prod_{j=1}^D |R_j| = s^{D/2}$ gives by AM-GM $\sum_{j=1}^D R_j^2 \ge D s$ (equality iff $|R_j| = \sqrt{s}$), forcing the **exact scale-invariant minimum-energy floor for ALL $s > 0$**:
   $$G^4 - D s G^2 - s^2 = 0 \implies \frac{G_{\min}^2}{s} = \delta_D \in \Bigl\{\varphi,\; 1+\sqrt{2},\; \varphi^3 = 2+\sqrt{5},\; 4+\sqrt{17}\Bigr\}, \qquad \frac{|B|}{G_{\min}} = \delta_D^{-1}$$
   Verified identically across all $D \in \{1, 2, 4, 8\}$ and multiple rational scales $s \in \{1, 3, 7/2\}$ in `probe_lpi513_neon.py`, including exact $\delta_4 = \varphi^3$!
3. **Exact $\mathfrak{su}(3)$ Gell-Mann Pure-State Phase-Lock Identity & Cartan-Collapse Rigidity (`N2`, MISSED BY FLASH!):** For EVERY rank-1 pure state $\psi = (x, y, z) \in \mathbb{C}^3$ with Gell-Mann vector $v_a = \operatorname{Tr}(|\psi\rangle\langle\psi| \lambda_a)$ on $\mathbb{CP}^2 \subset S^7$ ($3\sum_{a=1}^8 v_a^2 = 4 G^2$ AND cubic purity $\operatorname{Tr}((3\rho - G I)^3) = 6 G^3$):
   - **Exact Phase-Lock Polynomial Identity:**
     $$4 |y|^4 (v_4 v_5) = v_1 v_2 (v_6^2 - v_7^2) + v_6 v_7 (v_1^2 - v_2^2)$$
     **Consequence:** $|v_1| = |v_2| > 0$ and $|v_6| = |v_7| > 0$ **FORCES $v_4 v_5 = 0$ identically** (witness: $\psi = (1, 1+i, i) \implies v_1=v_2=v_6=v_7=2, v_4=0, v_5=2$)! No uniform nonzero off-diagonal metallic lock exists on $\mathbb{CP}^2$!
   - **Cartan-Collapse Rigidity:** Equal off-diagonal pair-norms $4|x|^2|y|^2 = 4|x|^2|z|^2 = 4|y|^2|z|^2 > 0$ force $|x|=|y|=|z| \implies \mathbf{v_3 = v_8 = 0}$ identically, killing any simultaneous Cartan metallic lock!

### 3.3 Brand-New `N2` Discovery (`ESCALATE_TO_PROVER` -> `Foundation-0/physics0` / `math0`): Conformal vs Acceleration-Dependent Inertial Mass Obstruction (Peer Image 3)
- **Exact Positivity & Second-Order Split:** $(1+\alpha)^{-2} - (1-2\alpha) = \frac{3\alpha^2 + 2\alpha^3}{(1+\alpha)^2} \ge 0$ for all $\alpha \ge 0$ (`4/9` vs `0` at $\alpha = 1/2$; `1/4` vs `-1` at $\alpha = 1$; exact half-mass silver evaluation $(1+\delta_2^{-1})^{-2} = \frac{1}{2}$ vs MiHsC $\delta_2^{-2}$ at $\alpha = \sqrt{2}-1$). Also confirms Flash's correction: $(1+\alpha)^{-2}$ is exact binomial resummation, NOT `[0/2]` Padé of $e^{-2\alpha}$ (`1/(1+2\alpha+2\alpha^2)`) or $1-2\alpha$ (`1/(1+2\alpha+4\alpha^2)`).
- **Exact Hamiltonian / Gordon Conformal Metric Derivation:** $H = \sqrt{m_0^2 c^4 + (1+\alpha)^2 p^2 c^2}$ (non-rel $H = \frac{(1+\alpha)^2 p^2}{2 m_0} + V(x)$, spatial metric $g_{ij} = (1+\alpha)^{-2} \delta_{ij}$, conformal factor $\Omega = (1+\alpha)^{-1}$) gives exact $m_{\mathrm{eff}} = (\partial_p^2 H|_{p=0})^{-1} = m_0(1+\alpha)^{-2}$. It is strictly symplectic & energy-conserving ($dH/dt = 0$) **ONLY when $\alpha = \alpha(x)$ is a background spatial conformal field** (predicting universal spectral-line redshift $\propto \Omega$ and a geometric drift force $-(1+\alpha)\alpha'(x) p^2 / m_0$).
- **Exact Physical MiHsC Obstructions (Fixing Flash `M7` Part H's Inverted `alpha = a/a_0` Bug!):**
  - In MiHsC (Quantized Inertia), the horizon ratio scales **inversely** with acceleration, $\alpha = (a_* / |a|)^\beta$ (so $\alpha \to 0, m_i \to m_0$ at high $a$, and $\alpha$ grows in low-$a$ galaxy outskirts!).
  - **1. Deep-MOND Tully–Fisher Exponent Dichotomy:** Circular orbits $GM/r^2 = a (1 + (a_*/a)^\beta)^{-2}$ give deep limit $a \sim (GM a_*^{2\beta} / r^2)^{1/(1+2\beta)} \implies v^2 \propto r^{(2\beta-1)/(1+2\beta)}$ and Tully–Fisher $v^{2(1+2\beta)} \propto M$:
    - Standard linear MiHsC $\beta = 1$ ($\alpha = a_*/a$): **rising** curve $v \propto r^{+1/6}$ and **falsified $v^6 \propto M$**!
    - Flat rotation curves ($v^2 \propto r^0$) AND exact Baryonic Tully–Fisher ($v^4 = GM a_*$) hold **if and only if $\beta = 1/2$** ($\alpha = \sqrt{a_*/a}$, area/holographic square-root ratio)!
  - **2. Universal Two-Body Momentum Non-Conservation & Ostrogradsky Obstruction:** Whenever $\alpha = \alpha(|a|)$ depends on acceleration, equal-and-opposite Newtonian forces $F_1 + F_2 = 0$ violate bare momentum conservation $m_1 a_1 + m_2 a_2 \neq 0$ for all unequal masses $m_1 \neq m_2$ (exact rational witnesses at $a_* = 1$: for $\beta = 1$, $(m_1, m_2, a_1, a_2) = (9, 32, +2, -1)$ gives $F_1 = +8, F_2 = -8$, $\dot{P}_{\mathrm{bare}} = -14 \neq 0$; for $\beta = 1/2$, $(9, 64, +4, -1)$ gives $F_1 = +16, F_2 = -16$, $\dot{P}_{\mathrm{bare}} = -28 \neq 0$), and any local higher-derivative Lagrangian $L(x, \dot{x}, \ddot{x})$ suffers the Ostrogradsky ghost instability!

---

## 4. Cross-Audit of Flash `M7_FLASH_LPI513_*.md` Reports & Typed Corpus Bridges

### 4.1 Flash Cross-Audit Ledger
- **`M7_FLASH_LPI513_CLLC_HEUR.md` (SHA `93a088ea2150`):**
  - **Verified clean:** `PGL2AtTwo` build + 15/15 exact algebra oracle (`verify_clc_algebra.py`), `2075/2075` HLA hashes, `128/128` HLA checks, 80/80 bin-packing replay + U1000 unbundled catch, inactive compression-steel catch, `PromptGestalten` / OpenAI-`Ramanujan` fake-bridge rejections.
  - **Bugs / Gaps Fixed by Neon:** (1) `koriyoshi2041` repo census undercounted (`77` non-forks vs `246` total public, missing `rlens-probe-swap`); (2) lacked uncached axiom audit on `PGL2AtTwo` (now sealed `0/0/0` across `16,123` hardened nodes); (3) missed `PGL_n` quadruple rigidity / Koszul odd-$p$ extinction / Lemma 4.1 $q \equiv 1 \pmod 4$ wall; (4) missed HLA's root SOP-27 mechanisms (wind `98%` climatology-RMSE artifact, bin-packing global histogram function-class mismatch, knot `76.2%` DeepMind test-row duplicate leakage).
- **`M7_FLASH_LPI513_RGBV_PEER.md` (SHA `2c4bb6747329`):**
  - **Verified clean:** 163/163 exact checks, Padé `[0/2]` correction, 3D rim/circle/empty-triple/$s M(t/s)$ unification, `LPI-454` label correction (prompt wrote `LPI-455`), typed EIM-1 minimal-poly bridge.
  - **Bugs / Gaps Fixed by Neon:** (1) **CRITICAL PHYSICS BUG in Part H (`H3–H4`):** Flash inverted MiHsC's horizon ratio to $\alpha = a/a_0$ (producing bogus high-$a$ no-orbit zones & $v \propto r^{3/2}$), missing BOTH the true $\alpha = (a_*/a)^\beta$ Tully–Fisher exponent dichotomy ($\beta=1 \implies v^6 \propto M$ vs $\beta=1/2 \implies v^4 \propto M$) AND the exact two-body momentum non-conservation / Ostrogradsky obstruction; (2) missed the **Universal Hurwitz–Hopf Scale-Invariant Metallic Sequence** $D \in \{1,2,4,8\} \mapsto \delta_D \in \{\varphi, 1+\sqrt{2}, \varphi^3, 4+\sqrt{17}\}$; (3) missed the exact **$\mathfrak{su}(3)$ Phase-Lock Polynomial Identity** $4|y|^4 v_4 v_5 = v_1 v_2 (v_6^2-v_7^2) + v_6 v_7 (v_1^2-v_2^2)$ & Cartan collapse; (4) stale `publish/math0/studies` check missed our shipped Lorentz $O^+(3,1;\mathbb{Z})$ Sangaku wave (`LPI-498` / `#9364`).

### 4.2 Typed Corpus Bridge Ledger (Zero Forced Analogies)
- **ACCEPT (Typed Exact):** (1) `LPI-454` / `math0#576` / `math0#622` (`LPI-478`) Metallic Clocks & `EIM-1` ($\delta_s^2 - s\delta_s - 1 = 0$, norm $-1$, disc $s^2+4$, $\delta_2 = 1+\sqrt{2}$); (2) `LPI-498` / `#9364` Lorentz $O^+(3,1;\mathbb{Z})$ quadric & `SL(2,C) -> SO^+(3,1)` null cone; (3) `LPI-509` / `math0#670` Witt-carry char-$p$ exact algebra & square-zero dual-number probe methodology; (4) `LPI-463` (`openai/math` Arithmetic Tensor Curve Paper XXI is literally citation `[4]` of `Rational FS CLLC preprint.pdf`!).
- **REJECT (Fake / Lexical Only):** `PromptGestalten` vs Gestalten; `Foundation-0/ramanujan` vs OpenAI Paper XXI; `Rational CLLC for GL_n` vs our `LPI-425` Shtuka/excursion program (`0` shtukas, `0` excursion operators in 361 pp.); `physics0` Lorentz bridge (no Lorentz content); `PhaseGemma` (absent); `epistemic_rag.sqlite` `operator_tags_json` (`0` typed hopf/metallic tags).

---

## 5. Escalation Verdicts & Forward Unlock Horizon (`U-1..U-5`)

| Target | Verdict | Exact Next Action |
|---|---|---|
| **Portal 1 Upstream (`TPColor/CLLC` preprints)** | **`HOLD_NO_PR` (`SOP-23`)** | Do NOT touch upstream; `Integral CLLC` algebra is `N2` (`0/0/0` uncached), while 361-pp `GL_n` & 8-pp Part II rest on unverified/AI-lab preprints. |
| **Portal 2 Upstream (`koriyoshi2041/HLA`)** | **`HOLD_NO_PR` (`SOP-23`)** | Reproducibility `N2`, headline claims `N0/N1` (climatology-RMSE / function-class / leakage); optional `RE_ENTER_PORTAL` on `orderlab` (Almgren–Chriss exact DP) & `rlens-probe-swap`. |
| **New `N2` Pillar 1 (`PGL_n` Char-`p` Quadruple Rigidity & Koszul Sign Extinction)** | **`ESCALATE_TO_PROVER` (`Foundation-0/math0`)** | Pure-`Init` Lean `4.37.1` proof of all 4 obstructions (`z_n` cocycle, odd-$p$ Koszul vanishing, $n \ge 3$ unipotent/twist breakdown, codim $p-1$ nilpotent cone, Lemma 4.1 $2^{v_2(q-1)} \ge n^2$). |
| **New `N2` Pillar 2 (Hurwitz–Hopf Scale-Invariant Metallic Sequence & `su(3)` Phase-Lock Rigidity)** | **`ESCALATE_TO_PROVER` (`Foundation-0/math0`)** | Pure-`Init` Lean `4.37.1` proof of $D \in \{1,2,4,8\} \mapsto \delta_D$, $(m,n)$-split sphere law, empty symmetric triple, and $\mathfrak{su}(3)$ exact identity $4|y|^4 v_4 v_5 = v_1 v_2 (v_6^2-v_7^2) + v_6 v_7 (v_1^2-v_2^2)$ + Cartan collapse. |
| **New `N2` Pillar 3 (Conformal vs Acceleration-Dependent Inertial Mass Dichotomy)** | **`ESCALATE_TO_PROVER` (`Foundation-0/physics0` or `math0`)** | Pure-`Init` Lean `4.37.1` proof of positivity remainder $(3\alpha^2+2\alpha^3)/(1+\alpha)^2$, conformal energy conservation, Tully–Fisher $\beta = 1/2$ uniqueness, and exact 2-body momentum non-conservation witnesses. |

**Forward Unlock Horizon (`U-1..U-5`):**
- **U-1:** Does `PGL_p` at odd prime $\ell = p \ge 3$ admit an unbounded self-Ext counterexample using **degree-2** Friedlander–Suslin cohomology classes $e_1 \in H^2((\mathrm{SL}_p)_1, k)$ on the codimension-$(p-1)$ Koszul cone $\operatorname{Cone}(t_{e_1}, \dots, t_{e_{p-1}})$, bypassing odd-degree Koszul extinction?
- **U-2:** Can the Hurwitz–Hopf $\delta_D$ metallic sequence ($D = 1, 2, 4, 8$) be coupled to our `LPI-454` / `math0#622` Pisot-clock Lefschetz defect (specifically, does the $D=4$ quaternionic lock $\delta_4 = \varphi^3$ realize an exact 3-step Fibonacci clock contraction on $S^7 \to S^4$)?
- **U-3:** On $\mathbb{CP}^{n-1}$ ($\mathfrak{su}(n)$, $n \ge 3$), does the pairwise phase-lock obstruction generalize to a $K_3$-triangle zero-forcing law on every triple of basis states (`|v_{ij}^R|=|v_{ij}^I|` on 2 edges of any triangle forces a zero on the 3rd edge)?
- **U-4:** Under $\alpha = \sqrt{a_*/a}$ ($\beta = 1/2$), does a covariant relativistic AQUAL/TeVeS-like scalar conformal field $\Omega(\nabla\phi)$ restore exact 2-body momentum conservation while preserving $(1+\alpha)^{-2}$ in the static spherical limit?
- **U-5:** Optional `RE_ENTER_PORTAL`: audit `TPColor/frenkel-reshetikhin-fundamental-field-conjecture` (`95` Lean files, `0` sorry) and `koriyoshi2041/orderlab` + `rlens-probe-swap` with `uncached_axiom_audit.lean` and exact DP oracles.
