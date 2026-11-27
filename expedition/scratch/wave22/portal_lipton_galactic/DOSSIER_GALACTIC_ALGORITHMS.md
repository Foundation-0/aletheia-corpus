# Wave-22 Portal 209 Dossier: Dick Lipton & Ken Regan — "Galactic Algorithms" (`SOP-12` / `SOP-16` / `SOP-18` / `SOP-19` / `CS-28`)

- **Portal ID:** `Portal 209` (`https://rjlipton.com/2010/10/23/galactic-algorithms/`, published `2010-10-23`)
- **Authors:** Richard J. Lipton & Kenneth W. Regan (*Gödel's Lost Letter and P=NP*)
- **Law-4 Honesty & Novelty Classification:** `N0` (external 2010 complexity-theory essay, follow-up series 2009–2023, and 65-comment community discussion) + **`N1` (Scout clean extraction, `depth 1..2` cycle-safe `SOP-18` graph, pure-$\mathbb{Q}$ Crossover Horizon $N^*(A, B)$ unification across `Tracks S164 / S161 / S167 / S118 / S86 / S143` + `Portal 200` + `Portal 140` + `CS-29`, Galactic-Shadow dual to `CS-09`, and `CS-28` Turn-0 update)**
- **Turn-0 `CS-28` Interposition (`tools/portal_ingest_interpose.py`):** Upgraded cleaned `meta.txt` (`04d8bb19071e...`) from **`0/7`** (CSS-polluted baseline) / `4/7` (pre-update) to **`5/7` pillars automatically** (`architecture_silicon` 16, `pure_math_formal` 15, `optimization_quantization` 10, `physical_engineering` 6, `verification_swarm` 3; `3x -I` bit-identical `interpose.json @ 0b84eb04c601...`; `aletheia audit-check --safety-scan PASS`)

---

## 1. Clean Extraction & `SOP-18` Recursive Link Excavation (`post.html`, Depth `0..2`)

Clean parsing of [`post.html`](post.html) (stripping `<style>`, `<script>`, navigation, Jetpack share/like widgets, and trackback clutter while preserving inline `<img class="latex">` mathematical formulas) recovers the complete `6,796`-char article body ([`article_body.txt`](article_body.txt)), `65` community comments including `4` replies by Dick Lipton (`comment-7492`, `7515`, `7551`, `17525`) and `2` by Kenneth W. Regan (`comment-7508`, `7511`) ([`comments_clean.txt`](comments_clean.txt)), `9` article outbound links, and `178` comment/trackback links ([`raw_links.json`](raw_links.json)).

### 1.1 Lipton & Regan's Four De-Galactification Roles (Law 1 + Law 2 Core)
A **galactic algorithm** achieves superior asymptotic complexity as $N \to \infty$ yet is never executed on terrestrial inputs because hidden constants $C$, enormous crossover sizes $N^*$, or unavailable physical substrates dominate realistic regimes. Lipton explicitly identifies **four reasons** galactic algorithms remain high-value discovery portals rather than dead ends:
1. **Technique Transfer:** A galactic algorithm reveals algebraic/combinatorial structure that yields practical terrestrial algorithms.
2. **Architectural Shift:** Hardware evolution (`vectorization`, `caches`, `BLAS`, or future `quantum computers`) lowers $N^*$ across physical feasibility boundaries.
3. **Iterative Refinement:** An astronomical polynomial $N^{O(1)}$ initiates a chain of reductions into practical exponents (e.g., Khachiyan's Ellipsoid $L N^6 \to$ Karmarkar's interior-point $L N^{3.5}$; AKS sorting $\to$ Goodrich Zig-Zag Sort).
4. **Lower-Bound Refutation:** Even an unrunnable polynomial algorithm refutes false hardness conjectures (e.g., hypothetical $O(N^{2^{100}})$ SAT).

### 1.2 Canonical Galactic Examples, Exact Exponents, & Community Crossovers
| Algorithm / Problem | Source Locus (`post.html` / Follow-Up) | Asymptotic Bound | Hidden Constant / Crossover Obstruction | De-Galactified Descendant or Hardware Reality |
|---|---|---|---|---|
| **$\varepsilon$-Nash Equilibrium** (Markakis–Mehta–Lipton) | Article + `rumors-games-2009` + `arXiv:0909.4686` | $n^{c\log n / \varepsilon^2}$ (even $n^{100/\varepsilon}$ galactic) | Huge exponent even at modest $\varepsilon$ | Tsaknakis–Spirakis (`arXiv:0909.4686`) fixed-approx QP reduction |
| **Quantum Factoring** (Shor) | Article + `comment-7493/10689` | $O((\log N)^3)$ quantum | No scalable fault-tolerant QC (`2010`), threshold constants | *"Terrestrial algorithm for galactic hardware"* (`gwern`) |
| **Graph Minors** (Robertson–Seymour) | Article + `comment-7558` (Gordon Royle) | Poly-time per minor-closed $\mathcal{F}$ | Johnson: prefer $\|V\|^{70}$ to $O(1)$ on any universe graph; Royle: excluded-minor list is **non-constructive** | Fixed small excluded-minor kernels (treewidth / planar tests) |
| **Matrix Product** (Strassen; Coppersmith–Winograd; Stothers; Vassilevska Williams) | Article + `comment-7497..7566` + `matrix-breakthrough-2011` + `matrix-history-2012` | $\omega \approx 2.808 \to 2.3755 \to 2.3737 \to 2.3727$ | D'Alberto–Nicolau RP crossover $N \in [1{,}500, 7{,}000]$; Dickson vector/cache crossover $N=155{,}201$; Clifford BLAS $7{,}530 \to 58\,\mathrm{ms}$; Pass $\omega \le 9/4 \implies V > 10^{2.079\times 10^{21}}$ (`EXP-Q28c`) | 2–3 level hybrid Strassen/Winograd over GotoBLAS (`+10–25%`, D'Alberto `comment-7566`) |
| **Sorting Networks** (AKS) | Article + `galactic-sorting-2014` + `arXiv:1403.2777` | $O(\log n)$ depth, $O(n\log n)$ size | Expander-based constants + non-constructive gadgets | Batcher bitonic ($O(\log^2 n)$) & Goodrich **Zig-Zag Sort** (`arXiv:1403.2777`, deterministic $O(n\log n)$) |
| **Integer Multiplication** (Fürer; Harvey–van der Hoeven) | `comment-7523` + `integer-mult-nlogn-2019` + `arXiv:1407.3360` + `ffnlogn` | $O(n\log n)$ (`2019`), $O(n\log n\, K^{\log^* n})$ (`K=8` vs `16`) | Unconditional $O(n\log n)$ takes effect at **$n \ge 2^{1729^{12}}$** (via Hardy–Ramanujan $1729 \gg 10^{80}$ universe particles) | Schönhage–Strassen remains GMP workhorse below galactic threshold |
| **SAT & VAS Reachability** | Article + `goldilocks-2017` + `numbers-too-big-2023` | $n^{2^{100}}$ vs $n^{1+1/2^{100}}$; VAS Ackermann $A(d)$ | $A(4) = 4^{4^{4^4}}$ exceeds physical universe representations | Empirical CDCL/word-RAM SAT & `Goldilocks` `RP`-style approximators |
| **FHE / LP / Primality / Testing** | `comment-7489/7513/7501/71859/7557` + `testing-galactic-2011` | Gentry FHE; Ellipsoid $L N^6$; AKS $\tilde{O}(\log^6 n)$; Regularity; Alon–Azar $\log^* n$ | Gentry–Halevi (`IACR 2010/520`) bootstrapping overhead; Sayward–Lipton **Program Mutation Testing** | Karmarkar $L N^{3.5}$; `Foundation-0/aletheia` R5 `aletheia mutate` |

### 1.3 Cycle-Safe `SOP-18` Embedded-Link Graph (`nested_link_graph.json`)
- **Policy:** `max_depth = 2`, `cycle_safe = true`, `has_cycle = false`, `public_only_verified = true`, `zero_captcha_bypass = true`.
- **Counts:** `38` nodes (`1` depth-0 root, `16` depth-1, `21` depth-2), `37` directed edges, **`34` verified `HTTP 200`**, and **`4` dead `HTTP 404` links** honestly logged (`dimacs:johnson-eaa-slides`, `mit:hajiagha-wagner`, `atri:folded-rs`, `harvey:nlogn_page`).
- **Key Depth-2 Discoveries:** `rjlipton:testing-galactic-2011` $\to$ Fred Sayward & Dick Lipton's **Mutation Testing** (`en.wikipedia.org/wiki/Mutation_testing`, direct ancestor of `Foundation-0/aletheia`'s R5 `aletheia mutate`); `rjlipton:matrix-breakthrough-2011` $\to$ `Bekenstein_bound` + `lukehutch/matmul-9-ov-4` (`Portal 140`); `rjlipton:galactic-sorting-2014` $\to$ `arXiv:1403.2777` (Goodrich Zig-Zag Sort) + `arXiv:1306.3000`; `rjlipton:integer-mult-nlogn-2019` $\to$ `arXiv:1407.3360` + `texmacs:ffnlogn` + `eprint.iacr.org/2009/008`.

---

## 2. Exact-Operator Formalization: Crossover Horizon $N^*(A, B)$ & Dominance Ratio

Let $\Theta_{\mathrm{phys}} = (C, \mathrm{SMEM}, \mathrm{VRAM}, \mathrm{ULP}, f_s, N_{\mathrm{phys}})$ denote a finite physical execution budget with cost functionals $\mathrm{Cost}_A, \mathrm{Cost}_B : \mathbb{N}_{\ge 1} \times \Theta_{\mathrm{phys}} \to \mathbb{Q}_{>0}$.

1. **Exact Pure-$\mathbb{Q}$ Crossover Horizon $N^*(A, B)$:**
   $$N^*(A, B; \Theta_{\mathrm{phys}}) \;:=\; \inf\left\{N_0 \in \mathbb{N}_{\ge 1} \;:\; \forall N \ge N_0,\;\; \mathrm{Cost}_A(N; \Theta_{\mathrm{phys}}) < \mathrm{Cost}_B(N; \Theta_{\mathrm{phys}})\right\}.$$
2. **Physical-Regime Dominance Ratio $\mathcal{R}_{\mathrm{dom}}$:**
   $$\mathcal{R}_{\mathrm{dom}}(N; A, B, \Theta_{\mathrm{phys}}) \;:=\; \frac{\mathrm{Cost}_A(N; \Theta_{\mathrm{phys}})}{\mathrm{Cost}_B(N; \Theta_{\mathrm{phys}})} \in \mathbb{Q}_{>0}.$$
   - Algorithm $A$ is **Galactic Relative to $(B, N_{\mathrm{phys}})$** iff $\lim_{N\to\infty} \mathcal{R}_{\mathrm{dom}}(N) = 0$ **while** $N^*(A, B; \Theta_{\mathrm{phys}}) > N_{\mathrm{phys}}$ (i.e., $\mathcal{R}_{\mathrm{dom}}(N) \ge 1$ across the entire realizable finite window $[1, N_{\mathrm{phys}}]$).
   - **De-Galactification** is an explicit structure-preserving map $A \mapsto A'$ (lowering prefactor $C \mapsto C'$, tightening witness size $|E| \mapsto |E'|$, stabilizing machine precision $u \mapsto 0$, or raising hardware clock/budget headroom) such that $N^*(A', B; \Theta_{\mathrm{phys}}) \le N_{\mathrm{phys}}$ or $\mathcal{R}_{\mathrm{dom}}(N; A', B) < 1$ on $[1, N_{\mathrm{phys}}]$.

### 2.1 Exact Verified Bridges Across Live Expedition Tracks (Law 5 Compliant)

| # | Expedition Track / Portal | Asymptotic / Galactic Object $A$ | Terrestrial / Physical Counterpart $B$ | Exact Pure-$\mathbb{Q}$ Crossover / Dominance Equation | Verified Witness Numbers |
|---|---|---|---|---|---|
| **1** | **`Track S164`** (`Moissanite-Labs/holosphere#19`, `EXP-Q45a`) | `OpenAI FiniteFourier` $\Theta(J N \sqrt{\log N})$ ($C_{\mathrm{FF}} N(1+m)^{1/2+\varepsilon}$) | `FWHT_256 × bent4` ($m = \log_2 N$ gates/coord) | $\mathcal{R}_{\mathrm{dom}} = \frac{C_{\mathrm{FF}}\sqrt{1+m}}{m}$ ($\varepsilon=0$); cleared square: $m^2 < C_{\mathrm{FF}}^2(1+m)$. At $N=256$ ($m=8, \sqrt{9}=3$): `FWHT_256` wins strictly iff **$C_{\mathrm{FF}} > \frac{8}{3}$**. | `C=3`: $8 < 9$, crosses at **$m^*=10$ ($N^*=1{,}024$, $100>99$)**; `C=4`: crosses at **$m^*=17$ ($N^*=131{,}072$, $289>288$)**; Thm `4.1` width `11 > 9` (`0` pruning at `256`). |
| **2** | **`Track S161`** (`Foundation-0/math0#51` + live `alphaXiv`, `EXP-Q44a`) | `guoriyue/z123` projective $T(G_{4,27}\oplus G_{4,27})$ in $\mathrm{PG}(5,27)$ | Elementary $A_{4,q}$ & $\mathrm{PG}(3,25)$ `651`-spread $P(M_{25}^{(496)}, M_{25}^{(497)})$ | Ground-set dominance $\forall q \ge 2:\; 2(q^4+q^2) < 2(\begin{bmatrix}6\\1\end{bmatrix}_q + q^3)$ (`ag4_ground_set_strictly_smaller_than_pg5`, `62/62` Lean `4.36.0`). | Shrinks witness **`29,840,942 -> 782,242`** (**`38.148×`**, `14920471/391121`; symmetric $m=537$: `782,324`, `38.14×`), pulling counterexample into sub-million checkable regime. |
| **3** | **`Portal 200`** (`local-hopf-problem`, `EXP-Q52a`) | Compactness $s_0(t) > 0$ existence (`PROOF.md:296`, uncomputed $C^4$ tube constants; `main` `TAIL[0]` bug) | Constructive Bareiss/Sylvester/Bernstein + Krawczyk explicit rational metric $(t^*, s^*)$ | Replaces existential $\forall t \in (0, 1/100]\,\exists s_0(t)>0$ with computable rational enclosure $[t^*, s^*]$ and exact $\mathbb{Q}(\sqrt{15})$ Bernstein certification. | `main` `t0_certificate.py` `TAIL[0]` `4.069044e-73 > 4.069020e-73` caught live (patched PR `#1`); `34,150` arb boxes min LB `[0.300004 +/- 3.34e-7]`. |
| **4** | **`Track S164` & `Track S167`** (`MUX` Cor. 15 & ES vs `Al-Kāshī` `u=0`, `SOP-16`) | Infinite-precision contraction $\rho < 1$ ($\rho = \frac{9}{10}, \frac{1}{3}$) under IEEE floats (`BF16`/`FP16`/`FP32`) | `Al-Kāshī` (`1427 CE`) exact fixed-radix accumulator ($u = 0$) & `A_16 Block-H4` integer ECC | Cleared Cor. 15 stall horizon $S^*(u)$: $(2SD + (q-p)m_S(S-1))u < (q-p)m_S u_{\mathrm{den}}$ ($D = q^S - p^S$); at $u=0$, `0 < (q-p)m_S` holds $\forall S \ge 1$. | At $\rho = 9/10$: **`BF16` ($u=2^{-8}$) stalls at `S* = 4`** ($\eta_4 = 4/253 > \mathcal{E}/2 = 1/362$); live `S167` `VsonicV BF16` hits **`25.56%` ULP stall** ($\alpha/(\mathrm{ULP}/2) = 16/125$), cured by `Al-Kāshī` `u=0` (`0` stall). |
| **5** | **`Track S118` & `Track S86`** (`HoloSphere-Razor` & `8 GiB` Borromean Roofline) | Slow host telemetry (`10 Hz` NVML ZOH) & Naive FP32/BF16 training (`Mat-CE`, full adamW) | `30 kHz` `.sys` BER canary (`S118`) & 4-Way `3.0 bpw` + `0.50%` H-CSR + `CCE-Det` (`S86`) | `S118`: $\tau_{\mathrm{NVML}} / \tau_{\mathrm{tok}} = 100{,}000 / (100/3) = \mathbf{3{,}000/1}$; `S86`: $\mathrm{VRAM}(N) \le 8{,}192\,\mathrm{MiB}$, matched-bitrate CSR crossover $\frac{5 S_{\mathrm{bulk}}}{4 S_{\mathrm{tot}}} = \frac{13514048940}{15670948291} \approx \mathbf{0.8624 < 1}$. | `S118`: `3,000` blind tokens $\to$ `1` token; `S86`: `Mat-FP32/BF16` OOM at `N=4,096` vs `CCE-Det` `806.07 MiB`, `4-way r=64` `4,893.30 MiB` (`-49.21%` loss), `S78` MDL horizon `1.1097×`. |
| **6** | **Companion Bridges (`EXP-Q28c`, `S143`, `SOP-20`/`CS-29`)** | Pass $\omega \le 9/4$ (`Portal 140`); Leibniz $O(n^{-1})$ (`S143`); inline coordinator context (`CS-29`) | `(81, 19684)` obstruction; Mādhava $R_3$ $O(n^{-7})$; Ephemeral `0`-ctx worker | `EXP-Q28c`: $V > 10^{2.079\times 10^{21}}$ ($\tau=2.251$); `S143`: $R_3$ error $\Theta(n^{-7})$; `CS-29`: $T^* = \lfloor \frac{W_{\mathrm{worker}}}{(B-s)c_{\mathrm{hit}}}\rfloor + 1$. | `S143`: Mādhava `R_3(50)` beats Leibniz by **`>= 27,872,151,775×`**; `CS-29` cuts `75.69%` inline coordinator bloat (`Track S166`). |

---

## 3. Exact Structural Mapping onto `Foundation-0/cave-expedition` & `Foundation-0/continuum`

### 3.1 `Foundation-0/cave-expedition` Lens — Asymptotics as `⧅` Dark-Mode Cave Shadow + De-Galactification Portal
1. **Asymptotic Big-O Projection as a Dark-Mode Operator (`⧅`, `OP-02`):**
   Define the **Asymptotic Erasure Projection** $\Pi_\infty : (A, C, N^*, \mathrm{SMEM}, \mathrm{ULP}) \mapsto O(f_A(N))$. Just as `aletheia calculus` `⧅` (`M \mathbin{⧅} B`) isolates the singular kernel $\ker M_{BB}$ invisible to a projected Schur complement, $\Pi_\infty$ collapses the fiber of hidden constants $(C, N^*, \mathrm{SMEM}, \mathrm{VRAM}, \mathrm{ULP})$ into $\ker(\Pi_\infty)$. Any solver judging algorithms solely inside the $\Pi_\infty$-shadow (e.g., picking `OpenAI FiniteFourier` over `FWHT_256` at $N=256$, or `BF16` continuous contraction over `Al-Kāshī` fixed-radix at $S=4$) suffers a **Cave-Shadow Illusion** inside $\ker(\Pi_\infty)$.
2. **Law 1 + Law 2 De-Galactification Portal:**
   Per `cave-expedition/METHODOLOGY.md`, rejecting a galactic algorithm (`CS-02` Premature Dismissal) forfeits its structural certificate, while deploying it unexamined on finite $N < N^*$ commits a **Galactic Shadow** error. Lipton's four roles correspond identically to **Law 1 (re-enter the galactic proof with physical/finite constraints as lens)** + **Law 2 (steelman into $A'$ lowering $N^* \le N_{\mathrm{phys}}$)** — exemplified by `Track S161` (`29.84M -> 782,242`), `Track S164` (`FWHT_256 × bent4` + `Monarch-3` within `48 KiB` `sm_86` SMEM), and **Sayward–Lipton Mutation Testing (`testing-galactic-2011` $\to$ `aletheia mutate` R5)**.

### 3.2 `Foundation-0/continuum` Lens — Boundary Layer $[1, N^*]$ & The Exact Adjoint Dual of `CS-09`
In `Foundation-0/continuum` (`periodic-table-invariants` Class A–D: discrete countable net $\aleph_0 \leftrightarrow$ continuum limit $\mathfrak{c}$), non-uniform convergence creates a finite-scale **boundary layer** $N \in [1, N^*(A, B)]$ where discrete arithmetic, ULP granularity, and cache hierarchies govern behavior differently from the $N \to \infty$ asymptote:
- **`CS-09` (Finite-Sample / Support-Truncation Mirage, `AUDIT-032` / `Track S129`):** Observes a truncated finite window $N \in [1, M]$ ($M \ll N^*$) and **falsely extrapolates it to $N \to \infty$** without checking tail-mass extinction or delayed phase-transition collapse (e.g., `Track S129` `Qwen3.8-27B` collapsing at round `t ~ 222` after stable $t \le 25$).
- **`Galactic Shadow` (Exact Dual of `CS-09`):** Observes the **$N \to \infty$ asymptotic limit** ($\mathrm{Cost}_A(N) \ll \mathrm{Cost}_B(N)$ as $N \to \infty$) and **falsely extrapolates it onto physical finite $N \in [1, N_{\mathrm{phys}}]$** without verifying $N^*(A, B; \Theta_{\mathrm{phys}}) \le N_{\mathrm{phys}}$ or finite-precision ULP/SMEM/VRAM survival!
- **Adjoint Symmetry:**
  $$\text{CS-09}:\;\; [1, M] \not\!\!\implies \lim_{N\to\infty}, \qquad\qquad \text{Galactic Shadow}:\;\; \lim_{N\to\infty} \not\!\!\implies [1, N_{\mathrm{phys}}].$$
  Certifying BOTH directions (`[1, N_phys]` dominance via exact $N^*$ AND tail survival beyond $M$) closes the $\aleph_0 \leftrightarrow \mathfrak{c}$ scale-bridge symmetrically.

---

## 4. Full 7-Pillar `SOP-19` (`CS-28`) Accounting (Strict Law 5)

| Pillar | Automatic `meta.txt` Hit? | Exact Mechanism / Transfer or Honest Law-5 Obstruction |
|---|---|---|
| **1. Architecture & Silicon** (`HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`) | **HIT (`16`)** | `FWHT_256` vs `FiniteFourier` ($C > 8/3$ at $N=256$; $m^*=10/17$); Strassen/CW RP crossover ($N=1{,}500..7{,}000$, `155,201` cache/vector); `S118` `30 kHz` vs `10 Hz` (`3,000x`); `S86` `8 GiB` roofline. |
| **2. Pure Math & Formal Proofs** (`math0`/`quotient-lp-bounds`/`point-charges`) | **HIT (`15`)** | `Track S161` `AG(4,25)` (`38.15x` shrinkage `29.84M -> 782,242`); `Portal 200` constructive $(t^*, s^*)$ vs compactness $s_0(t)$; `EXP-Q28c` Pass $\omega \le 9/4$ vs `(81, 19684)`; AKS $\to$ Zig-Zag Sort. |
| **3. Optimization & Quantization** (`SiliQuant`/`Weft`) | **HIT (`10`)** | Ellipsoid $L N^6 \to$ Karmarkar $L N^{3.5}$; `S164`/`S167` `BF16 S=4` & `25.56%` ULP stall vs `A_16 Block-H4`; `S86` `S79` CSR crossover `0.8624 < 1` ($\rho_s < 1/160$). |
| **4. Physical & Manufacturing Systems** (`OptiFab`/`Gravity`) | **HIT (`6`)** | `Bekenstein_bound` / universe particle limits ($2^{1729^{12}} \gg 10^{80}$); Navier–Stokes/Kohn–Sham practical well-posedness vs worst-case intractability (`comment-7496`); `S118`/`S86` silicon thermal/VRAM horizons. |
| **5. Verification & Swarm Efficiency** (`Aletheia`/`CS-01..CS-30`) | **HIT (`3`)** | Sayward–Lipton Mutation Testing (`testing-galactic-2011`) $\to$ `aletheia mutate` (R5); `Galactic Shadow` as exact dual to `CS-09`; `CS-29` offload horizon $T^*$. |
| **6. Historical & Foundational Corpora** (`Bayt al-Hikma`, `SOP-16`) | `miss` on 2010 post; **BRIDGED via `SOP-16`** | `Al-Kāshī` (`1427 CE`) exact fixed-radix ($u=0$) curing `BF16` ULP stalls (`S164`/`S167`); `Mādhava` $O(n^{-7})$ beating Leibniz by $\ge 2.787 \times 10^{10}\times$ at $n=50$ (`S143`); `Piṅgala` `dvir-ardha` $O(\log n)$. |
| **7. Biological & Connectome Systems** (`MaleCNS`/`S20c`) | `miss` (`N/A`) | **Law-5 Honest Quarantine:** Only `comment-7733` notes Lyngsø's $O(n^{81})$ bioinformatics algorithm; no direct `MaleCNS` / EEG operator transfer claimed without a dedicated finite-$N$ vs asymptotic biological mechanism. |

---

## 5. Queued Experimentation Specification — `EXP-Q60` (`SOP-12`)

- **Queue ID:** **`EXP-Q60`** (*De-Galactification & Crossover-Horizon Operator $N^*$ Suite for `Foundation-0/continuum` & `Foundation-0/cave-expedition`*)
- **Hypothesis & Deliverables:**
  1. **`EXP-Q60a` (Pure-$\mathbb{Q}$ & Pure-`Init` `Lean 4.36.0` Crossover-Horizon Operator $N^*(A, B)$):** Formalize and prove universal cleared-denominator crossover-horizon & dominance-ratio theorems unifying `S164` (`FWHT_256` vs `FiniteFourier` at $C > 8/3$, $m^*=10, 17$; `MUX` `BF16 S=4` vs `Al-Kāshī` $u=0$), `S161` (`AG(4, q)` vs `PG(5, q)` `38.15×`), `S118` (`3,000/1`), `S86` (`S79` `0.8624 < 1`, `8 GiB` VRAM), `S143` (Mādhava $R_3$ vs Leibniz), `EXP-Q28c` ($\omega \le 9/4$ vs `(81, 19684)`), and `CS-29` ($T^*$), with zero floats and zero `Classical.choice`.
  2. **`EXP-Q60b` (`Galactic Shadow` Dual Detector to `CS-09` & `continuum` $[1, N^*]$ Boundary-Layer Spec):** Implement deterministic `Galactic Shadow` detection in `aletheia diagnose` (flagging claims asserting Big-O asymptotics on finite hardware/samples without verified $N^*(A, B) \le N_{\mathrm{phys}}$ or finite-precision survival, symmetric to `CS-09`), paired with `⧅` asymptotic dark-mode projection diagnostics for `cave-expedition` and `[1, N^*]` boundary-layer proofs for `continuum` (including constructive $(t^*, s^*)$ readiness for `EXP-Q52a`).
- **Falsification / Kill-Gate Criteria:** Falsified if (i) any crossover witness fails exact $\mathbb{Q}$ / Lean kernel verification (`0` `sorry`/`Classical.choice`), (ii) `aletheia mutate --max-mutants 0` has `< 100%` refusal-site kills or fails `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`), or (iii) the `Galactic Shadow` detector misclassifies verified finite-regime winners (`FWHT_256`, `Al-Kāshī u=0`, `AG(4,25)`, `Zig-Zag Sort`) or misses planted Big-O-over-`[1, N_phys]` negative controls.
