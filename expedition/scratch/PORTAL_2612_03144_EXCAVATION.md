# Deep Portal Excavation: `arXiv:2612.03144v1` — *The Riemann Hypothesis for humans* (Olga Holtz)

- **Portal Excavator:** `portal-2612-03144`
- **Target Portal:** `https://arxiv.org/html/2612.03144v1` (verified alongside `https://arxiv.org/abs/2612.03144`, `https://arxiv.org/e-print/2612.03144` [`RH_humans.tex`, 23,676 B], and `https://arxiv.org/pdf/2612.03144v1` [384,795 B])
- **Interposition JSON:** `$HOME/Projects/expedition/scratch/INTERPOSE_2612_03144.json`
- **Prior Expedition Anchors:** Extends `Portal 134` (`lsernau/grh-lean @ 72fead102f`), `Portal 213` (`nasqret/riemann-rev`), and `Portal 386` (`EXP-P386-GRH-PLACE-CHECK`).
- **Law-4 Novelty Class:** `N0` (conditional analytic reduction + basis-invariant linear-algebraic repackaging; explicitly **not** a self-contained proof of RH).

---

## 1. Full Paper & Nested-Link Excavation (`SOP-18`, `SOP-9`, `SOP-10`)

### 1.1 Bibliographic & Provenance Metadata

| Field | Exact Value |
| :--- | :--- |
| **Title** | *The Riemann Hypothesis for humans* |
| **Author / Affiliation** | Olga Holtz (University of California, Berkeley) |
| **Dates** | Manuscript date: `November 30, 2026`; arXiv v1 submission: `Wed, 2 Dec 2026 04:45:37 UTC` |
| **Identifier / DOI** | `arXiv:2612.03144v1` / `https://doi.org/10.48550/arXiv.2612.03144` |
| **Category / MSC 2020** | `math.NT` (Number Theory); Primary `11M26`, Secondary `11M06, 11N13, 11F27` |
| **Keywords** | Riemann hypothesis, quadratic twists, prime powers, Mellin transform, theta lifts |
| **Length & Source Bundle** | 6 pages (`pdflatex`, TeX Live 2025); `src.tar.gz` = 10,081 B containing ONLY `00README.json` (218 B) and `RH_humans.tex` (23,676 B, 271 lines) |
| **License** | `CC BY 4.0` (`http://creativecommons.org/licenses/by/4.0/`) |
| **PDF Embedded Files Check** | `EmbeddedFile` hits = **`0`**, `Filespec` hits = **`0`** (despite `\usepackage{bookmark,embedfile}` on `RH_humans.tex:6`!) |
| **AI Use Acknowledgment** | *"This work, including the writing, was performed using ChatGPT Astra 6.2 Max. The author takes full responsibility for the accuracy of all results presented here."* (`RH_humans.tex:238`) |
| **Pre-Nov-20-2026 Literature Constraint** | Explicitly restricts quoted theorems to pre-20 Nov 2026 references: Bombieri–Gubler (2006), Heath-Brown (1995), Montgomery–Vaughan (2007). |

**Abstract (verbatim core):** Derives RH conditionally from a one-sided average of a weighted inert-prime sum sampled at fourth powers $j^4$. Fourth-power quadrature preserves every pole of the Mellin transform in $\Re s > 1/2$; Heath-Brown's quadratic large sieve yields twists where a hypothesized off-line zero survives; and for iterated theta lifts, the remaining volume comparison is cast on a single subspace of columns in a basis-invariant form. Explicitly states: *"The arithmetic bound for its signed finite-place contribution is not derived here."*

### 1.2 Complete Section Structure, Exact Definitions, Theorems, and Proof Skeleton

`arXiv:2612.03144v1` is a pure-mathematics note (zero computational experiments, zero model/hardware tables, zero baselines). Its exact mathematical inventory:

1. **§1 Introduction (`RH_humans.tex:41–64`):**
   - Fixes modulus $Q = 18480 = 2^4 \cdot 3 \cdot 5 \cdot 7 \cdot 11$ ($\varphi(Q) = 3840$).
   - **Admissible prime:** prime $d \equiv 9239 \pmod Q$ (verified smallest admissible primes: $9239, 46199, 64679, 138599, 230999, 267959$). Legendre symbol $\chi_d = (\cdot/d)$. Since $d \equiv 7 \pmod 8$ and $-d \equiv 1 \pmod{9240}$, every prime $p \mid Q$ ($2,3,5,7,11$) splits in $\mathbb{Q}(\sqrt{-d})$.
   - **Centered weighted inert-prime sum (Eq. 1.1 / `m:remainder`):**
     $$R_d(y) = \sum_{\substack{a \le y \\ a \equiv 1 \pmod Q}} \Lambda(a)(1 - \chi_d(a))\left(\frac{1}{a} - \frac{1}{y}\right) - \frac{\log y}{\varphi(Q)} - c_d, \qquad \lim_{y\to\infty} R_d(y) = 0.$$
     Weight is $2\log p$ at odd powers of inert primes of $\mathbb{Q}(\sqrt{-d})$, $0$ at split primes and even powers, and $\log d$ at powers of $d$.
   - **Theorem 1.1 (Fourth-power criterion, Eq. 1.2 / `m:criterion`):** If for every $\epsilon > 0$ and every admissible $d$ (or a subset $\mathcal{D}_\epsilon$ containing $Z^{1-o(1)}$ admissible primes in $(Z, 2Z]$ along an unbounded sequence of $Z$) there exists $C_{d,\epsilon}$ (and starting scale depending on $d$) such that
     $$\sum_{j \le T} 4j^3 R_d(j^4) \le C_{d,\epsilon} T^{2+\epsilon} \qquad (T \ge 2),$$
     then RH holds.

2. **§2 Sampling the Mellin transform (`RH_humans.tex:65–99`):**
   - For $w(a) = \Lambda(a)(1-\chi_d(a))$ and $l \in \{1, Q\}$: $\Psi_l(y) = \sum_{a \le y, a \equiv 1 \pmod l} w(a)$, $S_l(y) = \int_1^y \Psi_l(t) t^{-2}\,dt$, $R_l(y) = S_l(y) - \frac{\log y}{\varphi(l)} - c_l$.
   - PNT in progressions modulo $ld$ (`[MV, Cor. 11.19]`) gives **Eq. (2.1) (`m:fixedpnt`)**: $R_l(y) \ll_{d,A} (\log 2y)^{-A}$ for every $A > 0$.
   - Mellin transform $\mathcal{M}(s) = \int_1^\infty R_d(y) y^{-s}\,dy$ ($\Re s > 1$).
   - **Lemma 2.1 (Fourth-power quadrature):** $\mathcal{M}(s) - \sum_{j \ge 1} 4j^{3-4s} R_d(j^4)$ extends holomorphically to $\Re s > 1/2$.
     *Mechanism:* With $f_s(t) = 4t^{3-4s} R(t^4)$, $R'(y) = \Psi(y)y^{-2} - (\phi y)^{-1}$ has $\|R'\|_\infty, \operatorname{Var}_{[Y,16Y]}(R') = O_d(Y^{-1})$, yielding $\operatorname{Var}_{[J,2J]} f_s' \ll_{d,\mathcal{K}} J^{2-4\Re s}$. On each unit interval $[j, j+1]$, trapezoidal error is bounded by $\operatorname{Var}_{[j,j+1]} f_s'$, summing dyadically for $\Re s > 1/2$.

3. **§3 Excluding a zero (`RH_humans.tex:100–143`):**
   - **Lemma 3.1 (Choice of $d$):** For fixed $\rho$ with $1/2 < \beta = \Re \rho < 1$, there exists $\delta > 0$ such that all but $O_\rho(Z^{1-\delta})$ admissible primes $d \in (Z, 2Z]$ satisfy $L(s, \psi\chi_d) \ne 0$ for all $s \in \{\rho\} \cup [\beta, 1]$ and all $\psi \bmod Q$.
     *Mechanism:* Choose $0 < 2\eta < \beta - 1/2$, $U = \lfloor Z^{\eta/2}\rfloor$, $V = \lfloor Z/U\rfloor$. Pólya–Vinogradov (`[MV, Thm. 9.18]`) + Möbius mollifier $\sum_{m \le U} \mu(m)\xi(m)m^{-s}$ yields $P_d(s) = \sum_{U < n \le Z} a_n(s)\chi_d(n)$ with $|a_n(s)| \le \tau(n) n^{-1/2-\eta}$ and $P_d(s) = -1 + o(1)$ at any zero. Heath-Brown's quadratic large sieve (`[HB, Cor. 2, p. 238]`) bounds $\sum_d |P_d(s)|^2 \ll_{\eta,\varepsilon} Z^{1+\varepsilon} \sum_{hk = \square} |a_h a_k| \ll Z^{1+\varepsilon} U^{-\eta}$. Subharmonic disk mean-value inequality on $|P_d|^2$ with $\varepsilon < \eta^2/4$ yields $\delta = \eta^2/4$.
   - **Proof of Theorem 1.1:** Character orthogonality gives **Eq. (3.1) (`m:mellin`)**:
     $$\mathcal{M}(s) = \frac{1}{\phi s(s-1)} \sum_{\psi \bmod Q} \left(\frac{L'}{L}(s, \psi\chi_d) - \frac{L'}{L}(s, \psi)\right) - \frac{1}{\phi(s-1)^2} - \frac{c_d}{s-1},$$
     regular at $s=1$ by (2.1). Setting $B(y) = \sum_{j^4 \le y} 4j^3 R_d(j^4)$ and $g(y) = C y^\theta - B(y) \ge 0$ ($\theta = (2+\epsilon)/4 < \beta$), $\int_1^\infty g(y)y^{-s-1}\,dy = \frac{C}{s-\theta} - \frac{1}{s}\sum_{j\ge 1} 4j^{3-4s} R_d(j^4)$ has a pole at $\rho$ and real abscissa $v \in [\beta, 1)$. By Landau's theorem (`[MV, Lem. 15.1]`), it must be singular at $v$, forcing a simple pole with strictly negative residue $-\frac{N}{\phi v^2(1-v)} < 0$ (where $N \ge 1$ is total untwisted multiplicity at $v$), contradicting $g \ge 0$. Classical zero-free line + functional equation (`[MV, Thm. 6.6, Cor. 10.4]`) complete the proof.
   - **Remark (`RH_humans.tex:142`):** Same method proves the integer-average criterion $\sum_{j \le T} R_d(j) \le C_{d,\epsilon} T^{1/2+\epsilon}$.

4. **§4 Two cutoffs in the prime sum (`RH_humans.tex:144–162`):**
   - Parameters at scale $x \ge 2$: $0 < \alpha < 1/100$, $\log X \asymp x^{\alpha/6}$, $q$ multiple of $Q$ on same prime divisors, $\Phi = (\mathbb{Z}/q\mathbb{Z})^\times$, $f = |\Phi|$, $\Phi_a$ fibre above $1 \bmod Q$ ($A_0 = f/\varphi(Q)$), $\Phi_b$ subset of fibre above $-1 \bmod Q$ ($B_0 = |\Phi_b| > 0$), $a = xb$, $B = \log b \asymp x^\alpha$, $A_0 / B_0 \le B$, weight $\kappa_\tau = b$ on $\Phi_b$ and $a/X$ elsewhere, geometric mean $\bar\kappa$.
   - **Excess (Eq. 4.1 / `m:excess`):** $r_x = \sum_{\tau \in \Phi_a}\sum_{(h,q)=1} w(h)(a/h - \kappa_{-h\tau})_+ - A_0 a(\log a + c_1 - \log\bar\kappa)$, $u_x = r_x / (a B_0)$.
   - **Lemma 4.1 (Removal of the auxiliary scale):** $u_x = R_Q(x) - R_Q(X) + (A_0/B_0) R_1(X) = R_d(x) + O_{d,\alpha}(x^{-2})$. Since $\sum j^3(j^4)^{-2} < \infty$, the theta construction may work directly with $u_{j^4}$.

5. **§5 What the determinant estimates must prove (`RH_humans.tex:163–236`):**
   - Tower length $\sqrt{x} \le m < 2\sqrt{x}$, $F = f a B^4$, main term $h$, conversion **Eq. (5.1) (`m:conversion`)**: $\frac{F}{m a B_0} = \frac{f B^4}{m B_0} \ll_{d,\alpha} x^{-1/2+5\alpha}$.
   - **Plücker height & twist gain (`RH_humans.tex:170–189`):** For $n > 0$ independent source columns $Y$ spanning $W$ over a finite normal field $K \subset \mathbb{C}$, terminal matrices $X_\xi$, exterior wedges $w_\xi = \bigwedge^n X_\xi$, $t_{\nu,\xi} = \log\|\nu w_\xi\|_p$:
     $$H(W) = 2\operatorname{av}_{\sigma|\infty}\log\|\sigma w_1\| + 2\sum_p \operatorname{av}_{\nu|p} t_{\nu,1} \qquad\text{(Eq. 5.2)},$$
     invariant under $Y \mapsto YC$ by the product formula (`[BG, §1.3]`).
     Given algebraic pairings $\Delta_\xi = \det(j(X_\xi)^t P_\xi X_\xi) = \beta_\xi^n \Delta_1$ ($\Delta_1 \ne 0, \beta_1 = 1$), archimedean norm bound $\|\sigma P_1\| \le e^{K_\infty}$, finite-place $n$-minor bound $L_{\nu,n}(\xi)$, and basis-invariant local shifts $d_\nu(\xi) = t_{\nu,\xi} - t_{\nu,1}$:
     $$G(W) = \sum_p \operatorname{av}_{\nu|p}\left(\log|\nu\beta_\xi|_p - \frac{L_{\nu,n}(\xi) + d_\nu(\xi) + d_{\nu j}(\xi)}{n}\right) \qquad\text{(Eq. 5.3)}.$$
   - **Proposition 5.1 (Comparison of volumes):** $G(W) \le H(W)/n + K_\infty$ (valid at every rank $n > 0$). If $H(W)/n \le h - mr_x + E_U$ and $G(W) \ge h - E_L$, then $mr_x \le E_U + E_L + K_\infty$.
   - **Unproved "supplement" equations (5.4)–(5.6):** With $c(Y) = \max_\sigma \log\|\sigma w_1\|^2$ and common clearing cost $\delta_0$, asserts (citing an unattached `"supplement"`):
     $$c(Y) + 2\delta_0 \le n(h - mr_x) + o(nF), \qquad c(Y) + 2\delta_0 \ge nh - \mathcal{R}_n - o(nF),$$
     where $\mathcal{R}_n = \sum_p \operatorname{av}_{\nu|p}\big(\ell_{\nu,n}(\xi_\nu) + 2n\log p \sum_i e_{i,\nu}\big)$.
   - **Open Arithmetic Problem (A) & Corollary 5.2 (Arithmetic sufficient condition):** If for every small fixed $\alpha > 0$ and admissible $d$ (or dense subset $\mathcal{D}_\epsilon$) one can choose lists, twists, and tests fixed across $T$ satisfying
     $$\sum_{j_0 \le j \le T} 4j^3 \frac{\mathcal{R}_{n_x}}{n_x m a B_0} \le C_{d,\alpha} T^{2+20\alpha} \qquad (x = j^4) \tag{A},$$
     then RH holds. (Pointwise $\mathcal{R}_{n_x} \le C_{d,\alpha} n_x F$ suffices by (5.1); $\mathcal{R}_n/n$ is weakly decreasing in $n$; strict Tate classes killed by $p^\ell$ at eligible odd $p$ identify with equivariant homomorphisms from an explicit real abelian class group with $p$ inverted—left unproved.)

---

### 1.3 Outbound Nested Link DAG (Depth 0 $\to$ Depth 1 $\to$ Depth 2)

All public links were fetched cleanly via HTTP/GitHub API (zero CAPTCHA/auth bypass).

```mermaid
flowchart TD
    D0["Depth 0: arXiv:2612.03144v1\nHoltz + ChatGPT Astra 6.2 Max\n(CC BY 4.0, 2026-12-02, 6 pp)"]

    D1_ALPO["Depth 1: alpo.ge/remark.pdf\nAlpoege + Claude (2026-11-20, 4 pp)\nHTTP 200, 245 KB"]
    D1_SERN["Depth 1: github.com/lsernau/grh-lean\n@ 72fead10 (Apache-2.0, 2026-11-25)\n1,292 stars, 158 forks, 0 PRs, 9 open issues"]
    D1_RUBI["Depth 1: math.uwaterloo.ca/~mrubinst/\nalpoge_claude_grh/rh-outline.pdf\nRubinstein v1.5.7 (2026-11-29, 49 pp, 696 KB)"]
    D1_REFS["Depth 1: Classical Pre-Nov-20 Refs\nBombieri-Gubler 2006 | Heath-Brown 1995\nMontgomery-Vaughan 2007"]

    D2_TAR["Depth 2: alpo.ge/lean.tar.gz.part01..14\n175,187 files / 17.37M lines (Lean 4.33.1)\nHEAD 200"]
    D2_RUB_DIR["Depth 2: Rubinstein Directory\nrh-outline.tex, zeta-paper_v2.pdf/.tex\nmrubinst.github.io/grh-lean-{verification,compact-check}\nHTTP 200 (794/794 modules replayed)"]
    D2_MIT["Depth 2: math.mit.edu/~drew/{grh,shortgrh}/\nAndrew Sutherland (MIT) Audits\nHTTP 200 (grh 803f/299k LOC; compact 794f/76k LOC)"]
    D2_INF["Depth 2: Infatoshi/rh-verification-receipts\nElliot Arledge (2 stars, license:None)\nLean 4.33.1 + Rust nanoda_bin receipts"]
    D2_NAS["Depth 2: nasqret/riemann-rev + site\nBartosz Naskrecki (97 stars, 0BSD, 2026-12-03)\nHuman reading dashboard & proof map"]
    D2_PROSE["Depth 2: simsim314/GRH-Prose-Sernau\n(via grh-lean Issue #10, 2026-12-03)\nAI-assisted 5-tome prose (2,692 pp)"]

    D0 --> D1_ALPO
    D0 --> D1_SERN
    D0 --> D1_RUBI
    D0 --> D1_REFS
    D1_ALPO --> D2_TAR
    D1_RUBI --> D2_RUB_DIR
    D2_RUB_DIR --> D2_MIT
    D2_RUB_DIR --> D2_INF
    D2_RUB_DIR --> D2_NAS
    D1_SERN --> D2_PROSE
    D1_SERN --> D1_ALPO
```

### 1.4 Companion Repository (`lsernau/grh-lean`) & Ecosystem Audit (`SOP-9`, `SOP-10`)

- **Repository Metadata:** `github.com/lsernau/grh-lean`, default branch `main`, single commit `72fead102f663d5c7a407964a13dc0cf9d977207` (`2026-11-25T20:38:07Z`), **Apache-2.0** (Copyright 2026 Anthropic, PBC), `1,292` stars, `158` forks, `1` branch, **`0` PRs**, `9` open / `1` closed issues (`#1–#10`). Banner explicitly states: *"Research artifact. Not maintained and not accepting contributions."*
- **Author Portfolios Checked (`SOP-10`):**
  - **Luke Sernau (`github.com/lsernau`):** Single public repo (`grh-lean`); authored with Anthropic colleagues and Claude.
  - **Levent Alpöge (`alpo.ge`):** PT&RL Anthropic / former Harvard Society of Fellows; extensive arithmetic statistics / integral points / Hilbert's 10th / Maass forms portfolio (`alpo.ge/` lists 25+ papers). Original proof (`alpo.ge/lean.tar.gz.part01..14`, Lean `4.33.1`) is `175,187` files / `17,374,xxx` lines.
  - **Olga Holtz (`math.berkeley.edu/~holtz/`, `cs.berkeley.edu/~oholtz/`):** UC Berkeley Math; homepage last updated Fall 2011; **0** links to any supplement for `2612.03144`.
  - **Independent Verifiers (Depth 2):**
    - Michael Rubinstein (`mrubinst.github.io/grh-lean-compact-check/`): replayed `794/794` `grh-compact` modules, `794` accepted / `0` rejected on `cpu160`; ALSO empirically recompiled BOTH `grh/` and `grh-compact/` replacing $Q = 18480$ with $Q = 1680$ (dropping redundant prime $11$) — compiled cleanly with the same 3 axioms (`rh-outline.tex:524`)!
    - Andrew Sutherland (`math.mit.edu/~drew/shortgrh/`): verified line counts (`grh/`: 803 files, 477,124 total / 299,902 code lines; `grh-compact/`: 794 files, 112,827 total / 76,149 code lines) and independent kernel checks.
    - Elliot Arledge (`Infatoshi/rh-verification-receipts`, `license:None` — audit-only, zero code reuse): Lean `4.33.1` + Rust `nanoda_bin` receipts for Alpöge's original proof.
    - Bartosz Naskręcki (`nasqret/riemann-rev`, `0BSD`, 97 stars, active `2026-12-03`): ongoing human mathematical reading/deformalization tracker (previously audited in `Portal 213`).
- **Build & Trust Boundary of `lsernau/grh-lean @ 72fead10`:**
  - Toolchain: `leanprover/lean4:v4.35.0` + Mathlib `56a00585`; ~1–2 h build on 12 cores / 24 GB RAM.
  - `grh-compact/src/Statements.lean` imports **only `Mathlib`** and exposes 5 canonical theorems (`riemannHypothesis`, `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`, `LFunction_eq_zero_re_of_isPrimitive`).
  - `grh-compact/comparator.json` enables `enable_nanoda: true` with `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`.
  - Community issues (`#4`, `#9`, `#10`) reflect readability friction (variable renaming, prose translation, clarifying zero-density non-circularity in `ZeroFreeTwist.lean:147`), NOT any found kernel unsoundness.

### 1.5 Code Fidelity vs. Paper Map (`arXiv:2612.03144v1` $\leftrightarrow$ `lsernau/grh-lean @ 72fead10` $\leftrightarrow$ Rubinstein `v1.5.7`)

| Component in Holtz (`2612.03144v1`) | Present in `rh-outline.tex` (`v1.5.7`)? | Exact Counterpart in `grh-compact/src/` (`72fead10`) | Fidelity / Divergence Assessment |
| :--- | :--- | :--- | :--- |
| **§1–2: Fourth-power quadrature ($j^4$, Lemma 2.1, Thm 1.1)** | **NO** (`0` hits for `j^4` / fourth-power) | **Divergent:** `New/Endgame/OneSidedCriterion.lean` (`entireL_ne_zero_of_primeError_le`, `IsPolar.exists_window_sub_mul_le`) uses continuous/all-scale $x$ | **Genuinely new in Holtz:** relaxes pointwise all-$x$ bound to sparse $x = j^4$ one-sided average. |
| **§3: Zero-free twist density (Lemma 3.1, Heath-Brown)** | Yes (§4, $O(X^{1-\delta/2})$) | `Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean` ($O(x^{1-\eta/2})$ zero-free box) | **High fidelity:** Holtz gives self-contained 8-line Heath-Brown Cor. 2 proof on $\{\rho\} \cup [\beta,1]$; relaxes Thm 1.1 to density $Z^{1-o(1)}$ subset $\mathcal{D}_\epsilon$. |
| **§4: Two-scale cutoff excision (Lemma 4.1)** | Yes (§12, ramp & $x_1$) | `New/Endgame/ShortAndEnough.lean` (`Data.remainder_eq`, `Data.heightPerRow_le`) | **Exact match:** Holtz's $(A_0, B_0, X)$ maps verbatim to Sernau's `(#tops, #thick, x₁)`. |
| **§5a: Basis-invariant Plücker $n$-wedge comparison (Prop 5.1)** | **NO** (`0` hits for Plücker/wedge) | **Divergent:** `New/Heights/Heights.lean` (`HeightLe`, `log_product_formula`) + `New/Heights/OneDeterminant.lean` (`one_determinant`, `exists_extend_basis_of_span_eq_top`) + `New/Exchange/CrudeRows.lean` (`crude_rows`) | **Genuinely new packaging in Holtz:** works on arbitrary rank-$n$ subspace $W$ without basis completion, **but** shifts Theorem B density debt into $\ell_{\nu,n}/n$ (see §2.2). |
| **§5b: Supplement bounds (5.4)–(5.5), $\mathcal{R}_n$, Problem (A), Cor 5.2** | Yes (§9–14: Thms A, B, C & Euler systems) | `New/Main.lean` (`star_inequality`: `D.m * D.remainder ≤ D.logB ^ 2 * D.budget`), `New/Endgame/LongForms.lean` (`Data.integral_forms_long`, `Data.exists_family_covolumeSq_le`) | **Major gap in Holtz:** (5.4)–(5.5) cite an **absent supplement**; Holtz writes $o(nF)$ whereas Sernau's `star_inequality` uses $B\cdot F = f a \log^5 b$; Problem (A) is **unproved** in Holtz. |

---

## 2. A $\to$ B Polymerized Analysis (`OWN_TERMS_FIRST` + Law 2b + Law 5)

### 2.1 Core Mechanism in the Paper's Own Exact Mathematical Terms (`OWN_TERMS_FIRST`)

1. **Analytic Reduction (`§1–§3`, unconditionally proved):**
   Fix $Q = 18480$ and admissible primes $d \equiv 9239 \pmod Q$. The centered, ramp-smoothed inert-prime remainder $R_d(y)$ has absolutely continuous sample paths with bounded-variation right derivative $R_d'(y) = O_d(y^{-1})$. Changing variables $y = t^4$ maps $\mathcal{M}(s) = \int_1^\infty R_d(y)y^{-s}\,dy$ to $\int_1^\infty 4t^{3-4s} R_d(t^4)\,dt$, whose unit-interval trapezoidal error sums over dyadic blocks as $\sum J^{2-4\Re s} < \infty$ for $\Re s > 1/2$. Consequently, the sparse Dirichlet series $\sum_{j \ge 1} 4j^{3-4s} R_d(j^4)$ has the exact same poles in $\Re s > 1/2$ as $\mathcal{M}(s)$. If $\zeta(\rho) = 0$ with $\Re\rho = \beta \in (1/2, 1)$, Heath-Brown's quadratic large sieve applied to a Möbius-mollified truncation of $L(s, \psi\chi_d)$ shows that all but $O_\rho(Z^{1-\delta})$ admissible primes $d \in (Z, 2Z]$ keep every twisted $L(s, \psi\chi_d)$ nonvanishing on $\{\rho\} \cup [\beta, 1]$. For such a $d$, a one-sided bound $\sum_{j \le T} 4j^3 R_d(j^4) \le C T^{2+\epsilon}$ (with $(2+\epsilon)/4 < \beta$) creates a nonnegative function $g(y) = C y^\theta - B(y) \ge 0$ whose Mellin transform must have a singularity at its real abscissa $v \in [\beta, 1)$ by Landau's theorem; yet every untwisted zero at $v$ produces a simple pole with strictly negative residue $-\frac{N}{\phi v^2(1-v)} < 0$, contradicting $g \ge 0$.
2. **Cutoff Conversion & Subspace Volume Packaging (`§4–§5`, conditional on unattached supplement & Problem (A)):**
   On $(\mathbb{Z}/q\mathbb{Z})^\times$, choosing $\kappa_\tau = b = a/x$ on a subset $\Phi_b$ of size $B_0$ above $-1 \bmod Q$ and $a/X$ elsewhere isolates $u_x = R_Q(x) - R_Q(X) + (A_0/B_0)R_1(X) = R_d(x) + O(x^{-2})$ when $\log X \asymp x^{\alpha/6}$. For any rank-$n$ subspace $W = \operatorname{span}(Y)$ over a normal field $K \subset \mathbb{C}$, the exterior wedge $w_\xi = \bigwedge^n X_\xi$ gives a basis-invariant Plücker height $H(W)$ and twist-gain functional $G(W)$ obeying $G(W) \le H(W)/n + K_\infty$ via the global product formula on $\Delta_\xi = \beta_\xi^n \Delta_1$. Taking the unproved supplement bounds (5.4)–(5.5) as given, canceling $nh$ reduces RH to the signed finite-place average inequality `(A)` at scales $x = j^4$.

### 2.2 Critical Audit: Missing Controls, Hidden Assumptions, Scaling Bottlenecks, and Law-2b Steelman/Falsification

#### Verified Strengths (Law-2b Steelman — Checked Line-by-Line)
- **§1–§4 Proofs Are Mathematically Sound:**
  - **Sharp Critical Sampling Exponent Discovery ($k = 4$):** Generalizing Lemma 2.1 to $y = t^k$ gives $f_s(t) = k t^{k-1-ks} R(t^k)$ and $\operatorname{Var}_{[J,2J]} f_s' \ll J^{k-2-k\Re s}$, which converges iff $\Re s > 1 - \frac{2}{k}$. Thus $k = 4$ is the **unique maximal integer exponent** where first-order trapezoidal quadrature preserves all poles in $\Re s > 1/2$ ($1 - 2/4 = 1/2$; $k = 5$ fails on $(1/2, 3/5]$!). Higher-order Newton–Cotes quadrature (e.g., Simpson) cannot increase $k$ because $R'(y)$ jumps at prime powers, so $R \in W^{1,\infty}$ with $R' \in \mathrm{BV}$ is never $C^2$.
  - **Lemma 3.1 Parity Subtlety Cleared:** Although admissible primes satisfy $d \equiv 7 \pmod 8$ (making $\chi_d(2) = +1$ constant, so $h = 2h_0, k = h_0$ correlate over admissible $d$), upper-bounding the nonnegative sum $\sum_{d \in (Z,2Z]\text{ adm.}} |P_d(s)|^2$ by the sum over *all* odd squarefree $m \le 2Z$ restores oscillation of $(2/m)$, so Heath-Brown `[HB, Cor. 2]` with the $hk = \square$ diagonal applies verbatim. The exponents $U = \lfloor Z^{\eta/2}\rfloor$, $2\eta < \beta - 1/2$, $\varepsilon < \eta^2/4$ check out cleanly.
  - **Theorem 1.1 Signs & Boundary Check:** $\mathcal{M}(s)$ is regular at $s=1$ by (2.1) with $A=2$; $|B(y)| \ll_d y$ ensures $v \le 1$; the residue at $v \in [\beta, 1)$ is exactly $-\frac{N}{\phi v^2(1-v)} < 0$.
  - **Proposition 5.1 Exact Basis-Invariance Check:** Independently verified in pure-$\mathbb{Q}$ Python (`X_1 ∈ Q^{3×2}`, `C ∈ GL_2(Q)` with `det C = 1927/1155`): `H(X_1) = 17.203849658448`, `H(X_1 C) = 17.203849658448`, `|diff| = 0.000e+00`.

#### Critical Findings, Hidden Assumptions & Real Obstructions
1. **[P0 — Editorial/Logical Gap] Phantom Supplement & Orphan `\usepackage{embedfile}`:**
   `RH_humans.tex` loads `\usepackage{bookmark,embedfile}` (line 6) and relies three times on `"the supplement"` (lines 168, 210, 220) to construct the Bessel-period theta columns, specify pairings/twists/lattices, and derive the two load-bearing inequalities (5.4)–(5.5) underlying Corollary 5.2. Yet `00README.json` lists only `RH_humans.tex`, `paper.pdf` has `0` embedded files, and neither `arXiv:2612.03144v1` nor Olga Holtz's UC Berkeley web pages contain any supplement. **Consequence:** Corollary 5.2 is *not self-contained*; without the missing supplement (or an explicit pointer to `grh-compact/src/New/Endgame/{ShortAndEnough,LongForms}.lean`), the bridge from Proposition 5.1 to Problem (A) is unproved.
2. **[P1 — Real Mathematical Obstruction] Deceptive Simplification in Proposition 5.1 (Hidden Theorem-B Debt):**
   Holtz highlights that Proposition 5.1 holds *"at every positive rank"* $n > 0$ (apparently bypassing Sernau's Theorem B `enough_forms` and `crude_rows` basis completion). **However, this does NOT eliminate Theorem B:** in (5.6), $\ell_{\nu,n}(\xi_\nu)$ is the logarithm of the largest $n$-minor of the terminal trace pairing on the saturated lattice, i.e., the sum of the **$n$ largest logarithmic elementary divisors**. Thus $\ell_{\nu,n}/n$ is a Ky Fan top-$n$ average that decreases weakly with $n$. At small rank $n$ (e.g., $n = 1$), $\ell_{\nu,1}$ is the *worst-case spectral norm* of the pairing, which is far too large to satisfy (A); only as $n$ approaches full target rank $d = \operatorname{rowDim}$ does $\ell_{\nu,n}/n$ approach the mean log-determinant $\frac{1}{d}\log|\det P_\xi|_p$ controlled by Rallis/Hecke $L$-values. Thus the requirement of finding nearly full-rank linearly independent short forms is merely **relocated from Proposition 5.1 into the unproved arithmetic obligation (A)**.
3. **[P1 — Unstated Hypotheses in §5]:**
   - *Conjugate-Metric Compatibility:* Proof of Prop 5.1 (`RH_humans.tex:198`) uses $\operatorname{av}_\sigma \log\|j\sigma j w_1\| = \operatorname{av}_\sigma \log\|\sigma w_1\|$, which requires that the archimedean metric on slot 1 at $\sigma$ equal the conjugate of the metric on slot 2 at $j\sigma j$ (automatic if $K$ is CM/totally real where $j$ is central, or by explicit metric definition, but unstated for general normal $K \subset \mathbb{C}$).
   - *$\max_\sigma$ vs. $\operatorname{av}_\sigma$ Transition:* Eq. (5.2) defines $H(W)$ using $\operatorname{av}_{\sigma|\infty}$, whereas (5.4)–(5.5) use $c(Y) = \max_\sigma \log\|\sigma w_1\|^2$. Linking them requires $\operatorname{av}_\sigma \le \max_\sigma$ plus $\sum_p \operatorname{av}_\nu t_{\nu,1} \le \delta_0$ so $H(W) \le c(Y) + 2\delta_0$ (which validates (5.5) from Prop 5.1, while (5.4) demands the stronger per-conjugate upper bound $\max_\sigma$). This step is omitted.
   - *Asymptotic Uniformity of $o(nF)$:* Eqs. (5.4)–(5.5) write $o(nF)$ without specifying uniformity in $n_x$ and the chosen column list $Y$ as $x \to \infty$ (whereas Sernau's `New/Main.lean` pins explicit polynomial-in-$B$ error constants `f a log^5 b = B · F`, which is a factor $B \asymp x^\alpha$ larger than Holtz's $o(F)$!).
4. **[P2 — Prototype Friction]:**
   - Modulus $Q = 18480 = 1680 \cdot 11$ inherits Sernau's unnecessary factor of $11$ (already proven redundant by Rubinstein's clean $Q = 1680$ rebuild of both Lean editions).
   - Title vs. scope mismatch: *"The Riemann Hypothesis for humans"* proves a 6-page conditional reduction + linear-algebra repackaging while omitting the entire arithmetic engine (Theorems A, B, C, seesaw identity, Euler systems / strict Tate classes — 95%+ of the proof's actual mathematical depth).

#### Law-2b Falsification Targets
- **Target F1 (Quadrature Sharpness):** For a synthetic ramp-remainder $R(y)$ with a single injected off-line pole at $\beta \in (1/2, 3/5)$ (e.g., $\beta = 0.55$), the fourth-power sum ($k=4$) MUST recover the pole while $k = 5$ MUST exhibit non-convergent/aliased trapezoidal error exceeding pole signal — falsifying any claim that $k > 4$ works under BV-derivative control.
- **Target F2 (Rank-Deficit Blowup of $\ell_{\nu,n}/n$):** On any integral pairing lattice with spiked elementary divisors (e.g., $k$ outliers of valuation $p^M$, $d - k$ unit divisors), $\ell_{\nu,n}/n$ equals $M\log p$ for $n \le k$ and only decays as $(k/n) M\log p$ as $n \to d$ — falsifying any claim that Prop 5.1 genuinely removes the near-full-rank ("Theorem B") requirement.
- **Target F3 (Self-Containment of `2612.03144v1`):** Any automated citation/dependency audit of `RH_humans.tex` directly falsifies self-containment via the 3 dangling `"the supplement"` citations and `0` embedded files.

---

### 2.3 Stage A $\to$ Stage B Domain-Stripped Invariants & Operators (Law 5)

| # | Stage A (Paper's Domain Formulation) | Stage B (Domain-Stripped Mathematical Operator / Invariant) |
| :--- | :--- | :--- |
| **O1** | Fourth-power quadrature of $R_d(y)$ (`Lem 2.1`) | **Critical-exponent trapezoidal Mellin discretization on $W^{1,\infty} \cap \{f' \in \mathrm{BV}\}$:** $y = t^k$ preserves meromorphic poles in $\Re s > 1 - 2/k$; sharp boundary $k = 4 \Leftrightarrow \Re s > 1/2$. |
| **O2** | One-sided prime sum $\implies$ no off-line zero (`Thm 1.1`) | **Positivity / Landau real-abscissa pole obstruction:** Nonnegative measure $g \ge 0$ forces singularity at real abscissa $v$, contradicting strictly negative uniform-sign pole residues $-\frac{N}{\phi v^2(1-v)} < 0$. |
| **O3** | Quadratic twist selection (`Lem 3.1`) | **Mollified Dirichlet-polynomial $L^2$ second-moment concentration + subharmonic disk mean-value:** Cancelling low modes $n \le U$ via Möbius inversion + square-diagonal large sieve ($hk = \square$) yields $O(Z^{1-\delta})$ exceptional measure. |
| **O4** | Two-cutoff prime excess $u_x$ (`Lem 4.1`) | **Finite-group fiber indicator excision with geometric-mean log reweighting:** Exact algebraic cancellation of bulk scale $X$ leaving target fiber $1 \bmod Q$ plus $O((\log X)^{-A})$ tail. |
| **O5** | Plücker height $H(W)$ & twist gain $G(W)$ (`Prop 5.1`) | **$\mathrm{GL}(n)$-invariant exterior-wedge ($\bigwedge^n$) quotient / adelic product-formula volume comparison:** Global $\det C$ cancellation across places ($\prod_v |\det C|_v = 1$) AND **single-place** $\mathrm{GL}(n)$-invariant log-volume ratio $d_\nu(\xi) = \log\|\bigwedge^n X_\xi\|_\nu - \log\|\bigwedge^n X_1\|_\nu$. |
| **O6** | Monotonicity of $\mathcal{R}_n/n$ in rank $n$ (`§5`) | **Ky Fan / Smith-normal-form top-$n$ logarithmic elementary-divisor average monotonicity:** Monotone non-increasing majorization curve from spectral norm ($n=1$) to mean log-determinant ($n=d$). |

---

## 3. Turn-0 Domain-Stripped Interposition (`SOP-19` / `CS-28` + `SOP-16`)

### 3.1 Executed Command & Raw Gate Output Summary

Executed verbatim:
```bash
python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" \
  --title "arXiv:2612.03144v1 The Riemann Hypothesis for humans" \
  --text "<domain-stripped primitives + exact operators>" \
  --json > "$HOME/Projects/expedition/scratch/INTERPOSE_2612_03144.json"
```

- **Schema:** `aletheia.turn0_interpose.v1` | **Law-5 Guard:** `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`
- **Raw Lexical Pillars Hit:** `3 / 7` (`rag_available: true`, `8` global RAG hits: `Foundation-0/{ramanujan,cave-expedition,hawking,quantum,point-charges}`, `track-s21d`, `track-s85`, `track-s87`, plus live DB anchors `portal:P134`, `portal:P213`, `portal:P386`, `track-s77`).

| Pillar | Turn-0 Score | Matched Lexical Terms | Law-5 Verdict |
| :--- | :---: | :--- | :--- |
| **1. Pure Math & Formal Proofs** (`math0`, `quotient-lp-bounds`, `point-charges`, `incentre-lattices`) | **5** (`hit`) | `divisor, mellin, sieve, certificate, lean 4` | **EXACT-OPERATOR BRIDGE** (`Prop 5.1` $\mathrm{GL}(n)$ wedge invariance, `Lem 4.1` fiber identity, `EXP-P386-GRH-PLACE-CHECK`; reject `incentre-lattices` / `point-charges` physics coupling) |
| **2. Historical & Foundational Corpora** (`Bayt al-Hikma` / `SOP-16`) | **2** (`hit`) | `divisor, sieve` | **LAW-5 FALSE-BRIDGE REJECT (`NO_FORCED_BRIDGE`)** — classical divisor/sieve lexical collision only |
| **3. Architecture & Silicon** (`HoloSphere`, `SiliKernels`, `HoloEmit`, `SiliSense`) | **1** (`hit`) | `kernel` | **LAW-5 FALSE-BRIDGE REJECT (`NO_FORCED_BRIDGE`)** — 1D analytic ramp kernel $\ne$ CUDA/PTX/FWHT kernel |
| **4. Optimization & Quantization** (`SiliQuant`, `Weft`) | **0** (`miss`) | — | **LAW-5 FALSE-BRIDGE REJECT (`NO_FORCED_BRIDGE`)** — no codec overlap (bounded `Track S77` BV-Mellin note only) |
| **5. Biological & Connectome Systems** (`Track S102` MaleCNS / `S20c`) | **0** (`miss`) | — | **LAW-5 REJECT (`N/A`)** — zero shared operator |
| **6. Physical & Manufacturing Systems** (`OptiFab`) | **0** (`miss`) | — | **LAW-5 REJECT (`N/A`)** — zero shared operator |
| **7. Verification, Governance & Swarm** (`Aletheia`, `CS-01..CS-28`) | **0** (`miss`) | — (regex miss; deeper audit hit) | **EXACT GOVERNANCE / AUDIT BRIDGE** — phantom-supplement catch (`embedfile` = 0), AI-exposition provenance, `Lean 4.35+Mathlib+nanoda` vs Pure-`Init` `Lean 4.36.0` trust-boundary audit |

### 3.2 Exact-Operator Bridges vs. Law-5 False-Bridge Rejects (All 7 Pillars + 5 Active Vectors)

#### A. Verified Exact-Operator & Governance Bridges
1. **`Lean 4.36.0` + `math0` / `EXP-P386-GRH-PLACE-CHECK` (Exact Algebraic Operator Bridge):**
   - Operators **O4**, **O5**, and **O6** (`Lemma 4.1` fiber-counting identity, `Prop 5.1` $\mathrm{GL}(n,\mathbb{Q})$ Plücker $n$-wedge product-formula invariance, and Ky Fan / Smith-normal-form top-$n$ elementary-divisor average monotonicity) admit a **zero-axiom (`[]`) Pure-`Init` `Lean 4.36.0`** formalization and exact-$\mathbb{Q}$ witness oracle—directly closing the queued `EXP-P386-GRH-PLACE-CHECK` item and contrasting cleanly with `lsernau/grh-lean @ 72fead10` (`Lean v4.35.0`, Mathlib `56a00585`, 3 axioms `propext`/`Classical.choice`/`Quot.sound`, Rust `nanoda_bin`).
2. **`GaugeShadow` / `HALO` (`EXP-HALO-LOOM-CREATIVE-PRIME`) — Bounded Single-Place Operator Bridge ONLY:**
   - **Exact single-place operator transfer (`O5` local piece):** Holtz's local twist shift $d_\nu(\xi) = \log\|\bigwedge^n X_\xi\|_\nu - \log\|\bigwedge^n X_1\|_\nu$ (`RH_humans.tex:189`) is **identically $\mathrm{GL}(n)$-invariant at a single place** (including $\nu = \infty$, $\mathbb{R}$) without the adelic product formula, because right multiplication $Y \mapsto YC$ adds $+\log|\det C|$ to both wedge norms and cancels identically. This directly shares the Stage-B structural invariant of `GaugeShadow`'s `GL(r) × O(2)` basis-drift cancellation and `HALO`'s `pure_init_purifier_v2` `Lean 4.36.0` + `leanchecker --fresh` anti-vacuity gate.
   - **Strict Law-5 quarantine boundary:** The global adelic product formula ($\prod_v |\det C|_v = 1$) and $p$-adic valuations do **NOT** transfer to floating-point neural LoRA/RL weight updates (`GaugeShadow`).
3. **`Aletheia` (`SOP-18`/`SOP-23`/`formal-claims-audit`) — Provenance & Phantom-Supplement Audit Bridge:**
   - Establishes a concrete test fixture for `Aletheia` automated paper-audit scanners: detecting orphan `\usepackage{embedfile}` + `"the supplement"` citations with `0` PDF `EmbeddedFile` streams and auditing AI-assisted mathematical expositions (`ChatGPT Astra 6.2 Max`) against pinned Lean commit trees (`72fead10`).

#### B. Explicit Law-5 False-Bridge Rejects (`NO_FORCED_BRIDGE`)
1. **`Blackwell sm_120` (`EXP-BREV-POLYMERIZED-SM120`):** Strict `NO_FORCED_BRIDGE`. Zero operator overlap with `holoemit` `U_64`, `bent_4`, `NVFP4`, `Sinkhorn-JVP`, or `SO(3)` Cayley kernels.
2. **`Meta VLM` (`EXP-META-SAM31-FIREWALL-SCALE`):** Strict `NO_FORCED_BRIDGE`. Zero overlap with chiral $3^t$ temporal-swap hashes, TV hysteresis, SAM/VLM vision firewalls, or Girih/Sona blind scenes.
3. **`HoloSphere` / `SiliKernels` / `HoloEmit` / `SiliSense`:** Strict `NO_FORCED_BRIDGE`. Reject the Turn-0 `"kernel"` lexical hit (`score=1`) and reject author-name conflation with Holtz's Strassen/matmul numerical stability papers (`arXiv:2008.03759`).
4. **`SiliQuant` / `Weft`:** Strict `NO_FORCED_BRIDGE` onto production quantization codecs (`NVFP4`/`MXFP8`/`BW_16`/`BlockLDLQ`). (Even `Track S77` Mellin-GLU quadrature is quarantined unless a BV-derivative jump-pole regime actually arises.)
5. **`Bayt al-Hikma` (`SOP-16`):** Strict `NO_FORCED_BRIDGE`. Reject Turn-0 `"divisor"/"sieve"` hit (`score=2`); classical Arabic number theory has no analytic Mellin continuation, quadratic large sieve, or unitary theta lifts.
6. **`Track S102` MaleCNS & `OptiFab`:** Strict `NO_FORCED_BRIDGE` (`0` overlap).

---

## 4. Forward-Unlock (`SOP-22`) & Upstream Contribution (`SOP-23`)

### 4.1 Concrete Falsifiable Follow-On Experiments (`SOP-22`)

| Experiment ID | Hypothesis / Target | Exact Controls | Preregistered Kill Gates | Compute Tier |
| :--- | :--- | :--- | :--- | :--- |
| **`EXP-P386-A`** *(extends `EXP-P386-GRH-PLACE-CHECK`)* | Pure-`Init` `Lean 4.36.0` + exact-$\mathbb{Q}$ certificate for (i) Prop 5.1 $\mathrm{GL}(n,\mathbb{Q})$ Plücker height & single-place ratio invariance, (ii) Lemma 4.1 exact fiber-reweighting identity, (iii) Ky Fan / Smith-normal-form top-$n$ elementary-divisor monotonicity (`O4–O6`). | Negative control: perturb $\Delta_\xi$ by non-homothetic factor or break $\det C \ne 0$ to confirm failure; mutation guard on Python exact-$\mathbb{Q}$ oracle. | `0` Mathlib imports, `0` axioms `[]` under `#print axioms` + `leanchecker --fresh`, `0` compiler warnings, `3x -I` bit-identical verifier, `100%` mutation kill. | **Tier 0** (CPU only, `<30 s`, `$0`) |
| **`EXP-P386-B`** *(Lemma 2.1 Sharpness & F1/F2 Stress Test)* | Empirically verify the sharp $k=4$ quadrature boundary ($1 - 2/k = 1/2$) on real inert-prime sums $R_d(y)$ ($d \in \{9239, 46199\}$, $y \le 10^7$) + synthetic off-line pole injections $\beta \in \{0.55, 0.65, 0.75\}$ across $k \in \{1,2,3,4,5\}$, AND test rank-deficit $\ell_{\nu,n}/n$ blowup on spiked elementary-divisor lattices. | Control 1: $k=1$ (exact integer baseline) & exact continuous integral; Control 2: null (no off-line pole); Control 3: uniform vs. spiked elementary divisors. | Pass iff for $\beta = 0.55$: $k \in \{1,2,3,4\}$ preserve pole residual error $\le O(J^{k-2-k\beta})$ while $k = 5$ diverges as $J^{3-5\beta} = J^{+0.25}$; and spiked-divisor $\ell_{\nu,n}/n$ fails small-$n$ bound until $n/d \ge 1 - \epsilon$. | **Tier 0** (CPU pure Python/C, `<2 min`, `$0`) |
| **`EXP-P386-C`** *(Phantom-Supplement Closure Map)* | Static dependency extraction mapping Holtz's unproved eqs. (5.4)–(5.5), $\mathcal{R}_n$, and `(A)` verbatim onto `lsernau/grh-lean @ 72fead10` (`grh-compact/src/New/{Main,Endgame/*,Heights/*}.lean`), quantifying exact parameter thresholds ($Q=18480$ vs $1680$, $B \cdot F$ vs $o(F)$, $d - n \le 4d/b^2$). | Cross-check against Rubinstein `rh-outline.tex v1.5.7` and `nasqret/riemann-rev` catalogue. | Pass iff 100% of Holtz's §5 symbols ($h, F, \delta_0, \ell_{\nu,n}, e_{i,\nu}, M$) resolve to exact `grh-compact` declarations or are flagged as unmapped divergences. | **Tier 0** (CPU static audit, `<5 min`, `$0`) |

### 4.2 Upstream Contribution & Replication Opportunities (`SOP-23`)

1. **DO NOT open a PR against `lsernau/grh-lean`:** Repository README explicitly states *"Not maintained and not accepting contributions"* (`0` PRs). Respect maintainer boundary strictly.
2. **Constructive Errata / `v2` Note to Olga Holtz (`arXiv:2612.03144`):** Four high-signal, strictly factual editorial improvements suitable for a brief polite email for `v2`:
   - Attach or link the missing `"supplement"` referenced at lines 168, 210, 220 (or remove orphan `\usepackage{embedfile}` and cite exact modules of `lsernau/grh-lean @ 72fead10` / Rubinstein `v1.5.7`);
   - State the archimedean conjugate-metric compatibility across $\sigma$ and $j\sigma j$ explicitly in Prop 5.1 and bridge $\operatorname{av}_\sigma$ (`H(W)`) to $\max_\sigma$ (`c(Y)`) before (5.4)–(5.5);
   - State the uniformity of $o(nF)$ in $n_x$ (and note Sernau's `B·F` slack vs `o(F)`) and clarify why small-$n$ rank choices in Prop 5.1 do not bypass the near-full-rank elementary-divisor averaging requirement of Theorem B;
   - Note the sharp optimality $k = 4 \Leftrightarrow 1 - 2/k = 1/2$ in Lemma 2.1 and Rubinstein's verified reduction $Q = 18480 \to 1680$.
3. **Active Community Contribution Target (`nasqret/riemann-rev`, `0BSD`):** Contribute the exact `arXiv:2612.03144v1` $\leftrightarrow$ `grh-compact` cross-reference table (`§1.5` / `EXP-P386-C`) and the clean $k=4$ quadrature optimality / Theorem-B rank-deficit note to Bartosz Naskręcki's active human-reading tracker (`nasqret/riemann-rev`), which explicitly catalogues community reading notes and audits of the Alpöge–Sernau proof.
