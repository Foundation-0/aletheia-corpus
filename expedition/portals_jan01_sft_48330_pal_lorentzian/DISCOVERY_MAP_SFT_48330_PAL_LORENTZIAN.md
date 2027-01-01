# Phase-1 Discovery Map: `Pal_n` Lorentzian Dichotomy, 3D Ising Paper I Char-2 Hasse-Jet × SFT Theorems 10–45, `arXiv:2612.48330v1` Marshall/AKLT/Ogata Obstructions, and Pickett–Coleman 2-Adic Hankel Acceleration (`#9450`)

- **Scope & Strict Phase-1 Wall (`LPI-479`):** Pure mathematical bedrock discovery and exact-arithmetic verification only (`0` Lean files, `0` Mathlib, `0` PR drafts, `0` Grok, `0` Astra, `0` third-party PRs).
- **Independent Exact Oracle:** `portals_jan01_sft_48330_pal_lorentzian/probe_sft_48330_pal_lorentzian.py`
  - **Script SHA-256:** `3e3581bd0e82c11659c4ad0cac66c070e7fc102eda6f364c54ec2035d20cfc35`
  - **AST Hygiene:** `asserts=[]`, `floats=[]`, `float_calls=[]`, stdlib `int`/`Fraction` only, `PYCACHE_DIRS=[]`
  - **R4 3/3 Byte-Identical (`-I -B`, `-I -O -B`, `-I -B -W error`):** all `RC=0`, `stderr_len=0`, stdout SHA-256 `190301da3cec9f933c3aeb08d1528214bac88e5ff814681488f3c1e93514919d`, `REPORT_SHA256=00cf1de28ecb908b78eb35e571e1886340611b07f476a5ab1cb1ddd70ce3f9d2`, **`11/11` PASS (`ALL_VERIFICATIONS_PASSED`)**.
- **Mirrored T0 Sources:** `sources/SFT_PAPER.pdf` (`1,230,919 B`, 42 pp., Maria Smith, Ernos Labs, Ed. 5.0, byte-identical to Zenodo `25639992`), `sources/arxiv_2612_48330v1.html` (`2,107,690 B`, Stefan Teufel, *Edge spins and the low-energy spectrum of open quantum spin chains*, Dec 30, 2026), `sources/divisbyzero_pi_cf.html` (`98,331 B`, Dave Richeson on Pickett & Coleman, *AMM* Dec 2008), and `3d-ising-formalization-evidence/3d-ising-lean/` Paper I (`arXiv:2612.02396v1`, `Challenges/PaperI.lean`, `Ising/Shared/Theta/`, `Ising/Shared/LowTemperature/`).

---

## 0. Step-0 Anti-Dupe Delta Matrix (Zero Overlap with Prior `N2`, `N3`, and `#9436`/`math0#34`)

| Target | Already Covered in Prior Maps (`N2` / `N3` / `#9436`) | Brand-New Untouched Bedrock in This Map (`#9450`) |
|---|---|---|
| **Vein 1:** `Pal_n` (`#9436` `U-2` Re-Entry) | `#9436` / `math0#34` proved 3D $T_6$ girth-4 lock, $-12\binom{2n}{n-4}y^8$ plaquette defect, 3D $k=1$ ULC ratio $\frac{2n-1}{2n+2}$, and posed `U-2` conjecture: *are $\mathrm{Pal}_n^G$ Lorentzian / log-concave for all ferromagnetic graphs $G$?* | **Completely resolves `U-2`:** (1) Universal closed-form ULC failure across **every** $2d$-regular graph with $|V| \ge n+2$ ($d=2$: $\frac{n+1}{n+3}$; $d \ge 3$: $\frac{(d-1)n-1}{(d-1)(n+1)}$) + exact finite-volume complement shift ($K_5, n=4$: $294 \to 290$, ratio $21/29$); (2) Exact $n=1$ **Degree-Tail Survival Theorem** $\mathrm{Pal}_1^G(y) = \sum_k \Pr_v(d_v > k) y^k$ **refuting** ordinary log-concavity (denormalized Lorentzianity) on simple unweighted connected even-degree ferromagnetic graphs (`Windmill W_3`, `K_{2,6}`, `K_3(1,1,5)`, `K_{1,3}`) vs. gapless controls (`Bowtie W_2`, `K_{2,4}`); (3) Universal $n=2$ strict log-concavity ramp proof for **every** $2d$-regular graph. |
| **Vein 2A:** `3d-ising-formalization-evidence` Paper I (`arXiv:2612.02396v1`) | `#9436` audited Paper II (`arXiv:2612.31314v1`) only; Paper I (`lowT_formal_main` Thm 3.1, `artTower_growthStatement_holds` Thm 4.5 / 6.4, `bulkModTwo_frobenius`) was **completely untouched**. | Independent polyomino verification of Thm 3.1 (`d(m) = floor(m^2/4)`, parity `1`/`2`, strict superadditivity, mod-2 Jacobi-theta skeleton $\sum q^{k^2} u^{2k}$); from-scratch 3D cubic closed-walk verification of `bulkModTwo_frobenius` $(1+z^2)^3 \bar{\Phi}(z/(1+z^2)) = \mathfrak{J}(z)^8 \pmod 2$ through degree 48; exact Frobenius-4 jet silence (`a_j(\bar{G})=0` for $4\nmid j$) & unsaturated $\mathbb{F}_2$-dimensions $\dim \mathcal{W}_U(N), \dim \mathcal{W}_{\mathfrak{J}}(N), \dim \mathcal{W}_{\bar{G}}(N)$ (`N=0..8`), colliding directly with `definition#77/#78` Witt–Hasse towers. |
| **Vein 2B:** `SFT_PAPER.pdf` (`Zenodo 25639992`, Ed. 5.0) | `N3` audited Theorems 1–8 (`2`-to-`1` Fold fiber conflation) and noted the high-level `Q ⊕ J` gap. | Full audit of untouched **Theorems 10–45**: classifies 38 repackagings of 2-to-1 fiber non-invertibility (`N0`), identifies Thm 35–36 as a halting finite-state Baker's-map retrieval frame (`N0`), exposes Thm 23–27 (`D[n] = D^{2^n}`) as a degenerate finite-codimension shadow of Paper I's char-2 Hasse–Frobenius tower (`N1`), and isolates the genuine Hensel-lifted 3-adic odometer $\operatorname{ord}_{3^{n+1}}(2) = 2\cdot 3^n$ in Thm 18 & 42–45 (`N1`). |
| **Vein 3:** `arXiv:2612.48330v1` (Stefan Teufel) | `N3` audited the bulk-gap / half-chain decoupling framework (`Thm 2.1–2.3`) at macro level. | Untouched **Sections 4, 6, 7.4, 8**: (1) Exact non-asymptotic finite-$L$ closed forms for spin-1 AKLT edge magnetization $\langle S_j^z \rangle_L$ & singlet/triplet end-to-end correlations $\langle \mathbf{S}_1\cdot\mathbf{S}_L\rangle_L$ (exact decay rate $c = \ln 3$ and $L=2 \to 3$ sign flip); (2) **Brand-new `N2` Marshall/Stoquastic No-Go Obstruction** joining `Cor 4.5` & `Prop 6.2` (proving NO unfrustrated Marshall-consistent bulk spin-$S$ boundary cluster can collapse even-$S$ degeneracy, forcing non-stoquastic frustration at exact minimal range $n=2$); (3) Exact algebraic global minimum $(8\sqrt{2}-3)/17 > 8/17$ of `Cor 7.8` dimer gap & exact Pythagorean `Cor 8.5` Halmos dilation. |
| **Vein 4:** `divisbyzero` Pickett–Coleman / Euler–Wallis CF | `N2` noted the basic equivalence to Wallis's product and slow convergence. | Identifies the CF tail as the **Tangent-number Stieltjes S-fraction** $S(z) = \sum (-1)^n T_{2n+1} z^n$; proves exact closed-form Hankel determinants $H_n^{(0)}, H_n^{(1)}$ and 2-adic valuations $v_2(H_n^{(0)}) = 0,2,8,16,30,46$ & $v_2(H_n^{(1)}) = 1,5,12,23,38,56$ (direct **`kernels#134`** Dixon 2-adic obstruction: singular mod 2 for all $n \ge 2$); proves exact reduced 2-adic law $v_2(W_{2m}) = 4m - 2 s_2(m)$ (`v_2(den)=0`, converging 2-adically to $0$ while Archimedeanly to $\pi/2$); proves exact polynomial-certified **$O(1/m^2)$ Wallis bracket acceleration** (`>16m`-fold width collapse via `num - den = -1` and `num - den = 3m + 4`). |

---

## 1. Vein 1 — `Pal_n` Brändén–Huh Lorentzianity & Denormalized-Lorentzian Graph Dichotomy (Law-1 Re-Entry from `#9436` `U-2`)

- **Verdict:** **`ESCALATE_TO_PROVER`** · **Tag:** **`N2` (Complete Resolution of `#9436` `U-2`)**
- **Oracle Checks:** `V1.1`, `V1.2` (`PASS`)

### 1.1 Exact Theorems Proved (`N2`)
Recall Brändén–Huh (2020): for a degree-$D$ positive polynomial $P(y) = \sum_{k=0}^D a_k y^k$, its homogenization $\sum a_k y^k z^{D-k}$ is **Lorentzian** iff $(a_k)$ is **ultra-log-concave (ULC)** of degree $D$ ($k(D-k) a_k^2 \ge (k+1)(D-k+1) a_{k-1} a_{k+1}$), whereas its **denormalized** homogenization $N(P)(y, z) = \sum \frac{a_k}{k!(D-k)!} y^k z^{D-k}$ is Lorentzian iff $(a_k)$ is **ordinary log-concave (LC)** ($a_k^2 \ge a_{k-1} a_{k+1}$).

1. **Theorem V1-A (Universal Regular-Graph ULC / Brändén–Huh Lorentzian Obstruction, `N2`):**
   Let $G = (V, E)$ be **any** $2d$-regular ferromagnetic graph (finite with $|V| \ge n + 2$, or infinite such as $\mathbb{Z}^d$ or the Bethe tree $T_{2d}$). For every $n \ge 1$ (with $d \ge 3$) or $n \ge 2$ (with $d = 2$), $\deg \mathrm{Pal}_n^G(y) = (d - 1)n$, and the leading three coefficients $(a_0, a_1, a_2)$ are **completely independent of graph topology** (girth, cycles, transitivity):
   - For $d \ge 3$: $C_n^G(y) \equiv \frac{1}{2}\binom{2n}{n} \pmod{y^3} \implies (a_0, a_1, a_2) = a_0\bigl(1, n, \frac{n(n+1)}{2}\bigr)$, giving exact $k = 1$ ULC ratio
     $$R_{\mathrm{ULC}}(k=1) = \frac{(d-1)n - 1}{(d-1)(n+1)} = 1 - \frac{d}{(d-1)(n+1)} < 1 \qquad (\forall d \ge 3,\ \forall n \ge 1).$$
   - For $d = 2$: $G_1(y) = -y^2$ shifts $a_2$ to $a_0 \frac{n(n-1)(n+3)}{2(n+1)}$, giving exact $k = 1$ ULC ratio
     $$R_{\mathrm{ULC}}(k=1) = \frac{n+1}{n+3} < 1 \qquad (\forall n \ge 2).$$
   - **Immediate Corollary (Universal Non-Real-Rootedness):** By Newton's inequality (real-rooted $\implies$ ULC), $\mathrm{Pal}_n^G(y)$ is **never** real-rooted and **never** Lorentzian for any $2d$-regular graph ($|V| \ge n+2$) whenever $(d \ge 3, n \ge 1)$ or $(d = 2, n \ge 2)$.
   - **Sharp Finite-Volume Complement Threshold (`|V| = n + 1`):** On $K_5$ ($d=2, |V|=5$) at $n = 4 = |V| - 1$, complementary 1-vertex cuts ($|S| = 4 \implies |V \setminus S| = 1$, half-cut $2$) contribute $-4 y^2$ to $C_4^{K_5}(y)$, shifting $a_2: 294 \to 290$ and lifting $R_{\mathrm{ULC}}(k=1)$ from $5/7$ to exact **$21/29 < 1$** (verified in `V1.1`).

2. **Theorem V1-B (Exact $n=1$ Degree-Tail Survival Characterization & Refutation of General-Graph Denormalized Lorentzianity, `N2`):**
   For **any** finite weighted ferromagnetic graph $G = (V, E, w)$ (in $y = e^{-4K}$ when all weighted vertex degrees are even with half-degrees $d_v$, or in $u = e^{-2K}$ for arbitrary degrees $d_v$),
   $$\mathrm{Pal}_1^G(y) = \frac{1 - \frac{1}{|V|}\sum_{v \in V} y^{d_v}}{1 - y} = \sum_{k=0}^{d_{\max}-1} \Pr_{v \sim \mathrm{Unif}(V)}(d_v > k)\, y^k.$$
   Hence $\mathrm{Pal}_1^G$ is ordinary log-concave (denormalized Lorentzian) **if and only if** the vertex degree tail $S(k) = \Pr_v(d_v > k)$ is log-concave. Any graph with a degree gap $d_{\min} \le d_{\max} - 2$ exhibits a plateau $S(d_{\min}) = S(d_{\min}+1) = p \in (0,1)$ after $S(d_{\min}-1) = 1$, forcing $p^2 < 1 \cdot p$ and **immediately breaking denormalized Lorentzianity**:
   - **Minimal simple, unweighted, connected, all-even-degree witness (`y`):** **Windmill $W_3$** ($7$ vertices, $9$ edges, half-degrees $\{3,1,1,1,1,1,1\}$): $\mathrm{Pal}_1 = [1, 1/7, 1/7]$ fails LC at $k=1$ (`ratio = 1/7`), AND fails at **all** $n = 1, 2, 3, 4$ (`n=2`: $[3, 12/7, 15/7, 2/7, 1/7]$, `ratio = 16/35` at $k=1$; `n=3`: `168/205`; `n=4`: `1369/1750`).
   - **Minimal simple, unweighted, connected, bipartite, all-even-degree witness (`y`):** **$K_{2,6}$** ($8$ vertices, $12$ edges, half-degrees $\{3,3,1,1,1,1,1,1\}$): $\mathrm{Pal}_1 = [1, 1/4, 1/4]$ fails at **all** $n = 1, 2, 3, 4$ (`n=1`: `1/4`; `n=2`: `4/5`; `n=3`: `2401/4059`; `n=4`: `30000/33089`).
   - **Minimal 3-vertex weighted even-degree witness (`y`):** **$K_3(1,1,5)$** (half-degrees $\{3,3,1\}$): fails at $n=1$ (`[1, 2/3, 2/3]`, `ratio = 2/3`) while recovering LC at $n = 2, 3, 4$.
   - **Minimal simple unweighted general-degree witness (`u`):** **Star $K_{1,m}$ ($m \ge 3$)** fails at $n=1$ (`ratio = 1/(m+1)`) and $K_{1,3}$ fails for all $n = 1..4$.
   - **Sharp Gapless Controls:** Removing the hub-degree gap (`deg_hub: 6 -> 4`, giving **Bowtie $W_2$** and **$K_{2,4}$**) restores **`0` LC failures** across all $n = 1..4$.

3. **Theorem V1-C (Universal $n = 2$ Strict Log-Concavity for Every $2d$-Regular Graph, `N2`):**
   On **every** $2d$-regular graph $G$, $[z^2]\log Z_G$ depends only on $d$ (zero cycle/girth dependence), yielding the exact universal ramp
   $$\mathrm{Pal}_2^G(y) = [3, 6, \dots, 3d,\ 3d-1, 3d-2, \dots, 2d+1],$$
   which is **strictly log-concave (denormalized Lorentzian)** everywhere with exact margins $+9$ (rising ramp), $+(12d-3)$ (peak $k=d-1$), and $+1$ (descending ramp). All tested regular graphs (`T_4..T_{12}` $n=1..5$; `K_5, Oct, K_{4,4}, K_7, TwoK_5` $n=1..4$; `Z^3` $n=1..34$ in `#9436`) have **`0` ordinary LC failures**, refining `U-2` to the **Regularity Denormalized-Lorentzian Conjecture**.

### 1.2 `SOP-27` Why-Peel (`T1–T4`)
- **T1 (Symptom):** `Pal_n` on $\mathbb{Z}^3$ is log-concave (`34/34`) yet fails ULC (`34/34`) and real-rootedness.
- **T2 (Mechanism):** Dividing $C_n(y) = a_0 + O(y^d)$ by $(1-y)^n$ forces a rigid Pascal-binomial prefix $a_0(1 + ny + \binom{n+1}{2}y^2)$ for $d \ge 3$, whose $k=1$ curvature $a_1^2/(a_0 a_2) = 2n/(n+1)$ always falls below the ULC threshold $2D/(D-1) > 2$.
- **T3 (Obstruction):** For non-regular graphs, $\mathrm{Pal}_1^G$ is literally the vertex degree tail survival function $S(k)$, so degree heterogeneity (a hub-leaf gap) destroys even ordinary log-concavity immediately at $n=1$.
- **T4 (Coordinate-Free Principle):** Vertex-degree uniformity (regularity) is the exact boundary separating ordinary log-concavity (denormalized Lorentzianity) from survival-plateau failure, while the Lee–Yang cusp divisor $(1-y)^n$ universally obstructs full Brändén–Huh Lorentzianity for all $d \ge 2$.

---

## 2. Vein 2 — 3D Ising Paper I (`arXiv:2612.02396v1`) Mod-2 Hasse-Jet & Low-T Isoperimetry × `SFT_PAPER.pdf` Theorems 10–45 × `definition#77/#78`

- **Verdicts:** Paper I (`arXiv:2612.02396v1`) -> **`ESCALATE_TO_PROVER`** (`N2`); `SFT_PAPER.pdf` (`Zenodo 25639992`) -> **`HOLD_NO_PR`** (`N0` on PE/QS/CH refutation claims; `N1` on isolated Thm 18 3-adic odometer & Thm 23–27 shift shadow).
- **Oracle Checks:** `V2.1`, `V2.2`, `V2.3` (`PASS`)

### 2.1 Paper I (`arXiv:2612.02396v1`) Untouched Mathematical Bedrock (`N2`)
Unlike Paper II (whose boxed `Thm 8.2` fails across all 34 published rows), Paper I's `Challenges/PaperI.lean` formalizes two genuine, deep algebraic differential-transcendence engines:

1. **Low-T Isoperimetric Parity & Capped-Convexity Obstruction (`lowT_formal_main`, Thm 3.1, `V2.1`):**
   - For the anisotropic 3D plus-boundary reduced pressure $f(q, u) = \sum_{m \ge 2} a_m(q) u^m$ ($q = e^{-4K_x}$, $u = e^{-4K_\perp}$), independent polyomino enumeration (`m=2..6`) confirms $\deg_q a_m = d(m) = \lfloor m^2/4 \rfloor$ (`1, 2, 4, 6, 9`), with **0** shapes exceeding $d(m)$ and exact extremal count **`1` for even $m$** (unique $k \times k$ square) and **`2` for odd $m$** ($k\times(k+1)$ and $(k+1)\times k$ rectangles).
   - Strict superadditivity $d(m_1) + d(m_2) < d(m_1 + m_2)$ ($\forall m_1, m_2 \ge 2$) forces every multi-slice or multi-polymer Mayer cluster strictly below $d(m)$, while the discrete curvature jump $d(N) - d(N-1) = \lfloor N/2 \rfloor \to \infty$ kills every ADE over $\mathbb{C}(q, u)$ (`lowT_not_ADEu_of_degree`).
   - **New `N2` Observation:** Modulo 2, all odd-$m$ leading terms vanish ($2 \equiv 0 \pmod 2$), isolating the exact **Jacobi-theta quadratic lacunary skeleton** $\sum_{k \ge 1} q^{k^2} u^{2k}$.

2. **Direct 3D Cubic-Walk $\leftrightarrow$ Level-3 Modular $\eta$-Quotient Bridge & Frobenius-4 Hasse-Jet Silence (`artTower_growthStatement_holds` & `bulkModTwo_frobenius`, Thm 4.5 / 6.4, `V2.2`):**
   - Counting 3D simple-cubic closed walks $u_{2k} = \sum_{a+b+c=k} \frac{(2k)!}{(a!b!c!)^2}$ (`6, 90, 1860, 44730, 1172556, 32496156, ...`) and forming $\Phi(t) = \exp(-\sum_{m \ge 1} u_m t^m / m) \in 1 + t\mathbb{Z}[[t]]$ (verified exact integers through $t^{48}$), our independent oracle confirms **bit-for-bit through degree 48**:
     $$(1 + z^2)^3 \bar{\Phi}\!\left(\frac{z}{1 + z^2}\right) = \mathfrak{J}(z)^8 = \bar{E}_{3\mathrm{D}}(z^4) \pmod 2,$$
     where $\mathfrak{J}(z) = J(s(z))$, $J(s) = E(s)^{-6} E(s^3)^3 D(s)^3 D(s^3)^9$, $z(s) = s(E(s^3)/E(s))^{12}$, and $(1 + z(s)) E(s)^9 = E(s^3)^3 \pmod 2$ (verified to deg 170).
   - **Exact Frobenius-4 Hasse-Jet Silence & Unsaturated Dimensions (`V2.2`):** Because $\bar{G}(z) = \bar{E}_{3\mathrm{D}}(z^2) = \mathfrak{J}(z)^4$ is a 4th power in $\mathbb{F}_2[[z]]$, Lucas's theorem forces $a_j(\bar{G}) = 0$ for **every** $4 \nmid j$ and $a_{4r}(\bar{G}) = a_r(\mathfrak{J})^4$. Direct $\mathbb{F}_2$-Gaussian elimination at truncation 160 yields exact unsaturated weighted-span dimensions (`N = 0..8`):
     - $\dim_{\mathbb{F}_2} \mathcal{W}_U(N) = [1, 3, 7, 13, 22, 35, 53, 75, 103]$,
     - $\dim_{\mathbb{F}_2} \mathcal{W}_{\mathfrak{J}}(N) = [1, 3, 7, 14, 26, 44, 72, 107, 150]$,
     - $\dim_{\mathbb{F}_2} \mathcal{W}_{\bar{G}}(N) = [1, 2, 3, 4, 6, 8, 10, 12, 16]$ (purely linear $N+1$ for $N \le 3$ until $a_4(\bar{G}) = a_1(\mathfrak{J})^4$ turns on at $N=4$!), certifying `artIndep_weight_transport`'s factor `16 = 4 × 4` ($\dim \mathcal{W}_U(N) \le \dim \mathcal{W}_{\mathfrak{J}}(4N) \le \dim \mathcal{W}_{\bar{G}}(16N)$) as structurally sharp.
   - **Verified Bare-Operator Collision with `definition#77` (`MotivicWittHodgeShtukaCore`, 159 thms) & `definition#78` (`TamagawaB21DeltaEisensteinCore`, 105 thms):** Both `definition#77`'s Stepanov–Cartier Witt cocycle (`k D^[k](phi_g(f)) = p (k Omega_k) f'(x^p) mod p^2`, where Hasse derivatives vanish on $p$-th powers for $0 < k < p$ and undergo Babbage unit-promotion at $k = p$) and Paper I's `artTowerC5_frob_gen_mem` (`a_j(f^4) = 0` for $4 \nmid j$, $a_{4j}(f^4) = a_j(f)^4$) are instances of the exact same characteristic-$p$ Hasse–Frobenius filtration $D^{[k]} \circ \mathrm{Frob}^r = \mathbf{1}_{p^r \mid k} \mathrm{Frob}^r \circ D^{[k/p^r]}$.

### 2.2 `SFT_PAPER.pdf` (`Zenodo 25639992`, Ed. 5.0) Full Audit of Untouched Theorems 10–45 (`V2.3`)
Reading all 42 pages (`2,371` lines, Theorems 1–45) settles SFT completely:
- **No hidden refutation of PE, QS, or CH exists anywhere in Theorems 10–45 (`N0`, `HOLD_NO_PR`):** Theorems 6–17 and 28–41 repeat the identical 2-to-1 fiber non-invertibility tautology ($F(1/4) = F(3/4) = 1/2 \implies \neg\exists f,\ f(F(x)) = x$) across exclusion predicates, multiplier probes ($\times 1/3$), inverse binary trees, compactness selectors, and pinned live families.
- **Theorem 35–36 (`N0`):** The "integer retrieval frame" `(p, m, w)` is simply a halting finite-state **dyadic Baker's map** appending the lost MSB of $p/q$ into the memory coordinate $m/w$, hitting the halting guard $p = q$ after 2 steps (`1/4 -> (2,0,2) -> (4,2,4)` vs `3/4 -> (2,1,2) -> (4,3,4)`).
- **Theorem 23–27 (`N1` — Degenerate Shadow of Paper I):** The char-2 dyadic shift $D[n] = D^{2^n}$ separates at $n = 3$ ($2^3 = 8$) purely via finite-codimension period-$2^n$ annihilation ($\operatorname{im}(D^8) \subset \{h : h(x) = h(x+8)\}$), with **zero** Galois norm-height growth — the trivial finite-dimensional shadow of Paper I's unbounded superquadratic $\mathcal{W}_{\bar{G}}(N) / N^2 \to \infty$ tower.
- **Theorem 18 & 42–45 (`N1` — Sole Genuine Arithmetic Core):** Proves that on the tripling tower over $1/3$, the denominator at level $n$ is $3^{n+1}$ and return time under doubling is $3^{n+1} \mid 2^k - 1 \iff 2\cdot 3^n \mid k$ (Hensel lifting of $2$ as a primitive root mod $3^{n+1}$, verified for $n=0..6$ in `V2.3`), realizing a genuine 3-adic profinite odometer $\mathbb{Z}_3$.

### 2.3 `SOP-27` Why-Peel (`T1–T4`)
- **T1:** Paper I proves non-ADE for 3D Ising in two coordinates while SFT claims 45 "refutations" of Lean's axioms via dyadic towers.
- **T2:** SFT's `D[n] = D^{2^n}` and Fold histories only measure finite-codimension kernel loss of a 2-to-1 doubling map; Paper I pairs the **same** char-2 Frobenius-Hasse filtration with a modular $\eta$-quotient bridge from 3D cubic lattice walks.
- **T3:** Without an unbounded Galois norm-degree tower ($h = \deg Q(0) > e(4d+3)j$), char-2 Frobenius shifts produce only bounded-rank periodicity obstructions (SFT Thm 23–27), never differential transcendence.
- **T4:** Characteristic-$p$ Hasse–Frobenius jet growth ($\dim \mathcal{W}_f(N)$) vs. finite-codimension period annihilation cleanly separates genuine arithmetic-geometric transcendence (`Paper I` + `definition#77/#78`) from elementary fiber non-invertibility (`SFT`).

---

## 3. Vein 3 — `arXiv:2612.48330v1` (Stefan Teufel) Exact Finite-$L$ AKLT Laws & Marshall/Stoquastic No-Go Obstruction

- **Verdict:** **`ESCALATE_TO_PROVER`** · **Tag:** **`N2`**
- **Oracle Checks:** `V3.1`, `V3.2`, `V3.3` (`PASS`)

### 3.1 Untouched Exact Results & Brand-New `N2` Obstruction (`Sections 4, 6, 7.4, 8`)
1. **Exact Non-Asymptotic Finite-$L$ AKLT Edge-Spin Laws (`Theorem 4.1` & `Corollary 4.4 Eq. (50)–(51)`, `V3.1`):**
   Computing exact rational nullspaces ($\ker H_L^{\mathrm{AKLT}}$, $\dim = 4$) over $\mathbb{Q}$ for $L = 2, 3, 4$ (alongside verifying all off-diagonal entries of $H_L^{\mathrm{Heis}}$ are $\le 0$ in the Marshall basis) yields exact closed-form non-asymptotic finite-$L$ witnesses for Teufel's asymptotic formulas with exact decay rate $c = \ln 3$ and exact edge profile $c_j = \frac{4}{3}(-1/3)^{j-1}$:
   $$\langle S_j^z \rangle_{\mathrm{triplet}, L} = \frac{2}{3}\cdot\frac{(-1/3)^{j-1} + (-1/3)^{L-j}}{1 - (-1/3)^L},$$
   $$\langle \mathbf{S}_1 \cdot \mathbf{S}_L \rangle_{\mathrm{singlet}, L} = -\frac{4}{3}\cdot\frac{1 + 9(-1/3)^L}{1 + 3(-1/3)^L} \xrightarrow{L\to\infty} -\frac{4}{3}, \qquad \langle \mathbf{S}_1 \cdot \mathbf{S}_L \rangle_{\mathrm{triplet}, L} = \frac{4}{9}\cdot\frac{1 - 27(-1/3)^L}{1 - (-1/3)^L} \xrightarrow{L\to\infty} +\frac{4}{9}.$$
   Notably, the triplet end-to-end correlation undergoes an exact finite-size sign flip from **$-1$ at $L = 2$** to **$+6/7$ at $L = 3$** and **$+3/10$ at $L = 4$** before converging monotonically in parity to $+4/9 = \frac{1}{4} c_1^2$.

2. **Brand-New `N2` Theorem — The Marshall / Stoquastic No-Go Obstruction (`Corollary 4.5` $\times$ `Proposition 6.2`, `V3.2`):**
   Teufel proves two separate facts: (i) `Corollary 4.5 Eq. (54)`: attaching any connected Marshall-sign-consistent cluster of spins $\{T_j\}$ to a spin-$S$ Heisenberg end yields residual edge spin $t = |S/2 + \sum_j \sigma_j T_j|$; (ii) `Proposition 6.2`: for even $S$ (e.g. $S = 2$, Ogata index $(-1)^S = +1$, verified explicitly via integer $3\times 3$ $\pi$-rotations $R_x R_z = +R_z R_x$ vs. $S=1$ Gaussian-integer $R_x R_z = -R_z R_x$), **weak** $SO(3)$-invariant boundary terms preserve $k_0 = (S+1)^2 = 9$ states, whereas **strong** $SO(3)$-invariant boundary terms can collapse $k_0: 9 \to 1$.
   **Joining them uncovers an unstated structural obstruction:**
   - **Arbitrary-range stoquastic no-go:** For **any** even integer $S \ge 2$ and **any** Marshall-sign-consistent (unfrustrated / stoquastic) cluster built from bulk spin-$S$ sites (arbitrary range $n \ge 1$, arbitrary positive AF/FM coupling magnitudes), $m_\partial = \sum_{j=1}^n \sigma_j S \in S\mathbb{Z}$, forcing
     $$t = \left|\frac{S}{2} + k S\right| = \left|k + \frac{1}{2}\right| S \ge \frac{S}{2} \implies k_0 \ge (S+1)^2 \quad \forall k \in \mathbb{Z}!$$
   - **Sharp 2-site non-stoquastic threshold:** Direct Clebsch–Gordan multiplicity computation (`S = 1..6`) proves that $\mathcal{H}^{(S)} \otimes \mathcal{H}^{(S/2)}$ has **`0` singlets** (so modifying 1 boundary site never collapses $9 \to 1$), whereas $\mathcal{H}^{(S)} \otimes \mathcal{H}^{(S)} \otimes \mathcal{H}^{(S/2)}$ has **exact singlet multiplicity `1`** for every even $S \ge 2$ (`0` for every odd $S$). Therefore, **frustration / non-stoquasticity (breaking the Marshall sign rule) is mathematically necessary and sufficient at exact minimal range $n = 2$** to achieve Proposition 6.2's $(S+1)^2 \to 1$ collapse!

3. **Exact Algebraic Dimer Gap Minimum (`Corollary 7.8`) & Rational Halmos Dilation (`Corollary 8.5`, `V3.3`):**
   - For the decoupled-dimer edge $u = 0$ of the $(D, \delta)$ spin-1 phase diagram (`Cor 7.8`), the exact dimer gap $\Delta(t) = \frac{\sqrt{17t^2 - 22t + 9} - (1-t)}{2}$ ($t \in [0, 1]$) satisfies the exact polynomial completion $17(17t^2 - 22t + 9) - 32 = (17t - 11)^2$, pinning its exact global minimum to **$\Delta(t^*) = \frac{8\sqrt{2}-3}{17} > \frac{8}{17}$** at $t^* = \frac{11-\sqrt{2}}{17}$ (strict rational floor $\Delta(t) > 8/17$ certified universally by negative discriminant $-550256 < 0$).
   - `Corollary 8.5`'s local unitary implementation $A_w = \frac{1}{2}(U_+ + U_-)$ is verified in exact Gaussian-rational arithmetic on the Pythagorean contraction $\operatorname{diag}(3/5, 4/5)$ (`lhs = rhs = 8/5`).

### 3.2 `SOP-27` Why-Peel (`T1–T4`)
- **T1:** Spin-2 Heisenberg chains lose their 9-fold edge degeneracy under strong $SO(3)$-symmetric boundary terms (`Prop 6.2`) while spin-1 retains 4-fold degeneracy.
- **T2:** Ogata's projective $\mathbb{Z}_2\times\mathbb{Z}_2$ commutator $(-1)^S$ permits a 1D invariant subspace for even $S$ once two bulk spins ($S \otimes S \supset S/2$) are coupled to the edge spin $S/2$.
- **T3:** Bipartite Marshall-sign couplings restrict the boundary spin shift $m_\partial$ to the lattice $S\mathbb{Z}$, which stays bounded away from $-S/2$ by distance $\ge S/2$, completely obstructing singlet formation regardless of coupling strength or cluster size.
- **T4:** Non-stoquastic frustration (sign-problem obstruction) is the exact algebraic switch separating protected $(S+1)^2$ weak-perturbation degeneracy from trivial-phase singlet screening in even-$S$ SPT chains.

---

## 4. Vein 4 — `divisbyzero` Pickett–Coleman / Euler–Wallis CF × `kernels#134` 2-Adic Hankel Collision & Exact $O(1/m^2)$ Acceleration

- **Verdict:** **`ESCALATE_TO_PROVER`** · **Tag:** **`N2`**
- **Oracle Checks:** `V4.1`, `V4.2`, `V4.3` (`PASS`)

### 4.1 Exact Stieltjes–Hankel, 2-Adic, and Acceleration Laws (`N2`)
1. **Exact Tangent-Number Stieltjes S-Fraction & Double-Factorial 2-Adic Laws (`V4.1`):**
   Clearing the harmonic denominators $1/k$ in Pickett & Coleman's CF $\frac{\pi}{2} = 1 + \mathbf{K}(1 / (1/k))$ yields
   $$\frac{\pi}{2} = 1 + \cfrac{1}{1 + \cfrac{1\cdot 2}{1 + \cfrac{2\cdot 3}{1 + \cfrac{3\cdot 4}{1 + \ddots}}}} = 1 + S(1), \qquad S(z) = \sum_{n=0}^{\infty} (-1)^n T_{2n+1} z^n,$$
   the exact Stieltjes S-fraction of the **Tangent numbers** $T_{2n+1} = [1, 2, 16, 272, 7936, 353792, 22368256, \dots]$ (`OEIS A000182`, verified $n=0..6$). Every convergent $C_k = W_k = P_k / Q_k$ (`k=1..12`) obeys the exact closed forms
   $$P_k = 2^k \lfloor k/2 \rfloor!\, \lceil k/2 \rceil!, \qquad Q_k = (2\lceil k/2\rceil - 1)!!\, (2\lfloor k/2\rfloor + 1)!!, \qquad W_{2m} = \frac{4^{2m}}{(2m+1)\binom{2m}{m}^2}.$$
   - Because $Q_k$ is **always odd** ($v_2(Q_k) = 0$), **zero factors of $2$ ever cancel** (while odd primes cancel heavily, starting at $\gcd(P_6, Q_6) = 9$), giving by Kummer/Legendre:
     $$v_2(W_{2m}) = 4m - 2 s_2(m), \qquad v_2(W_{2m-1}) = 4m - 2 - s_2(m) - s_2(m-1).$$
   - **Archimedean-vs-2-Adic Split:** $W_{2m} \to \pi/2$ in $\mathbb{R}$ while $|W_{2m}|_2 = 2^{-(4m - 2 s_2(m))} \to 0$ in $\mathbb{Q}_2$!

2. **Exact Tangent Hankel Determinants & Direct `kernels#134` Dixon 2-Adic Obstruction (`V4.2`):**
   Evaluating the Hankel determinants of $T_{2n+1}$ for $n = 1..6$ certifies the exact Stieltjes–Heilermann product laws:
   $$H_n^{(0)} = \prod_{k=1}^{n-1} \bigl((2k-1)(2k)^2(2k+1)\bigr)^{n-k}, \qquad H_n^{(1)} = 2^n \prod_{k=1}^{n-1} \bigl((2k)(2k+1)^2(2k+2)\bigr)^{n-k},$$
   with exact 2-adic valuations $v_2(H_n^{(0)}) = \sum_{k=1}^{n-1}(n-k)(2 + 2 v_2(k)) = [0, 2, 8, 16, 30, 46]$ and $v_2(H_n^{(1)}) = n + \sum_{k=1}^{n-1}(n-k)(2 + v_2(k) + v_2(k+1)) = [1, 5, 12, 23, 38, 56]$.
   - **Direct `kernels#134` (`Ieee754PtxRcpHankelDetCore`, 39 thms) Collision:** Whereas `kernels#134` relies on mod-2 invertibility of the preconditioned cyclic block-Hankel reversal $J$ ($v_2(\det) = 0$) and proves non-monotone Cauchy–Hilbert 2-adic valuations `(0, 2, 0, 5, 4)` for $n=2..6$, Tangent-number Hankel matrices are **universally singular modulo 2** for every $n \ge 2$ with superlinearly growing 2-adic defect $v_2(H_n^{(0)}) = \Theta(n^2)$ — requiring exact 2-adic valuation deflation (dividing out the exact closed-form $2^{v_2}$ factor) before any Dixon 2-adic lift!

3. **Exact Polynomial-Certified $O(1/m^2)$ Acceleration Breaking Raw $O(1/m)$ Wallis Convergence (`V4.3`):**
   Raw Pickett–Coleman / Wallis convergents bracket $\pi/2$ at slow width $W_{2m-1} - W_{2m} = \frac{W_{2m}}{2m} = \Theta(1/m)$. Defining the rational Stieltjes-corrected envelopes
   $$L_m = \frac{32m^2 + 16m}{32m^2 + 8m + 1} W_{2m} \nearrow \frac{\pi}{2} \swarrow \frac{4m + 2}{4m + 1} W_{2m} = U_m,$$
   monotonicity is certified **for every $m \ge 1$** by two one-line positive integer polynomial identities (zero calculus/Stirling):
   $$\frac{U_{m+1}}{U_m} = \frac{(2m+2)^2(4m+1)}{(2m+1)^2(4m+5)} = 1 - \frac{1}{(2m+1)^2(4m+5)} < 1, \qquad \frac{L_{m+1}}{L_m} = 1 + \frac{3m + 4}{m(2m+1)^2(32m^2 + 72m + 41)} > 1,$$
   yielding exact width $U_m - L_m = \frac{2(2m+1)}{(4m+1)(32m^2+8m+1)} W_{2m} = \Theta(1/m^2)$ and an exact algebraic speedup factor $\frac{(4m+1)(32m^2+8m+1)}{4m(2m+1)} > \mathbf{16m}$ over raw Pickett–Coleman convergents!

### 4.2 `SOP-27` Why-Peel (`T1–T4`)
- **T1:** Pickett–Coleman's harmonic CF converges painfully slowly at $O(1/m)$ to $\pi/2$.
- **T2:** Equivalence clearing maps it identically to the Stieltjes S-fraction $1 + S(1)$ of Tangent numbers ($c_k = k(k+1)$) whose convergents are Wallis products $W_k$.
- **T3:** Because $c_k \sim k^2$ grows quadratically (Carleman borderline, Stieltjes moment growth $T_{2n+1} \sim (2n+1)! (2/\pi)^{2n+2}$), raw convergents oscillate across $\pi/2$ at amplitude $\frac{W_{2m}}{2m}$, while the underlying Hankel matrices accumulate quadratic 2-adic degeneracy $v_2(H_n^{(0)}) = \Theta(n^2)$ obstructing direct mod-2 Dixon lifting (`kernels#134`).
- **T4:** Matching the asymptotic Stieltjes denominator shift $2m + 1 \mapsto 2m + 1/2 + O(1/m)$ cancels the $O(1/m)$ oscillation algebraically via exact positive polynomial identities (`-1` and `3m + 4`), collapsing bracket width by $>16m\times$ with zero floating-point approximation.

---

## 5. Cross-Vein Coordinate-Free Unification

All four veins expose the **same bare-operator dichotomy**: *when a finite-order / sign-restricted / characteristic-$p$ operator admits a sharp algebraic obstruction vs. when an extra symmetry-breaking or non-local mechanism unlocks the barrier*:
1. **Characteristic-$p$ Hasse–Frobenius Filtration (`Vein 2` $\times$ `definition#77/#78`):** `D^{[k]} \circ \mathrm{Frob}^r` vanishes off $p^r \mathbb{Z}$, governing simultaneously 3D Ising's mod-2 jet silence (`dim W_G = [1,2,3,4,6,...]` jumping at $4\mathbb{Z}$), `definition#77`'s Witt-carry Babbage promotion, and (degenerately) SFT's `D^{2^n}` finite-codimension kernel.
2. **Positivity / Stoquasticity vs. Frustration & Degree Uniformity (`Vein 1` $\times$ `Vein 3`):** In `Pal_n`, vertex-degree regularity separates denormalized Lorentzianity from degree-gap plateau failure; in spin-$S$ Haldane chains, Marshall stoquasticity traps even-$S$ edge spins on the lattice $|S/2 + S\mathbb{Z}| \ge S/2$ until 2-site non-stoquastic frustration opens the unique singlet channel.
3. **2-Adic Valuation Accounting Across Exact Linear & Continued-Fraction Operators (`Vein 4` $\times$ `kernels#134`):** Exact Kummer/Legendre 2-adic laws govern both Tangent-number Hankel mod-2 singularity (`v_2 = \Theta(n^2)`) and reduced Wallis convergents (`v_2(W_{2m}) = 4m - 2 s_2(m)`), directly interfacing with `kernels#134`'s Dixon 2-adic Hankel certifier.

---

## 6. Forward Unlock Horizon (`U-1 .. U-5`) & Verdicts

| Portal / Vein | Tag | Verdict | Target Phase-2 Repo (When Dispatched) |
|---|---|---|---|
| **Vein 1:** `Pal_n` Universal ULC Obstruction + Non-Regular LC Refutation + $n=2$ Ramp | **`N2`** | **`ESCALATE_TO_PROVER`** | `Foundation-0/math0` (pure-`Init` Lean `4.37.1`) |
| **Vein 2A:** 3D Ising Paper I (`arXiv:2612.02396v1`) Low-T Parity + Char-2 Hasse–Frobenius Silence & Walk/$\eta$ Bridge | **`N2`** | **`ESCALATE_TO_PROVER`** | `[REDACTED_SECRET:private_org_ref]` or `Foundation-0/math0` (pure-`Init`) |
| **Vein 2B:** `SFT_PAPER.pdf` (`Zenodo 25639992`, Ed. 5.0) Untouched Thms 10–45 | **`N0`/`N1`** | **`HOLD_NO_PR`** | None (archive audit; only Thm 18 3-adic odometer is genuine math) |
| **Vein 3:** `arXiv:2612.48330v1` (Teufel) Exact Finite-$L$ AKLT Laws + Marshall/Stoquastic $S=2$ No-Go + Dimer Gap + Halmos | **`N2`** | **`ESCALATE_TO_PROVER`** | `Foundation-0/math0` (pure-`Init` Lean `4.37.1`) |
| **Vein 4:** `divisbyzero` Pickett–Coleman Tangent-Hankel 2-Adic Laws + Polynomial $O(1/m^2)$ Acceleration | **`N2`** | **`ESCALATE_TO_PROVER`** | `Moissanite-Labs/kernels` or `Foundation-0/math0` (pure-`Init`) |

### Concrete Unlock Roadmap (`U-1 .. U-5`)
- **`U-1` (Primary Phase-2 Pure-`Init` Lean `4.37.1` Bundle — 4 Crown `N2` Pillars):** Formalize with zero Mathlib and zero `ofReduceBool`: (a) Universal regular-graph ULC obstruction ($\frac{n+1}{n+3}$ / $\frac{(d-1)n-1}{(d-1)(n+1)}$), $K_5$ $n=4$ complement shift ($21/29$), $n=1$ Degree-Tail Survival Theorem + `Windmill W_3`/`K_{2,6}`/`K_3(1,1,5)`/`K_{1,3}` LC counterexamples, and universal $n=2$ regular-graph strict LC ramp; (b) Paper I's discrete isoperimetric superadditivity & parity (`d(m)=floor(m^2/4)`), Frobenius-4 Hasse-jet silence `a_j(f^4) = 0` ($4\nmid j$) & `a_{4r}(f^4) = a_r(f)^4`, plus the 3D cubic-walk/$\eta$ mod-2 identity; (c) Teufel's exact finite-$L$ AKLT magnetization/correlation formulas, exact $S=1$ vs $S=2$ Ogata $\pi$-rotation commutators, Marshall/stoquastic $|S/2 + kS| \ge S/2$ no-go + 1-site vs 2-site Clebsch–Gordan singlet threshold, and `Cor 7.8` dimer gap floor $>8/17$ (`disc = -550256`); (d) Pickett–Coleman Tangent S-fraction equivalence, reduced Wallis 2-adic law $v_2(W_{2m}) = 4m - 2 s_2(m)$, Tangent Hankel $v_2(H_n^{(0)}), v_2(H_n^{(1)})$, and exact polynomial-certified $O(1/m^2)$ bracket (`-1` and `3m + 4` identities).
- **`U-2` (Regularity Denormalized-Lorentzian Conjecture for `Pal_n`):** Now that general ferromagnetic graphs are refuted at $n=1$ and ULC is refuted universally, test whether **every** $2d$-regular ferromagnetic graph satisfies ordinary log-concavity for all $n \ge 3$ (e.g., via Lee–Yang polynomial preservation under regular edge contractions or searching for extreme triangle-density regular counterexamples at $n = 5..8$).
- **`U-3` (Exact 2-Adic Deflated Dixon Solver for Stieltjes–Hankel Systems, `kernels#134` Extension):** Extend `kernels#134`'s Dixon 2-adic Hankel lifter with explicit closed-form $2^{v_2(H_n)}$ row/column deflation for Tangent/Secant/Euler Stieltjes moment matrices where mod-2 invertibility fails quadratically (`v_2 = \Theta(n^2)`).
- **`U-4` (Explicit Frustrated 2-Site $S=2$ Boundary Screening Hamiltonian):** Construct the minimal explicit $SO(3)$-invariant 2-site non-stoquastic boundary projector $B_\ell = \lambda (\mathbf{S}_1\cdot\mathbf{S}_2 - \alpha)^2$ realizing Proposition 6.2's `9 -> 1` uniform-gap collapse on finite open spin-2 Heisenberg/AKLT-type chains, certifying our minimal-range $n=2$ frustration threshold numerically and algebraically.
- **`U-5` (Higher-Order $O(1/m^k)$ Stieltjes–Wallis Rational Envelopes):** Generalize the `-1` / `3m + 4` positive-polynomial bracket construction to $O(1/m^3)$ and $O(1/m^4)$ via the continued-fraction asymptotic expansion of $(2m+1) W_{2m} / (\pi/2)$, producing zero-float, kernel-checkable rational certificates for $\pi/2$ directly from Pickett–Coleman convergents.
