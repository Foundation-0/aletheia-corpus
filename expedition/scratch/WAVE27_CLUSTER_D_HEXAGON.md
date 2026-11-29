# Wave-27 Cluster D Hexagon Excavation: `hexagon:2611.00174v1` & `hexagon:2611.00175v1` $\times$ `cave-expedition` / `continuum` $\times$ `Moissanite-Labs`

- **Scout:** `scout-w27-hexagon` (`SOP-9`, `SOP-10`, `SOP-16`, `SOP-17`, `SOP-18`, `SOP-19`, `SOP-20`, `SOP-22`, `Laws 1–5`, `OWN_TERMS_FIRST`)
- **Timestamp:** `2026-11-29T17:32:00Z`
- **Execution Mode & Public Boundary:** Strictly **CPU-only** (`CUDA_VISIBLE_DEVICES=""`, `0` GPU loads, `0` weight downloads, `0` CAPTCHA/paywall bypasses, `0` global `$HOME/.config` edits, `0` writes to shared ledgers). All HTTP/TeX/PDF caches stored under `$HOME/.cache/w27_hexagon/`.
- **Companion DAG:** `$HOME/Projects/expedition/scratch/WAVE27_CLUSTER_D_DAG.json` (`34N / 47E`, Kahn topological verification `cycle_free_verified == true`, `topo_visited == 34`).

---

## 1. Executive Summary & Provenance Manifest (`SOP-9`, `SOP-10`, `SOP-18`)

Both primary portals live on **Hexagon** (`https://hexagonmath.org`), a non-peer-reviewed repository for mathematical sciences and theoretical computer science administered by the **Hexagon Mathematics Foundation** (Executive Director: Benjamin Antieau, Northwestern; Board President: Mohammed Abouzaid, Stanford; François Charles, ENS–Paris-Saclay). Both preprints were contributed by **Anthropic** on `2026-11-07` under **CC BY 4.0** with author `Claude (Anthropic)` and explicit AI-provenance declarations (*Primarily AI-generated*; *Human understanding: some parts*). Full LaTeX source ZIP archives and compiled PDFs were fetched live (`HTTP 200`) and independently spot-checked on CPU.

| Portal / Artifact | Live URL | HTTP | Size (B) | SHA-256 Prefix | Provenance & Scope |
|---|---|---:|---:|---|---|
| **`2611.00174v1` HTML** | `https://hexagonmath.org/2611.00174v1` | `200` | `216,671` | `c88298534f273e6d` | *The spinless modular bootstrap at large central charge* (`math-ph`, `81T40`/`81T35`/`11F03`) |
| **`2611.00174v1` TeX ZIP** | `https://hexagonmath.org/src/2611.00174v1` | `200` | `595,533` | `786c15bab0645610` | `main.tex`: `595,403 B`, `8,305 L`, `68` theorem-like envs (`6 Thm`, `47 Lem`, `5 Prop`, `2 Cor`, `5 Def`, `1 Conj`, `2 Rem`), `85` bibitems |
| **`2611.00174v1` PDF** | `https://hexagonmath.org/pdf/2611.00174v1` | `200` | `2,183,254` | `dcda16c21f6e14ab` | AI research model + independent reproduction by Claude Opus 5.5; physicist checked main results |
| **`2611.00175v1` HTML** | `https://hexagonmath.org/2611.00175v1` | `200` | `273,373` | `bd7f143ad7965bc8` | *The Hawking-Page transition at weak coupling* (`math-ph`, `81T35`/`83C57`/`81T13`) |
| **`2611.00175v1` TeX ZIP** | `https://hexagonmath.org/src/2611.00175v1` | `200` | `144,906` | `0039189000dd2348` | `15` `.tex` files (`main.tex` + `sec/01_intro..10_discussion`, `A..C`, `refs.tex`), `143,451 B`, `59` sections |
| **`2611.00175v1` PDF** | `https://hexagonmath.org/pdf/2611.00175v1` | `200` | `636,698` | `9ef46fdb93337018` | Internal Claude research model prompted by physicist; special cases verified; separate Claude method agrees |

### 1.1 Adjacent `hexagonmath.org/organizations/anthropic` Preprints & Author/Org Portfolios (`SOP-10`, `SOP-18`)
- **Adjacent Hexagon Anthropic Works (`HTTP 200` on `https://hexagonmath.org/organizations/anthropic`, `4` works total):**
  1. `https://hexagonmath.org/2610.00577v1` (`2026-10-27`, `cs.CC`): *A $2^{o(n)}$ Time Algorithm for 3-SAT* (claiming ETH refutation, 14M output tokens, `Primarily AI-generated`, `Human understanding: some parts`). **Law-4 Epistemic Quarantine:** Hexagon explicitly does not peer-review; extraordinary complexity claims are logged strictly as adjacent org metadata and NOT treated as established theorems.
  2. `https://hexagonmath.org/2611.00954v1`: *$\mathrm{VP} \neq \mathrm{VNP}$ over every field* (`mix of human-written and AI-generated`, `Human understanding: some parts`). Same Law-4 quarantine applies.
  3. `https://hexagonmath.org/api/v1` (`HTTP 200`): Public REST API exposing `/api/v1/works/{identifier}`, source trees, BibTeX, MSC/tags, and arXiv-compatible queries.
- **Public GitHub & Hugging Face Portfolio Scan (`isPrivate == false`):**
  - **`github.com/anthropics`** (`HTTP 200`): `118` public repositories; recently updated top repos include `anthropics/FlashProve` (`pushed 2026-10-30`, ZK proofs of AI inference research prototype), `claude-plugins-official`, `sandbox-runtime`, `skills`. **Zero companion code repositories** for `2611.00174v1` or `2611.00175v1` are publicly posted under `github.com/anthropics` (and neither TeX source links any external GitHub/Zenodo/HF code archive).
  - **`huggingface.co/Anthropic`** (`HTTP 200`): `0` public models; `10+` public datasets (`Anthropic/hh-rlhf`, `Anthropic/EconomicIndex`, `Anthropic/enabling-independent-research`, `Anthropic/claude-protein-binder-design`, etc.).
  - **`github.com/hexagonmath`** (`HTTP 404` on both `orgs/hexagonmath` and `users/hexagonmath`): Logged honestly; no public GitHub org found under that handle.
- **Key Depth-1 Cited 2024–2026 External Preprints (all `HTTP 200` live-verified):**
  - `[OpenAI]` `https://cdn.openai.com/pdf/ten-proofs-oai.pdf` (`HEAD 200`, `2,487,031 B`): *Ten Advances in Mathematics and TCS*, Ch. 1 (*Exponential growth rate of the Cohn-Elkies sphere packing linear program*, proving the $\pi^2$ slope for $U(1)^c$ / Cohn-Elkies).
  - `[Salmon1]` `https://arxiv.org/abs/2609.03736`: Andrew Salmon, *The half-rate linear programming bound for binary codes is $\frac{1}{2}-\frac{1}{\pi}$*.
  - `[Salmon2]` `https://arxiv.org/abs/2610.21263`: Andrew Salmon, *The Rate of the Delsarte Bound for Binary Codes and Spheres*.
  - `[ChangLiuMa]` `https://arxiv.org/abs/2609.39930`: C.-M. Chang, R. Liu, W.-J. Ma, *Large gaps and BTZ entropy in modular spectra with positive integer degeneracies*.
  - `[PerlmutterEdge]` `https://arxiv.org/abs/2610.31413`: E. Perlmutter, *The Spectral Edge at Large Central Charge and Black Hole Statistics*.
  - `[CDKPS]` `https://arxiv.org/abs/2509.14307` (*JHEP* 05 (2026) 275): Chang, Dommes, Kravchuk, Poland, Simmons-Duffin, *Accurate bootstrap bounds from optimal interpolation*.
  - `[Tierz]` `https://arxiv.org/abs/2512.00361`: Miguel Tierz, *Finite Gauss-Sum Modular Kernels: Scalar Gap and a Pure $\mathrm{AdS}_3$ Gravity No-Go Theorem*.
  - `[EMT2]` `https://arxiv.org/abs/2512.05810` (*JHEP* 05 (2026) 216): Ekhammar, Minahan, Thull, *Twisting the Hagedorn temperature in planar $\mathcal{N}=4$ super Yang-Mills*.
  - `[JhaJosephSchaich]` `https://arxiv.org/abs/2412.13407` (*PRD* 111 (2025) 094516): *Finite-temperature phase diagram of the BMN matrix model on the lattice*.
  - `[Gliozzi]` `https://arxiv.org/abs/2007.00684`: *Three-dimensional quantum gravity according to ST modular bootstrap*.

---

## 2. Full-Text Mathematical Extraction & Independent CPU Verification

### 2.1 Portal 1: `hexagon:2611.00174v1` — *The Spinless Modular Bootstrap at Large Central Charge*

#### Core Problem & Functional Space (`Sec. 2`, `Def. 2-admissible`, `2-feasible`, `2-Abar`)
For unitary compact 2D CFTs with $c > 1$, no extra conserved currents beyond Virasoro, $a = (c-1)/12$, $c' = c - 1$, and shifted primary dimensions $t_n = \Delta_n - a > -a$, the reduced torus partition function at zero angular potential satisfies modular $S$-invariance $\hat{Z}(\beta) = \beta^{-1}\hat{Z}(1/\beta)$. Linear functionals in $\bar{\mathcal{A}}$ are real continuous functions $g$ on $[0,\infty)$ with:
1. $g(|\mathbf{r}|^2/2) \in L^1(\mathbb{R}^2)$ (i.e., $\int_0^\infty |g|\,dt < \infty$, where $t = |\mathbf{r}|^2/2 = c'b^2/3$);
2. Radial 2D Fourier $-1$ eigenfunction: $\hat{g} = -g$;
3. Finite Cardy-weighted mass $M[g] < \infty$, with sub-threshold values defined by the eigen-identity $g(-\alpha) = -2\pi\int_0^\infty g K_\alpha\,dt$ ($0 < \alpha \le a$) so that $g_{\rm vac} = -\int_0^\infty g\,\rho_C\,dt$.

A functional $g \in \bar{\mathcal{A}}$ is **feasible at $T$** if $g(t) \ge 0$ for all $t \ge T$ and $g_{\rm vac} > 0$, certifying $\Delta_1 \le T + a$ (`Theorem 2 [Certification; proved]` for $c \ge 40$).

#### Main Theorems, Equations & Proof Architecture
1. **Exact Optimal Slope (`Theorem 1 [The slope; proved, CA]`):**
   $$x_1^* := \frac{\operatorname{arcsinh}(1)}{\pi} = 0.2805499262\ldots, \quad \xi_1^* := \frac{(x_1^*)^2}{3} = 0.0262360870\ldots, \quad \Lambda_V := \frac{1}{\frac{1}{12} + \xi_1^*} = \frac{12\pi^2}{\pi^2 + 4\operatorname{arcsinh}^2 1} = 9.1266340256\ldots$$
   $$\lim_{c \to \infty} \frac{T_V(c)}{c'} = \xi_1^*, \qquad \lim_{c \to \infty} \frac{c}{\Delta_1^{\rm best}(c)} = \Lambda_V.$$
2. **Electrostatic Potential Theory & Mass Concentration (`Theorem 3 [Concentration; proved]` & `Theorem 4 [Optimality; proved]` — purely analytic, ZERO computer assistance):**
   - Continue $G(b) = g(c'b^2/3)$ to the horizontal strip $\mathbb{S} = \{|\Im b| < 1/2\}$. Its normalized log-modulus $u_g(b) = \frac{1}{c'}\log|G(b)|$ is subharmonic on $\mathbb{S}$ with positive point charges at zeros of $G$.
   - On the slit strip $D = \mathbb{S} \setminus ((-\infty, -x_1^*] \cup [x_1^*, \infty))$, the conformal maximum principle bounds $u_g$ above by the explicit harmonic majorant $U(b)$, whose complex electric field is $\partial_x U - i\partial_y U = -\frac{4\pi i}{3} p(b)$ with edge function $F(v) := p(v + \frac{i}{2}) = \frac{1}{\pi}\operatorname{arcsinh}(\cosh\pi v)$ and inverse $v_0(x)$ satisfying $\cosh\pi v_0(x) = \sinh\pi x$.
   - **Zero Law (`Def. 6.6` & `Theorem 7 [Rigidity of the zero law; proved]`):** For any weakly feasible sequence $g_j \in \bar{\mathcal{A}}\setminus\{0\}$ attaining $\Lambda_V$, $u_{g_j} \to U$ in $L^1_{\rm loc}(\mathbb{S})$ and the normalized zero-counting measure converges vaguely to:
     $$\rho_U(x) = \frac{4}{3} v_0(x) = \frac{4}{3\pi}\operatorname{arccosh}(\sinh\pi|x|) \qquad (|x| \ge x_1^*).$$
   - **Explicit Cardy Deficit & Optimality Rate (`Thm. 3` & `Thm. 4`):** For every $\delta \in (0, x_1^*)$ and $c \ge 40$, $\int_0^{c'(x_1^*-\delta)^2/3} |g|\,V\,dt \le C_\delta c'^4 e^{-\kappa(\delta)c'} M[g]$ with $\kappa(\delta) = \frac{8}{9}\sqrt{2\sqrt{2}\pi}\,\delta^{3/2}(1+O(\delta)) \ge 2.228\,\delta^{3/2}$, forcing via the Bourgain-Clozel-Kahane half-mass inequality:
     $$t_1(g) \ge \xi_1^* c' - 0.44\,c'^{1/3}\log^{2/3} c' \qquad (c \ge c_0^{\rm opt}).$$
3. **Constructive Attainment via Detuned Image-Charge Comb (`Theorem 5 [Attainment; proved, CA]` & `Lemma 7.1 [Riesz representation; proved]`):**
   - Single image-charge factor on $\mathbb{S}$: $T_\zeta(b) = \tanh\frac{\pi(b-\zeta)}{2}\tanh\frac{\pi(b+\zeta)}{2}$, satisfying $|T_\zeta| = 1$ on $E_\pm = \{\Im b = \pm 1/2\}$ and exact Riesz representation $\int_{x_1^*}^\infty \rho_U(x')\log|T_{x'}(b)|\,dx' = U(b)$.
   - Quantile sites $c' N(\chi_n) = n - \frac{1}{4}$ ($n \ge 2$, omitting $n=1$), detuned off the real axis by $\varepsilon_n = \eta_0(\chi_{n+1}-\chi_n)$ with $\eta_0 = \frac{1}{4}$:
     $$h_0(b) := \operatorname{sech}^2\!\frac{\pi b}{2}\,T_{\chi_2}(b)\prod_{n\ge 3} T_{\chi_n+i\varepsilon_n}(b) T_{\chi_n-i\varepsilon_n}(b), \qquad g := \tfrac{1}{2}(h_0 - \hat{h}_0).$$
   - Certifies $\Delta_1 < c/\Lambda_V + A_1 c'^{1/3} + O(1)$ with $A_1 = \frac{2}{3}x_1^* \kappa_{\rm tip}^{-2/3}(7/4)^{2/3} = 0.482986\ldots$ (`0.483`), where $\kappa_{\rm tip} = \frac{4\cdot 2^{3/4}}{9\sqrt{\pi}} = 0.4217111\ldots$ and vacuum ratio $R_{\rm vac} \le 0.1021 + 0.02 < 1$ (`Prop. 7.13`).
4. **Second Attainment Route (`Sec. 8`, Eighth-Turn Chirp-Hankel Operator):**
   $$\mathcal{R}[\phi](t) := 2\sqrt{2}\pi e^{i\pi/4}\int_0^\infty \phi(t') e^{-2\pi i(t+t')} J_0\!\bigl(4\pi\sqrt{2tt'}\bigr)\,dt', \quad \mathcal{R}\psi_k = i^k\psi_k, \quad \mathcal{R}^2\phi = \hat{\phi}.$$
   For ANY real radial seed $\phi$, $\Omega[\phi] := \Im\mathcal{R}[\phi]$ is real, radial, and strictly satisfies $\widehat{\Omega[\phi]} = -\Omega[\phi]$. Using the Liouville double-sine seed $\phi_\gamma(\mathbf{r}') = |\mathbf{r}'|^2 \mathcal{G}(|\mathbf{r}'|)/\mathcal{G}(0)$ ($\mathcal{G}(r) = |S_{\mathsf{b}}(\frac{Q}{4}+ir)|^2$) produces a one-line exact functional $g_\gamma = -\Omega[\phi_\gamma]$.
5. **Auxiliary Engines & Closed-List Computer Assistance (`App. A, D, G`):**
   - **Appendix A (Mellin Space Obstacle):** Reformulates the Virasoro strip problem as a free-boundary obstacle problem for the Mellin symbol, matching the domain geometry where `[OpenAI]` Ch. 1 proves the $U(1)^c$/Cohn-Elkies $\pi^2$ slope.
   - **Appendix D (`Cor. D.2`, `Cor. D.3`):** Uniform-remainder two-saddle steepest descent with explicit error bound $\bar{\varepsilon}_{\rm sd} \le K(1+M^2+M')[\frac{1}{c'\alpha_x} + \frac{C_3}{c'\alpha_x^2} + \frac{C_2^2}{c'\alpha_x^3}] + C e^{-c_* c'^{\gamma/3}}$.
   - **Appendix G (`Table 4`, 11 Closed-List Certified Inequalities):** The ONLY computer-assisted steps in the entire 8,305-line paper are **11 $c$-independent 1D elementary-function / integral-ratio bounds** proved via outward-rounded **Arb (`python-flint`)** interval arithmetic (`80–200` bits) using mean-value form $f(X) \subset f(m) + f'(X)(X-m)$ and analytic singularity removal (avoiding $0/0$ cancellation in Rows 4, 6, 9, 10; e.g., Row 8 $I(0) = 4 - 3\ln 3 + 4\ln 2 \ge 3.476$, Row 11 $\hat{R}_{\rm vac}(100) \le 0.1021$, $I_{\rm Lobe} \ge 94.47$).
   - **Conjecture 1 (`conj:1`):** Predicts exact optimal $c^{1/3}$ coefficient $A_{\rm opt} = 0.27666$, double-zero spacing offset $t_n = n + c/24 + O(1)$, and single lobe zero $t_{\rm int} \to 1/(4\pi)$, backed by SDP numerics up to $c = 2048$ (explaining why earlier fits in `[AHT]` extrapolated to `9.08`).
   - **Obstructions (`Sec. 10.2`):** Spinless $S$-invariance alone cannot breach $\Lambda_V \approx 9.1266 < 12$ (cannot reach BTZ threshold); `[ChangLiuMa]` (`2609.39930`) even constructs torus partition functions with positive integer degeneracies above $(c-1)/12$. Finite thresholds $c_0^{\rm opt}$ and $c_0^{\rm att}$ are NOT explicitly computed. Position-space strip majorant works for fixed $d=2$ Virasoro and does **not** run in position space for $U(1)^c$ (requiring Mellin space).

---

### 2.2 Portal 2: `hexagon:2611.00175v1` — *The Hawking-Page Transition at Weak Coupling*

#### Core Problem, Free Theory & Exact Schur-Reduced Effective Action (`Sec. 1–5`)
In $\mathcal{N}=4$ SYM on $S^3$ at large $N$ with $x = e^{-\beta}$, $y = \sqrt{x}$, the single-letter partition functions are:
$$z_B(x) = \frac{6x + 12x^2 - 2x^3}{(1-x)^3}, \qquad z_F(x) = \frac{16x^{3/2}}{(1-x)^3}, \qquad z(x) = z_B + z_F = \frac{2y^2(3-y)}{(1-y)^3}.$$
The free Hagedorn condition $z(x_H) = 1$ has the exact quadratic-irrational root in $\mathbb{Q}(\sqrt{3})$:
$$y_H = 2 - \sqrt{3}, \qquad x_H = 7 - 4\sqrt{3}, \qquad \beta_0 = \ln(7 + 4\sqrt{3}) = 2.6339157938\ldots, \qquad T_H^{(0)} = \frac{1}{\beta_0} = 0.3796628588\ldots$$
With Polyakov loop moments $u_n = \frac{1}{N}\operatorname{tr} U^n$, the Gross-Witten-Wadia (GWW) unitary matrix potential is piecewise non-analytic at $u = |u_1| = \frac{1}{2}$:
$$V(u) = \begin{cases} u^2, & 0 \le u \le \tfrac{1}{2}, \\ \tfrac{1}{4} - \tfrac{1}{2}\ln[2(1-u)], & \tfrac{1}{2} \le u < 1, \end{cases} \qquad V(u) - u^2 = \tfrac{4}{3}\epsilon^3 + O(\epsilon^4) \;\; (u = \tfrac{1}{2} + \epsilon).$$
Expanding the interacting effective action $S_{\rm eff}/N^2 = m_1^2|u_1|^2 + m_2^2|u_2|^2 + \kappa(u_1^2 u_{-2} + \text{c.c.}) + \tilde{b}|u_1|^4 + \dots$ and performing **exact Schur-complement elimination** of $u_2$ gives the single decisive quartic coefficient $b$ at three loops ($O(g^4)$, $g^2 = \lambda/(16\pi^2)$, $G = 2g^2\beta$):
$$b = \tilde{b} - \frac{\kappa^2}{m_2^2} = g^4\bigl[-4\beta_0^2 I + \beta_0 q_4\bigr], \qquad I := \tfrac{1}{2}Q_4 + \frac{2c_3^2}{A_2}, \qquad A_2(x) = 1 - z_B(x^2) + z_F(x^2).$$
Crucially, $I$ is **strictly scheme-invariant**: switching between the `literal` and `commutator` one-loop operator ordering flips $c_3(x_H)$ from $+0.16821$ to $-0.4523$ and shifts $Q_4(x_H)$ from $2.1222$ to $1.400$, while $I$ remains invariant (`1.11918(15)` vs. `1.1200(16)`).

#### Three-Loop Hamiltonian Computation, Exact Rational Series & Result (`Sec. 6–7`, `App. B`)
Using fourth-order degenerate perturbation theory (Bloch/Kato/Schrieffer-Wolff effective Hamiltonian $h_4$) in Coulomb gauge on $S^3$ with two independent angular-momentum implementations ($9j$ symbols vs. explicit harmonic polynomials on $S^3 \subset \mathbb{R}^4$), the double-trace two-loop expectation $q_4 = q_4^{(a)} + q_4^{(b)}$ is computed as exact rational power series in $y = \sqrt{x}$:
- **Piece (a) (tree kernel, exact rationals through $y^{12}$, floats $y^{13}..y^{16}$):** $a_6 = -450$, $a_7 = -2184$, $a_8 = -6246$, $a_9 = -13632$, $a_{10} = -\frac{231931}{9}$, $a_{11} = -\frac{132776}{3}$, $a_{12} = -\frac{5104045}{72}$ $\implies q_4^{(a)}(x_H) = -0.7340(1)$.
- **Piece (b) (loop kernel, exact rationals $y^4..y^{10}$ as $J \to \infty$ limits):** $b_4 = -42$, $b_5 = -384$, $b_6 = -\frac{2181}{2}$, $b_7 = -2100$, $b_8 = -\frac{118841}{36}$, $b_9 = -\frac{128452}{27}$, $b_{10} = -\frac{306863}{48}$ $\implies q_4^{(b)}(x_H) = -1.500(3)$ (Padé `[-1.4987, -1.5044]`).
- **Final Quartic Coefficient & Three-Saddle Hawking-Page Structure:**
  $$q_4(x_H) = -2.234(3), \qquad b = g^4[-31.057(5) - 5.884(8)] = -36.94(1)\,g^4 = -1.481 \times 10^{-3}\,\lambda^2 < 0.$$
  Flipping the sign to $b > 0$ would require $q_4(x_H) > +11.79$ (a `14`-unit swing). Because $b < 0$, the transition is **first order**, with three saddles (thermal AdS, unstable small black hole $u_s = \sqrt{m_1^2/(2|b|)}$, stable large black hole) and weak-coupling temperatures:
  $$T_H = T_H^{(0)}(1 + 2g^2 - 11.50 g^4), \quad T_c = T_H^{(0)}(1 + 2g^2 - 13.84 g^4), \quad T_{\min} = T_H^{(0)}(1 + 2g^2 - 16.18 g^4), \quad \frac{T_H - T_c}{T_H} = \frac{|b|}{6\beta_0} = 2.337 g^4.$$

#### Critical Obstructions, Mode-Cutoff Counterterm & Multi-Agent Protocol (`Sec. 8–9`, `App. C`)
1. **Silent Mode-Cutoff Renormalization Counterterm (`Sec. 9`):** A hard angular-momentum cutoff $J$ on $S^3$ breaks superconformal/Lorentz invariance and induces a **finite multiplicative renormalization of the Coulomb kernel**: $\Delta^{-1} \to (1 - \frac{4}{3}g^2)\Delta^{-1}$ ($\delta h_4 = -\frac{4}{3}h_2^{\rm Coul}$). **Critically, two independent codebases BOTH agreed on $d_4(x_H) = -9.7$** (10% off the exact Bethe-ansatz two-loop Hagedorn target $d_4(x_H) = -10.7287$), and only testing against exact two-loop dispersion relations uncovered the missing $-\frac{4}{3}$ counterterm (yielding $-10.71(2)(6)$ vs. $-10.7287$). The paper **has not derived $\frac{4}{3}$ analytically**; it argues $b$ is topologically protected because mass and Coulomb counterterms are single-trace $O(g^4)$ whereas $b$ is double-trace and cutoff-labeling-insensitive.
2. **Disclosed Unresolved Gaps (`Sec. 8`, `App. C`):** (i) In pure YM cross-checks against AMMPV, 6 of 7 vertex classes match, while the 7th class ($C_2^2 + C_4$) disagrees by `0.8` in units of $q_4$ (unresolved; if AMMPV is correct, $b$ becomes *more* negative); (ii) Piece (b) coefficients $y^7..y^{10}$ come from a **single** contraction engine (explicitly disclosed exception to Rule 1).
3. **Appendix C Multi-Agent Research Architecture:** Memoryless workers with narrow briefs + 1 coordinator maintaining a canonical design doc under three strict rules: (1) dual independent implementations/methods or exact check; (2) pre-production known-answer gates ($su(2)$ sector $c_3 = 2x^3, Q_4 = 4x^3+8x^4$, $N=2,3$ matrix models, AMMPV, supertrace identities); (3) **never average disagreements** — chase until falsified.

### 2.3 Independent CPU Spot-Check Ledger (All Headline Constants Verified)

| Paper | Quantity / Formula | Paper Value | Independent CPU Verification | Match |
|---|---|---:|---:|---|
| `2611.00174v1` | $x_1^* = \operatorname{arcsinh}(1)/\pi$, $\xi_1^* = (x_1^*)^2/3$ | `0.2805499`, `0.0262361` | `0.2805499262`, `0.0262360870` | Exact |
| `2611.00174v1` | $\Lambda_V = 12\pi^2/(\pi^2 + 4\operatorname{arcsinh}^2 1) = (1/12+\xi_1^*)^{-1}$ | `9.1266340` | `9.1266340256` | Exact |
| `2611.00174v1` | $\kappa_{\rm tip} = \frac{4\cdot 2^{3/4}}{9\sqrt{\pi}}$, $2\pi\kappa_{\rm tip}$, $A_1$ | `0.4217111`, `2.649689`, `0.483` | `0.4217111096`, `2.6496890479`, `0.4829856608` | Exact |
| `2611.00174v1` | Table 4 Row 8 $I(0) = 4 - 3\ln 3 + 4\ln 2$ | `3.4767...` | `3.4767518562` | Exact |
| `2611.00175v1` | $z(x_H)$ at $y_H = 2-\sqrt{3}$, $T_H^{(0)} = 1/\ln(7+4\sqrt{3})$ | `1`, `0.37966...` | `1.000000000000001`, `0.3796628588` | Exact |
| `2611.00175v1` | Schur invariant $I = \frac{1}{2}Q_4 + \frac{2c_3^2}{A_2(x_H)}$ (literal / comm.) | `1.11918`, `1.1200` | `1.119183`, `1.119952` ($A_2 = 0.9742786$) | Exact |
| `2611.00175v1` | Exact rational partial sums $q_4^{(a)}(y^6..y^{16})$, $q_4^{(b)}(y^4..y^{10})$ | `-0.7339`, `-1.4925` | `-0.733907`, `-1.492515` | Exact |
| `2611.00175v1` | $b/g^4$, $b/\lambda^2$, $(T_H-T_c)/(T_H g^4)$ | `-36.94`, `-1.481e-3`, `2.337` | `-36.9415`, `-1.4814e-3`, `2.3376` | Exact |

---

## 3. Live Cross-Pollination Anchor Verification (`Foundation-0/cave-expedition` & `Foundation-0/continuum`)

Both anchor repositories were verified live via `gh api` on `2026-11-29`. Both satisfy **`isPrivate == false`** (`Foundation-0` has `47` public repos; `Moissanite-Labs` has `43` public repos).

### 3.1 `Foundation-0/cave-expedition` (`isPrivate=false`, `default_branch=main`, `pushed=2026-11-29T00:54:45Z`)
- **Open PRs (`4`):** `#30` (`fix/issue-29-historical-operators-ci-and-bindings`), `#27` (`symbiosis/track-s17-s18-s19-baselines`), `#26` (`feat/symbiosis-track-s20c-physical-telemetry`), `#1` (`expedition/sync-audit-020r-and-pr-links`).
- **Open Issues (`7`):** `#33` (Follow-ups from `#32`), `#31` (*[Convergence Map] Six Exact-Operator Convergences Across Silicon, Post-Training, Convex Geometry, Multi-Agent Cohomology & Formal Verification*), `#29`, `#24`, `#17`, `#10`, `#2`.
- **Non-`main` Branches (`15`, `7` diverged ahead of `main`, `8` behind/merged):**
  - Diverged (`ahead > 0`): `expedition/sync-audit-020r-and-pr-links` (`+17/-34`), `feat/round10-standalone-and-bw16-checks` (`+1/-21`), `feat/symbiosis-track-s20c-physical-telemetry` (`+1/-6`), `feat/twin-coherence-ci-20261122` (`+2/-27`), `fix/ci-every-push-20261122` (`+2/-27`), `fix/issue-29-historical-operators-ci-and-bindings` (`+1/-4`), `symbiosis/track-s17-s18-s19-baselines` (`+1/-6`).
  - Behind (`+0`): `feat/historical-operators-schur-fold-farkas` (`-5`), `feat/natural-pattern-cave-shadows` (`-1`), `feat/pages-site` (`-26`), `feat/twin-coherence-ci-20261123` (`-15`), `fix/ci-every-push-20261123` (`-19`), `outside/gate5-unification` (`-31`), `outside/symbology-and-raw-data-map` (`-32`), `study/amendment4-code` (`-11`).
- **Core Primitives Relevant to Cluster D:** `studies/` + `feat/historical-operators-schur-fold-farkas` (Schur complement, Farkas duality), `verification/` (audit ledger), `symbiosis/`, and Issue `#31` convergence map (`Al-Kashi` fixed-radix wall, $L_\infty$ vs $L_2$ polar-cap split, `A_16` / `BW_16` lattice checks).

### 3.2 `Foundation-0/continuum` (`isPrivate=false`, `default_branch=main`, `pushed=2026-11-29T15:22:16Z`)
- **Open PRs (`4`):** `#23` (`smith/supersede-continuum-2`), `#19` (`smith/condensed-generator-a2da1802`), `#8` (`audit/2026-11-22`), `#1` (`c0ntinuum`).
- **Open Issues (`10`):** `#22`, `#21` (*[Breakthrough Tracker] Active Exact-Arithmetic Witnesses, Metric Curvature Triad...*), `#18`, `#17`, `#15`, `#14`, `#10`, `#7` (float audit on `optimal_inertia_rank.py`), `#6`, `#5`.
- **Non-`main` Branches (`12`, `5` diverged ahead of `main`, `7` behind/merged):**
  - Diverged (`ahead > 0`): `anthology` (`+5/-27`), `audit/2026-11-22` (`+3/-24`), `c0ntinuum` (`+3/-27`), `smith/condensed-generator-a2da1802` (`+1/-7`), `smith/supersede-continuum-2` (`+7/-24`).
  - Behind (`+0`): `expedition/synthesis-instruments` (`-25`), `feat/cross-civilizational-periodic-table-of-invariants` (`-25`), `feat/curvature-triad-and-transform-crossover` (`-1`), `feat/s174-galactic-shadow-duality` (`-22`), `fix/issue-11-ast-guard-followups` (`-22`), `site/continuum-pages` (`-7`), `smith/supersede-continuum-3` (`-20`).
- **Core Primitives Relevant to Cluster D:** Self-contained pure-Python `periodic-table-invariants/` (`PT-01..PT-16`), notably **`PT-07`** ($\kappa_{\rm sub}(x) = x/(1-x)$ Subtractive Cancellation Wall), **`PT-13`** (Schur Complement Block Elimination & Certified Sylvester Inequality), **`PT-14`** (Commutation Defect & Order-2 BCH Cancellation), and **`PT-16`** (Dimensionless Geometric Hysteresis & Bifurcation).

---

## 4. Turn-0 Domain-Stripped 7-Pillar Interposition (`SOP-19`) & `SOP-16` Heritage Check

### 4.1 `portal_ingest_interpose.py` Live Results (`Stage A` Domain-Stripped Primitives)
Running `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py` on strictly domain-stripped mathematical primitives returned:
- **Core Math Combined (`hexagonmath-2611.00174-00175`):** **`3/7` pillars hit** (`pure_math_formal` score `5`, `architecture_silicon` score `3`, `optimization_quantization` score `2`); `law5_guard = TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`.
- **Full Paper Primitives (including `2611.00175v1` App. C multi-agent dual-code oracle protocol):** **`4/7` pillars hit** (adding `verification_swarm` score `2`: `eval_governance_efficiency`, `multi_agent_collective_ladder`).
- **Top 12 RAG Hits Surfacing Across Combined / Individual Runs:** `track-s21d-point-charges-n7-n8-frontier`, `track-s21h-point-charges-lean-compiler`, `track-s21a-conformal-coxeter-shells`, `repo:Foundation-0/ramanujan`, `repo:Foundation-0/cave-expedition`, `repo:Foundation-0/hawking`, `track-s65-two-way-barrier-and-jensen-compute-unlock`, `track-s85-mesh-transformations-unlock`, `track-s89-islamic-heritage-corpus-atlas`, `track-s91-transhistorical-k26-convergence`, `track-s149-cave-expedition-historical-theorems`, `repo:Foundation-0/point-charges`.
- **`SOP-22` Baseline (`forward_unlock_explorer.py --live-wave22`):** Completed cleanly (`623` total paths: `126` depth-1, `497` depth-2, `471` verified bridges, `40` Law-5 rejections sampled), confirming the pure-$\mathbb{Q}$ Smith `EV/cost` schema used below for `U-1..U-5`.

### 4.2 Complete 7-Pillar Exact-Operator Audit Matrix (Laws 2, 4, 5 — Zero Language Smuggling)

| # | Pillar | Exact Operator Transfer (Verified) | Explicit Law-5 Obstruction / Non-Convergence Boundary |
|---|---|---|---|
| **1** | **`Foundation-0/cave-expedition`** | `feat/historical-operators-schur-fold-farkas` & Issue `#31` directly match `174v1` LP Farkas duality (`Thm 1–5`) and `175v1` Schur elimination (`b = b_tilde - kappa^2/m_2^2`); `aletheia` audit twin hosts `175v1` App. C oracle-gate discipline. | Do NOT equate "cave shadows" metaphorically with holographic AdS/CFT duality — restrict strictly to typed Schur/Farkas/interval certificates. |
| **2** | **`Foundation-0/continuum`** | **`PT-13`** (Schur complement elimination) is the exact algebraic operator behind `175v1`'s scheme-invariant $I = \frac{1}{2}Q_4 + \frac{2c_3^2}{A_2}$; **`PT-07`** (subtractive cancellation wall) matches `174v1` App. G's analytic $0/0$ removal in Rows 4, 6, 9, 10; **`PT-16`** matches `175v1` GWW saddle hysteresis. | `PT-01..PT-06` Diophantine resonance / gear trains have NO typed isomorphism to `174v1`/`175v1` (explicitly excluded). |
| **3** | **`math0` / `quotient-lp-bounds` / `incentre-lattices` / `point-charges` / `ramanujan` / `hawking` / `gfq-codes`** | (a) `quotient-lp-bounds/studies/exact_farkas_delsarte_bench` + `gfq-codes` directly couple to `174v1` + `[OpenAI]` + `[Salmon1/2]` Delsarte/Cohn-Elkies LP duality; (b) `point-charges` (`ia.py`, `S21d/S21h` Lean compiler) matches `174v1` App. G Table 4 outward-rounded interval certification; (c) `ramanujan` (`pgl2_mellin`, `btz_graphs`, `sums_mixers`) matches `174v1` App. A Mellin obstacle + `[Tierz]` `2512.00361` Gauss-sum kernels; (d) `Foundation-0/hawking` (currently README-only stub) gains its first executable exact-$\mathbb{Q}(\sqrt{3})$ Hawking-Page module from `175v1`. | **Critical Law-5 Wall on `point-charges`:** `point-charges` solves 3D Newtonian Coulomb equilibria ($1/|x-a_i|$ in $\mathbb{R}^3$), whereas `174v1` uses 2D logarithmic potentials ($\log|T_{x'}(b)|$) on the slit strip $\mathbb{S}$. The shared operator is **interval-arithmetic certification (`Arb`/$\mathbb{Q}$-enclosure)** and Riesz potential formalism, NOT identical PDEs! |
| **4** | **`Moissanite-Labs` (`SiliQuant`/`Weft`/`SiliKernels`/`HoloSphere`/`SiliSense`/`S211..S223`)** | (a) `S21a` ($E_8^{\rm Had}$ Coxeter theta-shell packing), `S211` (hypersphere tensors), `S212` (LP-parity Lean), `S222` (`Sloane Had.16.3` spherical KV codebooks) connect via `[OpenAI]`/`[Salmon2]` Mellin/Delsarte spherical-code LP ceilings; (b) `S72b` (`siliquant-s72b-saddle-point-lean4`) maps to `174v1` App. D uniform two-saddle steepest descent (`Cor D.2`); (c) `S117`/`S216`/`S219..S222` (`FWHT_256`, `Had16`, RoPE truncation) map to `175v1` Sec. 9 truncated-basis counterterm auditing; (d) `174v1` Sec. 8 eighth-turn chirp-Hankel $\mathcal{R}$ shares unitary chirp-transform structure with `HoloSphere` spectral transforms. | **Law-5 Walls:** (i) `174v1` position-space strip majorant is fixed $d=2$ Virasoro and does NOT transfer directly to $d \in \{8,16,24\}$ quantizers (must route through Mellin/Krawtchouk LP); (ii) `175v1` 3-loop QFT UV cutoff is NOT identical to finite-bit quantization rounding — only the abstract non-commutation $[P_J, \text{Sym}] \ne 0$ counterterm test transfers. |
| **5** | **`OptiFab` (`physical_engineering`)** | **Confirmed `N/A` (Non-Convergence under Law 5).** Neither `174v1` nor `175v1` supplies a typed mechanical/manufacturing/PLC operator that outperforms existing `OptiFab` / `S173` models. | Explicitly quarantined: do NOT smuggle "thermal phase transition" into physical manufacturing thermodynamics without a shared governing equation. |
| **6** | **`Aletheia` & `aletheia-corpus`** | **Exact Protocol Transfer:** `175v1` App. C's 3-rule multi-agent protocol (dual independent code/method, known-answer oracle gate, never average disagreements) + Sec. 9's discovery that **dual-code agreement fails on shared-basis truncation bias** directly hardens `Aletheia` R5 (`CS-08..CS-28`) and benchmarks against `aletheia-corpus` (`8,504` files). | `175v1` App. C is an empirical research workflow (`N0/N1`), not a formal Lean completeness proof. |
| **7** | **`Bayt al-Hikma` (`SOP-16`, `OWN_TERMS_FIRST`)** | **Exact Historical Operator Resonance:** (a) **Al-Kashi (`1427 CE`, Engine 2)** fixed-radix remainder control & chord cancellation avoidance $\leftrightarrow$ `174v1` App. G analytic singularity removal (`sin(pi u)/(pi u(1-u))` Taylor tail at $k=60$, `phi_1(t/2)`) + outward-rounded Arb interval enclosures (zero silent drift); (b) **Al-Khayyam / Ibn al-Haytham (Engines 3 & 4.1)** low-degree polynomial caustic/fold root-multiplicity classification $\leftrightarrow$ `175v1` GWW quartic-on-cubic saddle bifurcation ($b < 0$ vs. $b > 0$). | **Explicit Law-5 Numerology Rejection:** Al-Farisi's rainbow refractive index $n = 4/3$ (`Engine 4.2`) vs. `175v1`'s Coulomb counterterm $\delta h_4 = -\frac{4}{3}h_2^{\rm Coul}$ is pure coincidental fraction sharing and is **STRICTLY REJECTED**. `bio_connectome` (`S102` fly brain) is also confirmed `N/A`. |

---

## 5. Ranked `SOP-22` (`CS-31`) Forward Unlocks (`U-1..U-5`) & Falsifiable `EXP-Q109a..e` Proposals

All proposals below use honest novelty quarantine (`N0` prior art separated from `N1` new formalization/verification/operator bridges and gated `N2` discovery criteria), explicit oracle classes, exact pure-$\mathbb{Q}$ Smith `EV/cost`, control arms, falsifiable Stage-1 kill gates, and Law-5 obstruction walls.

| Rank | Unlock / `EXP-Q` | `LOCK` $\times$ `KEY` Bridge | Novelty | Oracle | Pure-$\mathbb{Q}$ Smith `EV/cost` | Stage-1 Falsifiable Kill Gate |
|---|---|---|---:|---|---:|---|
| **`U-1`** | **`EXP-Q109a`** | `2611.00174v1` App. G Table 4 (`11` Arb inequalities) $\times$ `point-charges` `S21h` Lean4 interval compiler + `quotient-lp-bounds` | `N1` | `exact` | `18/5` (`3.6000`) | **KILL_IF** pure-$\mathbb{Q}$ dyadic mean-value enclosure fails Rows 8–10 in $\le 10\text{ s}$ CPU / $>5\times 10^5$ subintervals or fails `audit-check --lean-audit` |
| **`U-2`** | **`EXP-Q109b`** | `2611.00174v1` Thm. 3/7 + Sec. 8 eighth-turn + `[Salmon1/2]`/`[OpenAI]` $\times$ `quotient-lp-bounds` (`exact_farkas_delsarte_bench`), `gfq-codes`, & `SiliQuant` (`S21a`/`S211`/`S212`/`S222`) | `N1` (`N2` gated) | `exact` | `7/2` (`3.5000`) | **KILL_IF** Mellin/Krawtchouk detuned quantile test polynomials lose exact rational feasibility or trail Hermite/Laguerre SDP bounds by $>1\%$ at $d \in \{8,16,24\}$ |
| **`U-3`** | **`EXP-Q109c`** | `2611.00175v1` Schur invariant $I$, GWW cusp, $\mathbb{Q}(\sqrt{3})$ series, piece-(b) $y^7..y^{10}$ $\times$ `continuum` (`PT-13`/`PT-16`) & `Foundation-0/hawking` | `N1` (`N2` gated) | `exact` | `16/5` (`3.2000`) | **KILL_IF** zero-float $\mathbb{Q}(\sqrt{3})$ oracle fails $z(x_H)=1$, $su(2)$ gate ($c_3=2x^3, Q_4=4x^3+8x^4$), $N=2,3$ matrix gate, or R4 3-mode determinism |
| **`U-4`** | **`EXP-Q109d`** | `2611.00175v1` Sec. 9 mode-cutoff counterterm $-\frac{4}{3}h_2^{\rm Coul}$ + App. C 3-rule protocol $\times$ `Aletheia` R5 (`aletheia-corpus`) & `SiliQuant`/`HoloSphere` (`S117`/`S216`/`S222`) | `N1` | `exact` + `anchor` | `3/1` (`3.0000`) | **KILL_IF** Truncated-Basis Symmetry-Defect Audit (`TB-SDA`) emits $>5\%$ false positives on exact $H_{16}/\sqrt{16}$ or misses a planted $1\%$ finite truncation counterterm |
| **`U-5`** | **`EXP-Q109e`** | `2611.00174v1` App. A Mellin obstacle + App. D `Cor. D.2` uniform two-saddle + `[Tierz]` `2512.00361` Gauss sums $\times$ `Foundation-0/ramanujan` & `SiliQuant` `S72b` Lean4 | `N1` | `exact` + `sampled` | `27/10` (`2.7000`) | **KILL_IF** `Cor. D.2` uniform remainder is looser than existing `S72b` Chernoff/saddle bounds across practical block sizes $d \le 256$ (finite-$n$ crossover gate) |

### Detailed Proposal Specifications (`EXP-Q109a..e`)

1. **`EXP-Q109a` (`U-1`, `N1`, `exact`, Smith `p=4/5, V=9/1, c=2/1 -> 18/5`):**
   - **Action:** Port `2611.00174v1` Appendix G Table 4's closed-list inequalities (starting with Rows 8, 9, 10: tip expansions of $\operatorname{arccosh}\sinh(u_1+\delta)$ and $I(0) = 4 - 3\ln 3 + 4\ln 2 > 3.476$) into pure-$\mathbb{Q}$ dyadic outward-rounded interval arithmetic + pure-`Init` Lean 4 (`0`-axiom, `0`-sorry) using `Foundation-0/point-charges` `Track S21h`'s witness-to-Lean compiler, eliminating C-library `Arb` from the trusted computing base.
   - **Control:** Independent `python-flint`/Arb reference enclosures at 128–200 bits. **Law-5 Boundary:** Certifies only the $c$-independent `Table 4` leaf lemmas, not the symbolic $c$-dependent remainders (`App. A/D`).

2. **`EXP-Q109b` (`U-2`, `N1` / `N2`-gated, `exact`, Smith `p=7/10, V=10/1, c=2/1 -> 7/2`):**
   - **Action:** Route `2611.00174v1`'s detuned-quantile-comb (`Sec. 7`) and eighth-turn antisymmetrizer (`Sec. 8`, $\Omega[\phi] = \Im\mathcal{R}[\phi]$) through the **Mellin / Krawtchouk dual** (`[OpenAI]` Ch. 1, `[Salmon1/2]`) into `Foundation-0/quotient-lp-bounds/studies/exact_farkas_delsarte_bench` and `Foundation-0/gfq-codes`, producing exact-$\mathbb{Q}$ Farkas dual certificates for binary/spherical codebooks at $d \in \{8, 16, 24\}$ (`SiliQuant` `S21a` $E_8^{\rm Had}$, `S211`, `S222` `Had.16.3` KV codebooks).
   - **Control:** Existing `exact_farkas_delsarte_bench` Krawtchouk baseline + `S21a` complete-shell slack bounds. **Law-5 Boundary:** Strictly uses Mellin/Krawtchouk duals (never position-space $d=2$ Virasoro $T_\zeta$ factors in $d > 2$).

3. **`EXP-Q109c` (`U-3`, `N1` / `N2`-gated, `exact`, Smith `p=4/5, V=8/1, c=2/1 -> 16/5`):**
   - **Action:** Seed `Foundation-0/hawking` with its first zero-float executable verification suite in exact $\mathbb{Q}(\sqrt{3})$: verify $z(x_H) = 1$, GWW cubic cusp, `continuum` `PT-13` scheme-invariance of $I = \frac{1}{2}Q_4 + \frac{2c_3^2}{A_2}$ under operator-ordering gauge transformations, and Tables 1–2 rational series (`a_6..a_{12}`, `b_4..b_{10}`), then Stage-2 independently recompute `2611.00175v1`'s single-engine piece-(b) $y^7..y^{10}$ and audit the unresolved AMMPV 7th-class `0.8` discrepancy (`N2` if resolved!).
   - **Control:** Exact $su(2)$ sector ($c_3 = 2x^3, Q_4 = 4x^3+8x^4$) and $N=2,3$ finite matrix models; `aletheia` R4 3-mode bit-identical check.

4. **`EXP-Q109d` (`U-4`, `N1`, `exact`+`anchor`, Smith `p=4/5, V=15/2, c=2/1 -> 3/1`):**
   - **Action:** Codify `2611.00175v1` Sec. 9 & App. C's key empirical discovery — that **two independent implementations sharing a truncated spectral basis $P_J$ can silently agree on a 10%-wrong answer** until tested against an external symmetry/dispersion oracle — as a mandatory `Aletheia` R5 primitive (**Truncated-Basis Symmetry-Defect Audit**, `TB-SDA`), and run it on `SiliQuant`/`HoloSphere` (`S117` `FWHT_256`, `S216` `Had16`, `S222` quantized RoPE/KV projections) to test for silent multiplicative gain counterterms $1 - \alpha \epsilon^2$.
   - **Control:** Exact unitary $H_{16}/\sqrt{16}$ (zero defect) + planted synthetic $1\%$ counterterm benchmark.

5. **`EXP-Q109e` (`U-5`, `N1`, `exact`+`sampled`, Smith `p=3/5, V=9/1, c=2/1 -> 27/10`):**
   - **Action:** Cross-verify `[Tierz]` `2512.00361` finite quadratic Gauss-sum modular kernels in `Foundation-0/ramanujan` (`sums_mixers.py` & `pgl2_mellin.py`, pure $\mathbb{Q}$ zero-float), and evaluate `2611.00174v1` `Cor. D.2` uniform two-saddle remainder envelope against `Moissanite-Labs/siliquant` `S72b` (`siliquant-s72b-saddle-point-lean4`) across finite block sizes $d \in \{8, 16, 24, 64, 256\}$.
   - **Control:** Existing `S72b` Lean4 saddle/Chernoff tail bounds and exact quadrature; kill immediately if asymptotic $c' \to \infty$ overhead never crosses over for $d \le 256$.
