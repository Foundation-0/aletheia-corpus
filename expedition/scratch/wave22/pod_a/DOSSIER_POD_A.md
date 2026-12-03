# Wave-22 Portal Excavation Dossier — Pod A: Quantum / Complexity / Live-Reasoning & Recursive Nested Links (`SOP-18` / `CS-27`)

- **Scout ID:** `w22-pod-a` (0-context ephemeral Wave-22 portal scout)
- **Date (UTC):** `2026-11-26`
- **Crawl Graph Artifact:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/pod_a/nested_link_graph.json` (`85` DAG-verified nodes, `85` edges, Depths `0 -> 1 -> 2 -> 3`, `T1_CRITICAL=47`, `T2_HIGH=14`, `T3_MEDIUM=10`, `T4_LOW_NOISE=14`)
- **Governance & Epistemic Discipline:** Strictly public sources (`0` CAPTCHA/anti-bot bypasses); **Law 4** explicit `N0` vs. `N1` novelty separation; **Law 5** exact typed mathematical/algorithmic operators and explicit failure/obstruction accounting (**zero vocabulary smuggling**); zero uncontrolled power/energy claims.

---

## 1. Executive Synthesis & Top Paradigm-Shift Discoveries

Across all four primary portals and the recursive Depth `1 -> 2 -> 3` crawl out of `scottaaronson.blog/?p=10379` (plus `SOP-10`/`SOP-18b` GitHub and Hugging Face portfolio checks), four core structural breakthroughs stand out beyond already-captured Wave-6/11 baselines (`Track S75`, `Track S82`, `Track S93`):

1. **Exact Linear-Circuit Exponent for Finite Fourier Transforms (`N (log N)^{1/2+o(1)}`) with Zariski Low-Rank + Sparse Robustness (`OpenAI`, Nov 24 2026, Lean-Formalized):**
   In `The logarithmic exponent of finite Fourier transforms` (Family 379, Lean scope `docs/130.md`), OpenAI proves both an $O_\varepsilon(J N (1 + \log N)^{1/2+\varepsilon})$ batched circuit upper bound via polynomial parity-sign repair and a **Zariski-closure robust lower bound** $s \ge c\, h \sqrt{\log N}$ even when circuits use feedback states $C_s(h)$ plus simultaneous low-rank ($\mathrm{rank}(B) \le \beta h$) and sparse ($|\mathrm{supp}\,Z| \le \eta h^2 \log N / 8$) corrections. This directly governs our **`HoloSphere-V4`** (`Track S156b`/`S157`) `Monarch-16x16` + `FWHT_256` head and **`SiliQuant`** `2DSD` dense+sparse factorization.
2. **Two-Message Quantum Interactive Proofs Equal `PSPACE` via Stoquastic Verification (`Yupan Liu`, `arXiv:2611.31236`) & `GIP` Presentation Loophole (`Kishor Bharti`, `arXiv:2610.00847`):**
   Liu proves ${\rm qq}\text{-}{\sf StoqAM}_1 = {\rm qq}\text{-}{\sf QAM} = {\sf QIP}(2) = {\sf QIP} = {\sf PSPACE}$ by reducing Shen/Shamir sum-check to `CIUniform` (`\eta = 1/(32n^4)`) with EPR "quantum public coins" and a purely stoquastic (`Toffoli`, `CNOT`, `X` + Hadamard) mixed-state SWAP-test verifier—complemented by Bharti's warning that arbitrary physical-theory messages escape `PSPACE` ($\mathsf{GIP}(\mathcal{G}_v^\mathrm{Q}) \supsetneq \mathsf{PSPACE}$) unless message-state coordinates satisfy an explicit effectiveness hypothesis (`Prop 8.9`).
3. **Strongly Polynomial LP (Smale's 9th) + Superpolynomial Simple Polytope Diameter (`Hirsch` Refutation, `OpenAI Family 380`, `docs/380.md`) & Indefinite-Metric Ghost Parity / Null-Cone Gravity (`2607.00096v1`, `2611.34924v1`):**
   Family 380 pairs deterministic strongly polynomial LP (`|\mathrm{supp}\,y| \le 1 + \mathrm{rank}\,A` Farkas) with $n^{\omega(1)}$ simple polytope diameters—directly informing `quotient-lp-bounds` (`PR #5`/`#9`/`#10`). Meanwhile, Bateman–Turok (`2607.00096v1`) escape Ostrogradsky unboundedness at tree level via Krein weak ghost symmetry $A=B+C$ and an $O(1,1)$ $R_t$-homomorphism, while Chandrasekaran (`2611.34924v1`) constructs a Type I factor Lorentzian null-cone path integral with finite-dimensional causal diamond Hilbert spaces.
4. **Recursive Verification & Ecosystem Web (`p=10379 -> Depth 3`):**
   Beyond the already-audited $\omega_F = 9/4$ (`Track S93`) and Anthropic `vp-vnp` (`Track S75`/`S82`), recursive crawling uncovered OpenAI's full Valiant hierarchy separation ($\mathrm{VF}\subsetneq\mathrm{VBP}\subsetneq\mathrm{VP}\subsetneq\mathrm{VNP}$), Kalai–Kumar–Volk Möbius-Walsh $L_1$ circuit pseudorandomness (`2611.21201`), Everett's Lean 4.36.0 BSS permanent separations (`bss-permanent-separations`), Yann Tal's $o(N\log N)$ multitape sorting (`ECCC TR26-331`), Khanna–Putterman–Song's deterministic linear-time MST (`ECCC TR26-339`), Cogentic's Nov 25 unconditional $L_N[1/3,105]$ factoring and $O(r^{1/2-5\times 10^{-6}})$ log-rank bound, and the multi-kernel Lean RH verification stack (`lsernau/grh-lean` + `con-leche` + `con-agua` + `Xena`).

---

## 2. Full-Text Exact-Operator Extraction & Obstructions (Law 5)

### Portal 1: `https://arxiv.org/html/2607.00096v1` — *Escape from Ostrogradsky via Hidden Ghost Parity*
- **Authors:** Sam Bateman (Edinburgh), Neil Turok (Edinburgh & Perimeter Institute), `arXiv:2607.00096v1` [hep-th], 30 Jun 2026. (`SOP-10`/`18b`: zero public GitHub/HF repos linked in manuscript).
- **Exact Operators & Equations:**
  - **Perfect Square (PS) 4-Derivative Action (`Eq. 2`):**
    $$\mathcal{S}_\phi = -\frac{1}{2}\int d^4x\left(\square\phi + \lambda(\partial\phi)^2\right)^2$$
    Free propagator $-i/(p^2+i\epsilon)^2$; causal Green's commutator $\Delta(x) = -\frac{1}{8\pi}\epsilon(x^0)\theta(x^2) \Leftrightarrow \tilde{\Delta}(p) = \epsilon(p^0)\delta_1'(p^2)$ (`Eq. 4`); spectral Wightman two-point function $\tilde{W}(p) = \theta(p^0)\delta_1'(p^2)$ (`Eq. 5`), yielding non-negative particle energies $p^0>0$ and an indefinite state-space inner product.
  - **Krein Decomposition & Generalized Born Rule (`Eqs. 1, 6, 7, 8`):**
    State space is a Krein space $\mathcal{K} = \mathcal{K}_+ \oplus \mathcal{K}_-$ with ghost parity operator $\kappa\mathcal{K}_\pm = \pm\mathcal{K}_\pm$. For projection operators $P^2 = P = P^\dagger$, $\sum P = \mathbf{1}$ and transition operator $A = P_{\mathrm{out}} S P_{\mathrm{in}}$:
    $$\mathrm{Prob}(A) = \mathrm{tr}(A^\dagger A) = \mathrm{tr}(S^\dagger P_{\mathrm{out}} S P_{\mathrm{in}})$$
    **Weak Ghost Symmetry Condition:** If $A = B + C$ with $B = \kappa B\kappa$ (ghost-symmetric) and $C$ null-orthogonal ($\mathrm{tr}(C^\dagger C) = 0 = \mathrm{tr}(B^\dagger C)$), then $\mathrm{Prob}(A) = \mathrm{tr}(B^\dagger \kappa B\kappa) \ge 0$.
  - **Classical $O(1,1) \cong SO^+(1,1) \rtimes K_4$ Embedding & Involution (`Eqs. 14, 15`):**
    Setting $\Omega \equiv \lambda^{-1}e^{\lambda\phi}$ and auxiliary $\Upsilon$:
    $$\mathcal{S}_{1,1} = \int d^4x\left(\partial\Omega\partial\Upsilon + \frac{1}{2}\lambda^2\Omega^2\Upsilon^2\right)$$
    Under $(\Omega,\Upsilon) = (\mathcal{T}+\mathcal{X},\mathcal{T}-\mathcal{X})$, $\mathcal{T}$ has positive kinetic term and $\mathcal{X}$ is the ghost. Ghost parity $\kappa: \Omega \leftrightarrow \Upsilon$ acts on $\phi$ as an exact on-shell involution:
    $$\phi \mapsto -\phi + \frac{1}{\lambda}\ln\left(\square\phi + \lambda(\partial\phi)^2\right)$$
  - **Quantum $R_t$-Homomorphism & Tree-Level Cross Section (`Eqs. 13, 16, 17, 19`):**
    $R^\dagger \Omega R = \lambda^{-1}e^{\lambda\phi}$, $R^\dagger \Upsilon R = \lambda^{-1}e^{-2\lambda\phi}\square e^{\lambda\phi}$, $R_t = e^{iH^0_{\Omega\Upsilon}t} R e^{-iH^0_\phi t}$, giving $S_\phi = R_\infty^\dagger S_{\Omega\Upsilon} R_{-\infty}$ and projection image $R_t P_\chi^{(\phi)} R_t^\dagger = P_\chi^{(\Omega\Upsilon)} + Q_\chi^{(\Omega\Upsilon)}$, where $Q_\chi$ contains exclusively negatively charged operators (zero trace contribution!). At $2\to 2$ tree level, differentiation wrt external test masses occurs *on $|\mathcal{M}|^2$* before on-shell reduction (`Eq. 13`): $\frac{d\sigma}{d\Omega} = \frac{3\lambda^4}{32\pi^2 s} > 0$.
- **Exact Obstructions (Law 5):**
  1. **Tree-Level Scope Boundary:** Proof of positivity holds to **all tree-level transition probabilities**; all-order extension is obstructed by massless collinear IR divergences affecting asymptotic states (deferred to `[19],[25]`).
  2. **Non-Perturbative Measure Inequivalence:** $\mathcal{S}_\phi$ path integral restricts $\Omega > 0$ (positive Euclidean action) whereas $\mathcal{S}_{1,1}$ integrates $\Omega \in \mathbb{R}$ with indefinite kinetic term and wrong-sign potential.
  3. **Spin-2 Decoupling Restriction:** Matches quadratic gravity strictly in the conformally flat limit (`[27]` to appear) where spin-2 graviton, ghost, and vector modes decouple.

---

### Portal 2: `https://arxiv.org/html/2511.16710v1` — *Unblockable Communication With Gravity*
- **Authors:** Andrew J. Groszek, Charles W. Woffinden, Michael D. Harvey, Andrew G. White, Matthew J. Davis (UQ EQUS), `arXiv:2511.16710v1` [physics.gen-ph], 20 Nov 2025.
- **Exact Operators & Equations:**
  - **Newtonian Signal Operator (`Eq. 1`) & Wall-Constrained Extrema (`SM Eqs. 1, 2`):**
    $\mathbf{g}(\mathbf{r}) = \frac{GM}{r^2}\hat{\mathbf{r}}$, $\Delta\mathbf{g} = \mathbf{g}(\mathbf{r}_1) - \mathbf{g}(\mathbf{r}_0)$. For mass moving vertically ($z = d/\tan\theta$) behind a wall at distance $d$ and single-axis sensor at $(\eta, \zeta)$:
    $$g_n(\theta,\eta,\zeta) = \frac{GM}{d^2}\sin^2\theta\left(\cos\theta\cos\eta + \sin\theta\sin\eta\cos\zeta\right)$$
    $$\theta_\pm^*(\eta) = \frac{\eta}{2} \pm \frac{1}{2}\arccos\left(-\frac{\cos\eta}{3}\right) \pmod{180^\circ}$$
    At vertical $\eta = 0^\circ$, $\theta_+^* \approx 55^\circ$, $\theta_-^* \approx 125^\circ$, $z_\pm^* \approx \pm 0.7 d$, achieving $|\Delta g_z| = \frac{4}{3\sqrt{3}}\frac{GM}{d^2} \approx 0.77\frac{GM}{d^2}$ (and $\Delta g_n \equiv 0$ identically when $\eta = \zeta = 90^\circ$).
  - **Gravitational Dipole Antenna Pattern (`SM Eqs. 3–5`):**
    Moving $M$ between $\pm \Delta z$ decays in far field ($r \gg \Delta z$) as $\sim r^{-3}$ (vs EM $r^{-1}$), rotated $90^\circ$ relative to an EM half-wave dipole, with non-zero $0.25$ perpendicular far-field gain and HPBWs $58^\circ$ ($\Delta g_x$), $67^\circ$ ($\Delta g_z$), $77^\circ$ ($|\Delta\mathbf{g}|$).
  - **Mechanical-Transit Shannon–Hartley Channel Capacity (`Eq. 2`):**
    $$C = \frac{1}{2(T+\tau)}\log_2\left[1 + \mathrm{SNR}_{\mathrm{ss}}\frac{\sqrt{f_s \tau}}{(r/r_\circ)^2}\right]$$
    where $T$ is mechanical transit time, $\tau$ is receiver integration time, and $f_s$ is sampling rate.
  - **Experimental Proof-of-Principle (`Fig. 4`, `Table 1`):**
    $1800 \pm 200\,\mathrm{kg}$ elevator counterweight at $0.68 \pm 0.04\,\mathrm{m}$ through brick wall, LaCoste & Romberg Model D gravimeter ($f_s \approx 1.9\,\mathrm{Hz}$, $40\,\mathrm{s}$ LPF, $\sim 2\,\mathrm{nm\,s}^{-2}$ sensitivity at $30\,\mathrm{s}$): $\Delta g_z \approx 50\,\mathrm{nm\,s}^{-2}$, $1\,\mathrm{bit\,min}^{-1}$ ($25\,\mathrm{s}$ transit + $10\,\mathrm{s}$ settle + $25\,\mathrm{s}$ integration), 9 ASCII chars (`Gravity` + `1010101` control), raw BER $\approx 0.01 \to$ averaged BER $\approx 10^{-9}$, channel capacity $\approx 2.4\,\mathrm{bit\,min}^{-1}$ (Table 1 projects $\sim 500\,\mathrm{m}$ range using $75{,}000\,\mathrm{kg}$ mass and $0.01\,\mathrm{nm\,s}^{-2}$ superconducting gravimeter).
- **Exact Obstructions (Law 5):**
  1. **Low-SNR $\tau = T$ Capacity Ceiling:** When $\mathrm{SNR} \gtrsim 0$, $C \sim \tau^{1/2}/(T+\tau)$ is strictly maximized at $\tau = T$; reducing integration $\tau < T$ *reduces* capacity even while raising bit clock rate.
  2. **1-Axis Relative Spoofing vs. 3-Axis Collinear Manifold (`SM Sec. I.3`):** A single-axis relative gravimeter cannot distinguish Alice from an opposite-side collinear mass swapping $0 \leftrightarrow 1$; a 3-axis absolute sensor restricts single-mass spoofing to the collinear ray $\mathbf{r}_i' = \sqrt{M'/M}\,\mathbf{r}_i$.
  3. **$r^{-3}$ Dipole Attenuation & Inertial Transit Bottleneck:** Mechanical acceleration scales poorly vs EM $r^{-1}$ radiative propagation.

---

### Portal 3: `https://teloslab.com/research/introducing-telos-live-1` (via `/api/content` & SVGs)
- **Authors:** Telos Team (`contact@telos-inc.com`, `X: @Telos_lab`), Nov 24 2026 (`hello-human-world` Nov 23 2026). (`SOP-10`/`18b`: `links.github = ""`; zero official Telos-Live-1 HF weights—unrelated HF namespaces `telosnex` and `project-telos` disambiguated and excluded).
- **Exact Architectural Operators (`a1` blocks + `ed35e5056f46cb73bbec.svg`):**
  - **Micro-Turn Autoregressive Sequence:** Unifies streaming video, multi-speaker audio, environment feedback, online reasoning, function calling, and audio output into minimal micro-turn steps $t_0, t_1, t_2, \dots$ allowing interleaved input/output track switching ("think while speaking").
  - **Foreground / Background Duplex Decoupling Protocol:** Foreground model sustains continuous real-time interaction while a Background Model handles long-horizon search, coding, and computer use asynchronously via a duplex scheduling protocol, shared context, and cache management—claiming serving cost reduction to **$\approx 1/10$** of previous full-duplex systems.
- **Quantitative Benchmarks (`5a8c41a5185f8289ea69.svg`):**
  - **`tau-voice` (vs. `GPT-Live-1`):** Telecom `99.1` (`96.5`), Airline `87.8` (`78.0`), Retail `87.7` (`84.2`), Banking `59.8` (`32.0`).
  - **`Full-Duplex-Bench` (`FDB-v1/1.5/2/3`, vs. `GPT-Live-1`):** False Interruptions `4.5` vs `8.5` ($\downarrow$); Context Continuity `4.7` vs `4.6`; False Background Audio Responses `2.0` vs `28.0` ($\downarrow$); Ignoring Irrelevant Interruptions `75.0` vs `54.0`; Multi-Turn Instructions `3.4` vs `3.0`; Conversation Scenarios `4.2` vs `3.7`; Tool Calling Quality `73.0` vs `66.0`; Response Quality `91.0` vs `89.0`.
  - **Quality-Latency Pareto (`Think While Speaking` vs. `Duplex Think-Before-Speaking` vs. `Text Same-Size Thinking`):**
    - `MMSU`: `70.2 @ 1.32 s` vs `71.4 @ 13.43 s` vs `85.8 @ 23.49 s`
    - `OpenBookQA`: `87.5 @ 1.10 s` vs `88.8 @ 8.33 s` vs `94.1 @ 8.66 s`
    - `BBH`: `86.3 @ 0.91 s` vs `85.1 @ 16.45 s` vs `84.9 @ 28.34 s`
    - `CommonEval`: `83.0 @ 0.78 s` vs `82.2 @ 19.20 s` vs `81.2 @ 44.59 s`
- **Exact Obstructions (Law 5):**
  1. **Reasoning-Depth Gap:** On knowledge-heavy `MMSU` and `OpenBookQA`, `Telos-Live-1` (`Think While Speaking`) trails matched-size sequential `Text Thinking` by **`-15.6 pp`** (`70.2` vs `85.8`) and **`-6.6 pp`** (`87.5` vs `94.1`), trading deep serial chain-of-thought for low latency (`0.78–1.32 s`).
  2. **Closed Artifact & KV Accounting Opacity:** Zero public weights, zero code, and no disclosure of background/foreground KV refresh amortization behind the `1/10` serving-cost ratio.

---

### Portal 4 & Recursive Depth `1 -> 2 -> 3` Graph (`scottaaronson.blog/?p=10379`)

#### Prior-Audited `N0` Boundary (Already Captured in `Track S75`, `S82`, `S93`)
- OpenAI's $\omega_F = 9/4$ (`ExactExponent.lean`, $\alpha_F = 1/2$, rectangular formula) and `Euclidean geometry in the asymptotic spectrum of tensors` (`SpectralFlatLaw.lean`, `CAT(0)` normalized mean width vs. `vp-vnp` `Rem D.3`), plus Anthropic's `vp-vnp` branch (`918c8e2778`, `Statement.lean` `Computes`, `perm`, `hc`, `Approximates`, `Beyond` $\exp(\Omega(\log^{4/3} m))$), are already formally dissected in `Track S75`, `S82`, and `S93`.

#### Newly Excavated Wave-22 Depth 1–3 Operators & Theorems
1. **OpenAI Finite Fourier Transform Linear-Gate Exponent (`The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026`, `lean/docs/130.md`, `OAI/LinearAlgebra/FiniteFourier/`):**
   - **Theorem 1.1:** For $J \ge 1$ finite abelian groups $G_1,\dots,G_J$ of common order $N \ge 2$ over field $K$ (with $N \in K^\times$ and primitive $\exp(G_j)$-roots), batched binary linear gate count obeys:
     $$c\, J N \sqrt{\log N} \le C_K(T) \le C_\varepsilon\, J N (1 + \log N)^{1/2+\varepsilon}$$
     Includes Walsh–Hadamard $H_{2^k}$ over $(\mathbb{Z}/2\mathbb{Z})^k$; formal polynomial convolution (`Thm 7.1`, `Cor 8.2`) shares the same exponent over *every* field.
   - **Theorem 1.2 (Zariski Robust Lower Bound with Feedback, Low-Rank, & Sparse Corrections):** If $T$ lies in the Zariski closure over $K$ of sums $M + B + Z$ where $M \in C_s(h)$ (feedback system of $s$ scalar states, $h=JN$), $\mathrm{rank}\,B \le \beta h$, and $|\mathrm{supp}\,Z| \le \eta h^2 \log N / 8$, then $s \ge c h \sqrt{\log N}$.
   - **Exact Mechanisms (`Thm 2.2`, `Thm 4.1`, `Prop 5.2`):** On an $1 \times L$ rectangle of tensor sites, the spectral price of a character table is $(L + \sqrt{1+L^2})\log N$ vs $(L+1)\log N$ for a permutation matrix ($\approx \frac{1}{2}L^2\log N$ gap). The upper bound decomposes Walsh–Hadamard into $m$ commuting sign operators, adds uniform shift batches so counts concentrate in an interval of width $O(\sqrt{m\log m})$, computes exact parity via a degree-$O(\sqrt{m\log m})$ polynomial, and repairs rare exceptional rows using routed short Fourier calls.
   - **Lean Scope Gap (`docs/379.md`):** Both single/batched Fourier bounds and Zariski feedback+low-rank+sparse lower bounds are Lean-formalized; the $\Omega(Jn\sqrt{\log n})$ convolution *lower bound* and $\varepsilon = 0$ upper bound remain open/unformalized.

2. **OpenAI Family 379 & 380 Expansions (`overview.pdf`, `history.md`, `docs/379.md`, `docs/380.md`) + ECCC `TR26-331` / `TR26-339`:**
   - **Valiant Hierarchy (`Paths-trees-and-grids`, `Thm 1.1`):** Over every field $F$, $\mathrm{VF}(F) \subsetneq \mathrm{VBP}(F) \subsetneq \mathrm{VP}(F) \subsetneq \mathrm{VNP}(F)$, witnessed by path, binary-tree, and $n\times n$ grid state sums ($n^{\Omega((\log n)^{1/12})}$ border circuit lower bound; subsume Nov 23 `VP != VNP`).
   - **HC / Permanent Border Bound (`Circuit-lower-bounds-for-HC-and-Perm`, `Thm 1.1`):** $L_F^{[N]}(\mathrm{HC}_N) \ge \exp(c(\log N)^2/(\log\log N)^2)$ over every field (and $\mathrm{Per}_N$ for $\chi \ne 2$).
   - **Multitape Integer Multiplication & Sorting (`docs/379.md` $\to$ `ECCC TR26-331`):** $n(1+\log n)^{1/2+o(1)}$ deterministic multitape multiplication in $O(n)$ cells + $\Omega(n\sqrt{\log n})$ Weak-ETH lower bound; Yann Tal (`ECCC TR26-331` Rev 1) applies Harvey–van der Hoeven transposition to achieve deterministic $O\left(\frac{N\log n}{(\log\log\log n)^{1/2-o(1)}}\right) = o(N\log N)$ multitape sorting!
   - **Strongly Polynomial LP & Hirsch Refutation (`Family 380`, `docs/380.md`):** Deterministic strongly polynomial algorithm for real/rational LP (polynomial bit-length, sparse Farkas witness $|\mathrm{supp}\,y| \le 1 + \mathrm{rank}\,A$) alongside bounded simple rational polytopes with $n$ facets, $n^{o(1)}$ dimension, and $s(n)$-move diameter $n^{\omega(1)}$ (`Hirsch.lean`) even for $s(n) = n^{o(1)}$ face jumps.
   - **Deterministic Linear-Time MST (`ECCC TR26-339`, Khanna–Putterman–Song):** Linear comparison complexity + Pettie–Ramachandran reduction settling deterministic MST in $O(m+n)$ time (ideas generated by `6.2 Astra`).

3. **Yupan Liu (`arXiv:2611.31236`) & Liu–Vidick (`arXiv:2609.15926`) & Kishor Bharti (`arXiv:2610.00847`):**
   - **Main Theorem (`2611.31236`, `Thm 1.1`):** ${\rm qq}\text{-}{\sf StoqAM}_1 = {\rm qq}\text{-}{\sf QAM} = {\sf QIP}(2) = {\sf QIP} = {\sf PSPACE}$.
   - **Mechanism:** Strengthens Shen's degree-reduced sum-check into `CIUniform[\eta]` ($\eta = 1/(32(T+1)^2) = 1/O(|\Phi|^4)$) where a `yes` instance admits input distribution $p$ with $M_{\mathcal{S}}p = U_{m_{\mathrm{out}}}$ and a `no` instance keeps $\mathrm{TV}(M_{\mathcal{S}}p, U_{m_{\mathrm{out}}}) \ge \eta$. Verifier sends $m_{\mathrm{out}}$ half-EPR pairs, applies $U_{\mathcal{S}}^\dagger$, and executes a mixed-state SWAP test (`Toffoli, CNOT, X` + Hadamard basis measurement) with soundness $1 - \eta^2/2$ amplified via `qq-StoqAM` parallel repetition (`Lem 4.2`). Note **Suboptimality Obstruction (`Sec. 4.3`)**: entrywise nonnegative joint density matrices $\rho$ yield only $1/2$ vs. $3/4$ acceptance on EPR tests, so `qq-StoqAM` restricts *gates* (stoquastic verifier), not prover states!
   - **GPT Contrast (`2610.00847`, `Thm 1.3`, `Prop 8.9`):** For classical or quantum message registers, arbitrary General Probabilistic Theory (GPT) provers yield $\mathsf{GIP}_{\mathrm{cl}} = \mathsf{GIP}_{\mathrm{qm}} = \mathsf{PSPACE}$; for arbitrary message cones, non-computable real triangle vertex $v$ in $\mathcal{G}_v^\mathrm{Q}$ makes $\mathsf{GIP}(\mathcal{G}_v^\mathrm{Q}) \supsetneq \mathsf{PSPACE}$ unless `Prop 8.9` coordinate-approximability holds.

4. **Kalai–Kumar–Volk (`arXiv:2611.21201`) — *Möbius-Pseudorandomness for Algebraic Circuits*:**
   - **Definition 1.8 & Theorem 1.9:** $f=\{f_n\}$ is Möbius-pseudorandom if $\frac{1}{N}|\sum_{m=0}^{N-1}\mu(m)\exp(i\pi f_n(m_1,\dots,m_n))| = o(1)$ ($N=2^n$). Proved via Bourgain's `[Bou13a]/[Bou16]` Fourier-Walsh correlation bound for: (a) depth-3 circuits of top fan-in $o(n)$, (b) partial-derivative dimension $o(n)$, (c) $o(n)$ multiplication gates, and (d) `Det` and `Perm` (`Det mod 2` approximated in $L_2$ with Walsh algebra norm $\|D\|_A \le 2^{o(n)}$). **Obstruction:** Fails to extend directly to general $\mathrm{poly}(n)$-size arithmetic circuits or coefficient-level sequences (homogeneous multilinear zero-sparsity trivializes $1/N$ normalization).

5. **Venkatesa Chandrasekaran (`arXiv:2611.34924`) — *An Algebraic Quantization of Gravity from the Null Cone*:**
   - Solves first-order (constrained Plebański BF) gravity constraints on intersecting null cones at finite $G_N$, incorporating boundary edge modes ($\bm{\theta}_{\mathscr{M}} = \frac{1}{16\pi G_N} B_{\mu\nu} \curlywedge \delta\omega^{\mu\nu}$, `Eq. 3.34`).
   - Quantizes canonical pairs via Gaussian wavefunctions generating an irreducible **Type I von Neumann factor**; gluing yields an **absolutely convergent Lorentzian path integral** with finite closed-form graviton pair amplitude despite $G_N$-perturbative $\log$ divergence.
   - Diffeomorphism invariance forces finite-dimensional Hilbert space for bounded causal diamonds; von Neumann trace `Eq. 5.50` $S(\rho_{\mathscr{D}}) = \frac{\langle\widehat{\mathscr{A}}\rangle}{4 G_N \hbar} + \log Z_{\mathscr{D},1}$ on marginally trapped surfaces ($\Theta_{(\ell)}|_S=0, \Theta_{(n)}|_S < 0$) recovers Bekenstein–Hawking + Sen's 1-loop log correction and 1-loop semiclassical Einstein equations.

6. **Depth 2/3 Verification, BSS Real Separations, & Cogentic (`p=10344`, `p=10379` comments):**
   - **Everett (`samueleverett01/bss-permanent-separations`, 36k LOC Lean 4.36.0):** Unconditionally proves $\mathrm{NP}_{\mathbb{R}} \ne \mathrm{PAR}_{\mathbb{R}}$, $\Sigma_2^{\mathbb{R}} \ne \mathrm{PAR}_{\mathbb{R}}$, $\mathrm{BIP}_{\mathbb{R}} \ne \mathrm{PAR}_{\mathbb{R}}$ (parameterized on Anthropic `PermLowerBound` hypothesis + semialgebraic cell derivatives + Newton iteration).
   - **Cogentic Nov 25 Batch (`google-research/cogentic_research_papers`):** Unconditional integer factorization in expected $L_N[1/3, 105]$ time and deterministic $L_N[1/3, 40]$ space (AKS certified); deterministic communication complexity $O(r^{1/2 - 5\times 10^{-6}})$ breaking the Lovász–Saks $\sqrt{r}$ log-rank barrier via third-moment singular tensors + Gaussian tilt; sub-quasi-polynomial $(p^n)^{o(\log n)}$ fixed-characteristic discrete log; exact poly-time $1/5$-approx Nash (`MaximinKiteNE`).
   - **RH Lean Proof & Multi-Kernel Audit Stack (`alpo.ge/remark.pdf` $\to$ `CocoSgt` $\to$ `lsernau/grh-lean` $\to$ `con-leche` + `con-agua` + `Xena`):** Alpöge chains $\sqrt{X}$ theta lifts (`remark.pdf`); `lsernau/grh-lean` condenses the 17.4M-LOC archive into 300k (`grh`) / 76k (`grh-compact`) lines on Lean 4.35.0; `con-leche` proves `model_exists` in set theory for accepted `.olean` export streams; `con-agua` compiles a 5.37 MB x86-64 assembly checker (`checker.s`); Buzzard's `Xena` (`2026/11/12`) formalizes four audit tests blocking statement/tautology/axiom escapes.

---

## 3. Exact Cross-Links to Our Active Expedition Stack (Law 5 — Zero Language Smuggling)

| Wave-22 External Operator / Theorem | Exact Active Stack Target | Exact Structural Isomorphism & Verified Boundary (`Law 5`) |
|---|---|---|
| OpenAI `FiniteFourier` `Thm 1.1` ($O_\varepsilon(JN(\log N)^{1/2+\varepsilon})$ parity-repair) & `Thm 1.2` (Zariski $M+B+Z$ robust lower bound) | **`HoloSphere-V4`** (`Track S156b`/`S157`: `arm9` `Monarch-16x16` + `FWHT_256 x bent4`, `0 B` HBM vocab) & **`SiliQuant`** (`2DSD` dense+sparse, `siliquant#101`) | `FWHT_256` computes $(\mathbb{Z}/2\mathbb{Z})^8$ characters ($2{,}048$ butterfly gates). `Thm 1.2` lower-bounds ANY batched $B_{\text{lowrank}} + Z_{\text{sparse}} + C_s(h)$ compression of Walsh/Fourier heads, while `Thm 4.1` exposes a testable finite-$N$ crossover obstruction vs. radix-2 `FWHT_256` on `sm_86` SMEM! |
| Bateman–Turok `2607.00096v1` Krein decomposition $\mathcal{K}_+\oplus\mathcal{K}_-$, weak ghost symmetry $A=B+C$, $O(1,1)$ $R_t$-homomorphism | **`HoloSphere`** **`LoopCDStrang`** (`Track S130`, `38` pure-`Init` Lean thms: $SU(2,\mathbb{Q})$ BCH cancellation + `LoopCD` chord damping) | Paired $(\Omega,\Upsilon) = (\mathcal{T}+\mathcal{X},\mathcal{T}-\mathcal{X})$ mirrors paired transport/adjoint states where null sector $Q_\chi$ cancels out of observables; warns against naive unbounded 4-derivative momentum without discrete ghost parity $\kappa$ (**obstruction:** `LoopCD` lives on definite $S^{d-1}/SU(2)$, not indefinite Krein metric). |
| OpenAI `Family 380` Strongly Poly LP (`\|\mathrm{supp}\,y\|\le 1+\mathrm{rank}\,A$) & `Hirsch.lean` ($n^{\omega(1)}$ diameter across $n^{o(1)}$-faces) | **`Foundation-0/quotient-lp-bounds`** (`PR #5` Farkas peeling, `PR #9` `S154` `fangcheng`, `PR #10` `S152` TimeCut duality) | Exact complement to `S154`! Confirms sparse Farkas support bounds and warns that vertex-pivoting / local edge walks on quotient polytopes suffer superpolynomial diameter blowup even in subpolynomial dimension, justifying direct dual-flow / `fangcheng` peeling instead of simplex pivoting. |
| Groszek et al. `2511.16710v1` $1/r^2$ gravitational channel, $\theta_\pm^*(\eta)$ extrema, 3-axis $\Delta\mathbf{g}$ collinear spoofing geometry | **`Foundation-0/point-charges`** (`#23/#25/#26` Krawczyk + Bareiss inertia + 4D Gale–Nikaido univalence) & **`SiliSense`** | Shared inverse-square vector field structure $\mathbf{F} \propto \hat{\mathbf{r}}/r^2$: `point-charges` exact interval-arithmetic (`ia.py`) & Bareiss Jacobian minors certify whether multi-mass / multi-gravimeter inverse maps admit $\det J = 0$ spoofing degeneracies. |
| `Telos-Live-1` Micro-turn Foreground/Background Duplex Decoupling (`~1/10` claimed cost) & `Xena` / `con-leche` / `con-agua` + `Bharti` `Prop 8.9` | **`Foundation-0/aletheia`** (`#130` `CS-26` warm `+c_hit*L` vs cold `SOP-17` retire, `R5`/`R10`/`R12`/`R13b`, `SiliQuant` `A_16` `[16,11,4]`) | Telos's foreground/background split maps directly to `aletheia#130` `compact_cost` vs `SOP-17` ephemeral delegation (`CS-26`); `con-leche` / `con-agua` / `Xena` mirror `aletheia` R10/R13b multi-checker statement-fidelity gates; Bharti `Prop 8.9` justifies our strict pure-$\mathbb{Q}$ / bounded-bit coordinates (`MAX_INT_ABS`). |
| Kalai–Kumar–Volk `2611.21201` ($L_1$ Fourier-Walsh algebra norm $\|f\|_A$) + OpenAI `Thm 4.1` + `LinearProgramming.lean` + `Groszek` `SM Eq. 2` + `Bateman–Turok` `Eq. 15` | **`Bayt al-Ḥikma` (`SOP-16`)** (`Track S90` `HeritageExactOperators.lean`, `Track S144` `fangcheng`, `Track S149` `53-TET`, `PREREG-W19` `Piṅgala`/`Ifá`) | **Exact non-metaphorical operator bridges (`Law 5`):** (1) *Jiǔzhāng* fraction-free `fangcheng` (`S144`) pairs with `LinearProgramming.lean` rational bit-length control; (2) `Piṅgala` / *Ifá* `GF(2)` parity hypercubes (`EXP-Q36d`) pair with `Thm 4.1` Walsh parity-sign repair & `2611.21201` $\|f\|_A$; (3) `Al-Bīrūnī` $O(1/\theta)$ geodesy pole (`S90 engine4`) pairs with `2511.16710` $\Delta g_n(\theta,\eta,\zeta)$ vanishing locus ($\eta=\zeta=90^\circ$); (4) `Ibn al-Nafīs` dual-circuit decoupling (`S90 engine5`) pairs with `Telos-Live-1` foreground/background flow; (5) `Al-Ṭūsī` orthogonal curl cancellation (`S90 engine1`) contrasts strictly with `2607.00096` indefinite Krein parity $\kappa$. |

---

## 4. Five Steelmanned Falsifiable Experiment Candidates (`EXP-Q43a` – `EXP-Q43e`)

1. **`EXP-Q43a` (`HoloSphere-V4` / `SiliQuant` $\times$ OpenAI `FiniteFourier` `Thm 1.1` / `1.2` Finite-$N$ Crossover & Zariski `2DSD` Bound):**
   - **Hypothesis:** Implement OpenAI `Thm 4.1` / `Sec. 5` batched Walsh–Hadamard polynomial parity-repair circuit in pure-$\mathbb{Z}/\mathbb{Q}$ gate-counter + `sm_86` PTX microkernel for $N \in \{256, 1024, 4096, 65536\}$, batch $J \in \{8, 64, 512, 4096\}$; simultaneously measure `HoloSphere-V4` (`arm9` Monarch-2 + `FWHT_256`) and `SiliQuant` `2DSD` (`B_lowrank + Z_sparse`) residuals against `Thm 1.2`'s $(\mathrm{rank}\,B, |\mathrm{supp}\,Z|)$ lower bound.
   - **Controls (`CS-08`):** Standard radix-2 Cooley–Tukey `FWHT_N` (`N log2 N` ops, `0` batch coupling), matched-byte `arm8a_lowrank16_bias` (`16.5 KiB`), and `262 KiB` dense `arm4`.
   - **Kill Gate:** **KILL** parity-repair replacement on `HoloSphere-V4` if at $N=256$ (and $N \le 4096$) the `Thm 4.1` circuit incurs $> 1.05\times$ `FWHT_256` `sm_86` latency, $> 0\,\mathrm{B}$ register spill, or higher SASS ops—explicitly pinning the asymptotic crossover $N^*(J)$.

2. **`EXP-Q43b` (`LoopCDStrang` `Track S130` $\times$ Bateman–Turok `2607.00096v1` Discrete $O(1,1)$ Krein Weak Ghost Symmetry):**
   - **Hypothesis:** Formalize in pure-`Init` `Lean 4.36.0` (extending `LoopCDStrang/IntPoly.lean`) a finite-dimensional rational Krein matrix identity showing that any discrete transition $A = B + C$ under $J = \mathrm{diag}(+I_d, -I_d)$ with $B = JBJ$ and null-orthogonal $C$ satisfies $\mathrm{tr}(A^\dagger J A J) = \mathrm{tr}(B^\dagger J B J) \ge 0$, and test a discrete $(\Omega,\Upsilon)$ ghost-parity-paired 4-difference recurrence against unconstrained 4-derivative momentum over $T \in \{16, 64, 128\}$ steps.
   - **Controls:** (1) Unconstrained 4-derivative recurrence without $\kappa$ (Ostrogradsky drift baseline); (2) Definite $SO(2,\mathbb{Q})$ Cayley geodesic retraction (`S132b`); (3) Anti-symmetric perturbation violating $\kappa B \kappa = B$ or $\mathrm{tr}(B^\dagger C) = 0$.
   - **Kill Gate:** **KILL** if Lean proof fails zero-`Classical.choice` check OR if $(\Omega,\Upsilon)$ Krein pairing fails to suppress multi-step norm/energy blowup by $\ge 10\times$ vs. unconstrained 4-derivative baseline at matched state width.

3. **`EXP-Q43c` (`Foundation-0/quotient-lp-bounds` $\times$ OpenAI `Family 380` Sparse Farkas & `Hirsch.lean` High-Diameter Polytopes):**
   - **Hypothesis:** Build an adversarial pure-$\mathbb{Q}$ quotient-LP suite injecting `Hirsch.lean`-style low-dimensional ($d = n^{o(1)}$), high-facet simple polytope gadgets alongside `S154` Sokoban/Delsarte and `S152` TimeCut LPs; test whether sparse-support Farkas (`|\mathrm{supp}\,y| \le 1 + \mathrm{rank}\,A`) + *Jiǔzhāng* `fangcheng` peeling (`S144`/`S154`) avoids superpolynomial edge-walk blowup while bounding intermediate rational bit-length (`max_bitlen`).
   - **Controls:** (1) Standard primal edge-pivoting simplex baseline; (2) Dense `Fraction` pivoting (`S154` baseline); (3) Degree-matched random polytopes.
   - **Kill Gate:** **KILL** if `fangcheng` + sparse Farkas either exceeds polynomial bit-length growth (`> 4\times` input bit-length scaling factor on `Hirsch` gadgets), fails `100%` `aletheia mutate` (`0` survived), or if simplex already finishes in $< 2(n-d)$ pivots across all `S154` MDP polytopes (bounding the failure strictly to adversarial polytopes).

4. **`EXP-Q43d` (`Foundation-0/point-charges` $\times$ Groszek et al. `2511.16710v1` Multi-Mass / Multi-Sensor Gravitational Spoofing Univalence):**
   - **Hypothesis:** Reuse `point-charges` pure-$\mathbb{Z}/\mathbb{Q}$ interval arithmetic (`ia.py`) + Bareiss Jacobian rank certifier on inverse-square dipole fields $\Delta\mathbf{g}(\mathbf{r}) = GM\sum$ to audit whether a $k=2$-mass adversary can spoof a single 3-axis absolute gravimeter ($m=1$), and prove the minimum station count $m^*$ achieving 4D/6D Gale–Nikaido univalence (`point-charges#26`), while machine-checking $\theta_\pm^*(\eta)$ extrema and the $\tau = T$ low-SNR Shannon-Hartley optimum.
   - **Controls:** (1) 1-axis relative sensor ($m=1$, 1D, known spoofable); (2) Single-mass 3-axis ($k=1, m=1$, collinear ray); (3) Shuffled random geometry.
   - **Kill Gate:** **KILL** the $m=1$ 3-axis anti-spoofing guarantee if Bareiss/Krawczyk certifies a non-collinear $\det J = 0$ degeneracy or exact 2-mass spoof box within sensor resolution ($\le 2\,\mathrm{nm\,s}^{-2}$); otherwise certify the exact separation threshold $m^*$.

5. **`EXP-Q43e` (`Aletheia` `CS-26` `#130` & `HoloSphere` `H_256 x bent4` $\times$ `Telos-Live-1` Duplex Crossover & `KKV` `2611.21201` Möbius-Walsh Spectrum):**
   - **Hypothesis:** (Part A) Extend `aletheia#130` pure-$\mathbb{Q}$ `compact_cost` model with foreground micro-turn refresh cost ($+ c_{\text{hit}} L_{\text{fg}}$ per turn) and async `SOP-17` background delegation ($L_{\text{bg}}$) and calibrate against our real 54k-turn swarm transcripts (`EXP-Q42e`) to test Telos's `1/10` cost claim. (Part B) Compute exact Walsh–Fourier $L_1$ algebra norm $\|(-1)^f\|_A$ and Möbius correlation $|\frac{1}{256}\sum_{m<256}\mu(m)(-1)^{f(m)}|$ (`2611.21201`) across `HoloSphere-V4`'s `H_256 x bent4` byte projections and `SiliQuant` `A_16` codewords.
   - **Controls:** (1) Monolithic turn-based context retention (`CS-26` baseline); (2) Uniform random Boolean functions vs. low-degree polynomials (`deg <= 2`) on $n=8$ variables (`p_Holm < 0.01`).
   - **Kill Gate:** **KILL** Telos's `1/10` cost multiplier under `aletheia#130` weights if real-transcript replay achieves `< 2.0\times` net cost reduction after foreground KV refresh + async handoff overhead; **KILL** Part B diagnostic if `H_256 x bent4` Walsh-$L_1$ norms are statistically indistinguishable from random ($p_{\text{Holm}} \ge 0.05$).
