# External Portals Excavation Report — Papers & Open-Endedness (SOP-18 / SOP-19)

**Scout:** `ext-scout-papers` | **Scope:** Strictly read-only public web excavation (HTTP 200 across all 3 primary portals + depth 1->2 outbound targets; zero CAPTCHA/anti-bot gates encountered or bypassed).  
**Turn-0 Interposition Artifact:** [`EXT_INTERPOSE_PAPERS.json`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/EXT_INTERPOSE_PAPERS.json) (`aletheia.turn0_interpose.v1`, `7/7` pillars hit, `8/8` `EXACT_OPERATOR_VERIFIED` RAG hits).

---

## 1. Portal Summary Table

| # | Portal URL | Exact Title | Authors & Date | Status / Fetch SHA-256 | Primary Outbound Code / Data / Companion Links |
|---|---|---|---|---|---|
| 1 | `https://arxiv.org/html/2611.12880v1` (abs: `https://arxiv.org/abs/2611.12880v1`) | **Kolmogorov-Chapman Maps: Trajectory-Free Learning for Simulating Molecular Dynamics** | Majdi Hassan, Marta Skreta, Dominique Beaini, Kirill Neklyudov (`2026-11-09`) | **HTTP 200 (OK)**<br>HTML sha256: `7ddbd0f8...1568af` (`1,022,762` B) | Code: `https://github.com/majhas/kc-maps` (MIT, JAX/Flax/OpenMM)<br>Checkpoints/Data (depth-2 from README): `https://huggingface.co/majhas/kc-maps` |
| 2 | `https://arxiv.org/html/2611.11862v1` (abs: `https://arxiv.org/abs/2611.11862v1`) | **Are UFOs Real? Introducing Unified Factored Organizers** | Thomas X. Sheppard, Alon Albalak, Joel Lehman, Kenneth O. Stanley (`2026-11-09`, Lila Sciences) | **HTTP 200 (OK)**<br>HTML sha256: `b43c1d47...118326` (`464,830` B) | Code: `https://github.com/fl97inc/are-ufos-real` (Apache-2.0, PyTorch)<br>Foundation: `arXiv:2505.11581` (FERH), `arXiv:2611.11020` (UFR vs forgetting), cited `github.com/SilvanCodes/set-neat` |
| 3 | `https://www.lila.ai/news/a-new-synthesis-for-the-field-of-open-endedness` | **A new synthesis for the field of open-endedness** | Kenneth Stanley, PhD (SVP, Open-endedness), Joel Lehman, Alon Albalak, David D'Ambrosio, Sebastian Gabriel, Thomas Sheppard, Joel Simon (`2026-11-10`) | **HTTP 200 (OK)**<br>HTML sha256: `d0f1bb5f...118eb9` (`142,915` B) | Code: `https://github.com/fl97inc/are-ufos-real`, `https://github.com/karpathy/autoresearch`, `https://github.com/algorithmicsuperintelligence/openevolve`<br>Interactive demo: `https://oe-science-lab.pages.dev/` (SvelteKit SPA)<br>4 released preprints: `arXiv:2611.11740`, `arXiv:2611.11725`, `arXiv:2611.11862`, `arXiv:2611.11020` |

---

## 2. Portal-by-Portal Deep Excavation (Stage A + Stage B + Outbound DAG + Adversarial/Steelman Hooks)

### Portal 1: `https://arxiv.org/html/2611.12880v1` — *Kolmogorov-Chapman Maps: Trajectory-Free Learning for Simulating Molecular Dynamics*

#### Metadata & Outbound Link DAG (Depth 1 -> Depth 2, Cycle-Safe)
- **Citation:** Majdi Hassan, Marta Skreta, Dominique Beaini, Kirill Neklyudov (Mila, Université de Montréal, Institut Courtois, Valence Labs). Submitted `2026-11-09` (`arXiv:2611.12880v1 [cs.LG]`, CC BY 4.0).
- **Depth-1 Links:**
  - `https://github.com/majhas/kc-maps` (HTTP 200, MIT license, `6` stars, `1` fork, `1` commit; `src/kcmaps/{core,models,samplers,systems,training,evaluation,assets}`, `configs/`, `pyproject.toml` requiring `jax>=0.9.2,<0.10`, `flax>=0.12.6`, `optax>=0.2.8`, `openmm>=8.1`, `mdtraj>=1.10`, `pot>=0.9.5`, `huggingface_hub>=0.34`).
  - Key cited prior methods (Depth-1 -> Depth-2 triaged):
    - `arXiv:2601.22123` (*Learning Hamiltonian Flow Maps: Mean Flow Consistency for Large-Timestep Molecular Dynamics*, Ripken et al., v1 `2026-01-29` / v4 `2026-06-30`) — deterministic Hamiltonian flow map baseline + thermostat.
    - `arXiv:2606.11156` (*Itô maps for any-step SDEs*, Pan et al., `2026-06-09` / v2 `2026-11-02`) — pathwise Brownian-conditioned SDE maps.
    - `arXiv:2601.14430` (*Meta Flow Maps enable scalable reward alignment*, Potaptchik et al., `2026-01-20` / v2 `2026-06-18`) — Stochastic Flow Maps framework.
    - `arXiv:2510.25769` (Neural Stochastic Flows, Kiyohara et al., 2025), `arXiv:2512.21829` (Tilt Matching, Potaptchik et al., 2025), `arXiv:2502.18462` (Sequential Boltzmann Generators, Tan et al., 2025).
- **Depth-2 Links (discovered inside `github.com/majhas/kc-maps` README):**
  - `https://huggingface.co/majhas/kc-maps` (HTTP 200, MIT license): hosts trained `checkpoints/{al2,al4,al6}` (`config.yaml`, `params.msgpack`, `start_position.npy`), `data/reference/` (`33 µs` AL2, `33.5 µs` AL4, `32 µs` AL6 OpenMM 1 fs MD), `data/trajectories/` (1-GPU-hr L40S runs for KC-maps, HFM, MD), and `data/splits/`.

#### Stage A (Own Terms First)
- **Core Problem & Thesis:** Classical molecular dynamics (MD) integrates Langevin SDEs at ~`1 fs` timesteps (`10^-15 s`) while conformational transitions occur on `~10^-6 s`, forcing millions of sequential force evaluations. Existing learned MD surrogates require paired trajectory data from reference MD runs. **KC-Maps** learns the finite-time weak transition kernel $q_{s,t}(y \mid x; \theta)$ of an SDE from **unpaired initial configurations** $x \sim \pi(x)$ and instantaneous drift/diffusion coefficients $(v_t, g_t)$ alone, amortizing up to `100` sequential `1 fs` steps into a single normalizing-flow forward pass.
- **Formal Objects & Architecture:**
  - **SDE:** First-order $dX_t = v_t(X_t)dt + g_t dW_t$ (state-independent $g_t \in \mathbb{R}^{d\times d}$), and second-order underdamped Langevin over $(X_t, P_t)$ with $dX_t = M^{-1}P_t dt$, $dP_t = (v_t(X_t) - \gamma P_t)dt + g_t dW_t$, $g_t = \sqrt{2\gamma k_B T M}$, stationary Boltzmann $\pi$.
  - **Proposition 1 (Stroock & Varadhan Diffusion Identification):** Under continuity/local-Lipschitz/linear-growth conditions on $(v_s, g_s)$, a conditional density family $p_{s,t}(y \mid x)$ coincides a.e. with the SDE transition density iff it satisfies (a) the **infinitesimal boundary conditions** (Eqs. 7–9: zero-jump locality $\lim_{\tau\to 0}\tau^{-1}\int_{\|y-x\|>\epsilon} p_{s,s+\tau} dy = 0$, first moment $= v_s(x)$, second moment $= g_s g_s^\top$) and (b) the **Kolmogorov-Chapman (KC) equation** $p_{s,t}(y\mid x) = \int p_{r,t}(y\mid x') p_{s,r}(x'\mid x)\,dx'$ (Eq. 10).
  - **Time-Gated Conditional Normalizing Flow (Sec. 3.2 & Prop. 2):** Displacement parameterization $y = x + m(x,\tau) + \Psi(L(\tau)z; x, \theta)$ with $z\sim\mathcal{N}(0,I)$, composition $\Psi = \Psi_K \circ \dots \circ \Psi_1$ of affine coupling layers gated by $\kappa_n(\tau) = (\omega\tau)^n / (1 + (\omega\tau)^n)$:
    - First-order: $n_a > 1/2$, $n_b > 1$ (Prop. 2 uses Lemma 1 bound $\|\Psi(u)-u\| \le C(\tau^{n_a}\|u\| + \tau^{n_b})$ so correction moments vanish faster than $O(\tau)$). Used $(n_a,n_b)=(1,2)$ on LJ-13/LJ-55 ($\omega=40$).
    - Second-order peptides (App. B.3.3, C.1): $K=8$ alternating position/momentum coupling blocks (`384` ch / `6` heads / `768` SwiGLU + AdaLN-Zero, `46.58M` params) in a source-aligned $SO(3)$ frame $R=[e_1,e_2,e_3]$ (COM-free subspace), with midpoint force evaluation $X_{\mathrm{mid}} = X + \frac{1}{2}h(\tau)P$, capped duration $h(\tau)=\tau_0+\delta\tanh((\tau-\tau_0)/\delta)$ ($\tau_0=\delta=0.75\text{ fs}$), free-flight position shift scaling $\ell_i(\tau) = v_{\mathrm{th},i}\tau / \sqrt{1 + (v_{\mathrm{th},i}\tau/\ell_{\max})^2}$ ($\ell_{\max}=0.01\text{ nm}$), gate orders $(3,3)$ for position ($O(\tau^4)$ effective shift) and $(2,3)$ for momentum ($\omega=333\text{ ps}^{-1}$), plus an exact **angular-momentum transfer map** $T(P')_i = P'_i + M_i[(I_{t+\tau}^{-1}\Delta L)\times X_{t+\tau,i}]$ preserving source-frame $\Lambda = \sum_i X_{t,i}\times P'_i$.
  - **Training Objective (Alg. 1):** Forward KC-KL $\mathcal{L}_{\mathrm{KC}}(\theta) = -\mathbb{E}_{x'\sim q_{0,r}(\cdot|x;\eta),\, y\sim q_{r,\tau}(\cdot|x';\eta)}[\log q_{0,\tau}(y\mid x;\theta)]$ with $\eta=\mathrm{EMA}(\theta)$ (`0.995`), time split $r \sim T_{\min}/2 + (\tau - T_{\min})\mathrm{Beta}(2,2)$, mixture prior $0.25\,\mathtt{LogUniform} + 0.75\,\mathtt{Uniform}$, momentum temperature augmentation $\mathcal{N}(500\text{ K}, (150\text{ K})^2)$, plus optional Detailed-Balance loss $\mathcal{L}_{\mathrm{DB}} = D_{\mathrm{KL}}(q_{s,t}(y|x)\pi(x) \| q_{s,t}(Rx|Ry)\pi(y))$ ($\lambda: 0\to 0.2$ in last 15% of steps). Probability-flow residual $\mathcal{L}_{\mathrm{PF}}$ is also derived (Eq. 14) and shown inferior/unstable (`LJ-55` $\mathcal{E}\text{-}\mathcal{W}_2 = 140.37$ vs `1.19`).
  - **Inference Stabilization (Alg. 2, App. C.3):** `ForceCapFilter` (cap 7), `RedrawFilter` (retry up to `5`x, else halve $\tau$ down to `1 fs` if non-finite, $|\Delta H| > 40\,k_BT$, $K_{\mathrm{target}}<0.1$, or $\det T < 0.05$), and `MomentumCorrectionFilter` (orthogonal rigid/internal momentum decomposition + Bussi stochastic velocity-rescaling bath $K_{\mathrm{bath}}$ + $\Delta U + \Delta K_{\mathrm{rot}}$).
- **Empirical Claims & Metrics:**
  - **LJ-13 / LJ-55 (Table 2, with MH):** Trained from $T_S=1$ or $T_S=4$ source configs, beats ITM and PITA (`LJ-55` $\mathcal{E}\text{-}\mathcal{W}_2$: `1.19` at $T_S=1$, `1.51` at $T_S=4$ vs ITM `26.37`, MALA `3.40`).
  - **Alanine Peptides AL2 (`d=66`), AL4 (`d=126`), AL6 (`d=189`) in 1 GPU-hour on single L40S (Table 3, Fig. 2–4):** At $\tau=30\text{ fs}$ (AL2/AL6, 16 chains) and $\tau=40\text{ fs}$ (AL4, 8 chains), KC-maps achieves lowest `TICA-W2` (`0.08`, `0.48`, `0.60` vs MD `0.38`, `0.67`, `1.01` and HFM `0.13`, `0.52`, `0.95`), `~2.3x` aggregate ns/GPU-hr throughput over MD on AL6, discovers 3/4 AL6 TICA modes in 1 GPU-hr (MD misses 2), and reaches the 4th AL6 mode in 40-GPU-hr rollout despite training split missing it. Matches AL2 MFPT and mode autocorrelation across $\alpha,\beta,\mathrm{ppII}$ (slower on $\alpha_L$ with only `0.7%` train support vs `2.2%` reference).
- **Authors' Stated Limitations:** Depends on training-data support for rare states (e.g. $\alpha_L$ kinetics), per-molecule training without cross-system transfer/amortization, and MH acceptance collapses for large $\tau$ on AL4/AL6 (§E.3).

#### Stage B (Domain-Stripped Mathematical Primitives)
1. **Semigroup Functional Fixed-Point Operator:** Enforcing $K_{s,t} = K_{r,t} \circ K_{s,r}$ via forward-KL projection from an EMA two-step composition onto a single-step bijective pushforward, bypassing ground-truth trajectory rollouts by pairing semigroup self-consistency with hardwired infinitesimal Taylor jets (boundary moments $0,1,2$ as $\tau \to 0^+$).
2. **Rational Asymptotic Padé-Style Gate Conditioning:** $\kappa_n(\tau) = (\omega\tau)^n/(1+(\omega\tau)^n) \in [0,1)$ acts as a smooth $(n)$-th order Padé switch suppressing affine scale/shift flows near $\tau=0$ ($\|\Psi(u)-u\| \le C(\tau^{n_a}\|u\|+\tau^{n_b})$) while saturating to $1$ for $\omega\tau \gg 1$, coupled with a bounded hyperbolic duration cap $h(\tau)$ and ballistic saturator $\ell_i(\tau)$.
3. **Exact Symplectic/Geometric Quotient + Rigid-Rotor Jacobian Map:** Eliminating $SE(3)$ translational/rotational gauge freedom via COM-subspace projection + local Gram-Schmidt triad $R=[e_1,e_2,e_3]$, then enforcing exact angular-momentum transport $T(P')$ across changing inertia tensors $I_{t+\tau}$ via mixed inertia matrix $I_{\mathrm{mix}}(X_t, X_{t+\tau})$ with analytic Jacobian $\log|\det I_{\mathrm{mix}}| - \log|\det I_{t+\tau}|$ and mass-weighted orthogonal splitting $T_X M \cong \mathfrak{so}(3) \oplus \mathfrak{so}(3)^\perp$.
4. **Generalized Eigenvalue Slow-Coordinate Projection & Optimal Transport:** $W_2$ exact OT distances on scalar energy, periodic torus $\mathbb{T}^D$ dihedrals, and Koopman-reweighted TICA generalized eigenproblem $\widehat{C}_{0\ell}w = \lambda \widehat{C}_{00} w$.

#### Adversarial & Steelman Hooks (Laws 2–3)
- **Sharpest Gap / Unadjusted Inference Bias:** In Appendix D.4 & E.3, pure Metropolis-Hastings acceptance *"considerably drop[s] and [is] practically unusable"* for AL4/AL6 at large $\tau$, so Table 3 & Fig. 2–4 do **not** run MH; instead they run `Algorithm 2` (`ForceCapFilter` + `RedrawFilter` rejecting $|\Delta H|>40$, $K_{\mathrm{target}}<0.1$, $\det T < 0.05$ with step halving + `MomentumCorrectionFilter`). Without an MH acceptance ratio correcting for proposal asymmetry of `RedrawFilter` and momentum rescaling, `Algorithm 2` breaks Proposition 1's exact kernel and Eq. 20's detailed balance!
- **Metric Asymmetry & Compute Fairness:** On AL4 (`d=126`, Table 3), KC-maps (`46.58M` params) actually performs *worse* than both MD and `9.09M`-param HFM on $\mathcal{E}\text{-}\mathcal{W}_2$ (`0.46` vs `0.25` / `0.21`) and $\mathcal{T}\text{-}\mathcal{W}_2$ (`1.08` vs `0.58` / `0.74`), winning only on `TICA-W2` and mode-discovery speed. And "trajectory-free" training still uses `240k–800k` uncorrelated equilibrium configurations extracted from `1–7 µs` reference MD trajectories!
- **Steelman / Formal Hook:** Prove exact algebraic invariants of $T(P')$, $\det I_{\mathrm{mix}}$, and `Eqs. 130-133` kinetic-energy orthogonality in Pure-`Init` Lean `4.36.0`, and test whether **Palindromic Strang-BCH** symmetric composition (`q_{s,r} \circ q_{r,t}`) reduces $\tau^3$ bias without needing unadjusted `RedrawFilter` rejection.

---

### Portal 2: `https://arxiv.org/html/2611.11862v1` — *Are UFOs Real? Introducing Unified Factored Organizers*

#### Metadata & Outbound Link DAG (Depth 1 -> Depth 2, Cycle-Safe)
- **Citation:** Thomas X. Sheppard, Alon Albalak, Joel Lehman, Kenneth O. Stanley (Lila Sciences, `tsheppard@lila.ai`). Submitted `2026-11-09` (`arXiv:2611.11862v1 [cs.LG]`).
- **Depth-1 Links:**
  - `https://github.com/fl97inc/are-ufos-real` (HTTP 200, Apache-2.0, `13` stars, `1` fork, `1` commit; `ufo/{config,data,intercomponent_ufo,intracomponent_ufo,matrix,model,reproduce,results,selectivity,training}.py`, `reference_results.csv` for all `144` grokking runs on H100 80GB / CUDA 13.0 / PyTorch 2.13.0, `numpy==2.5.1`).
  - `https://arxiv.org/abs/2505.11581` (*Questioning Representational Optimism in Deep Learning: The Fractured Entangled Representation Hypothesis*, Kumar, Clune, Lehman, Stanley, v1 May 2025 / v2 Oct 2026) — establishes UFR vs FER on Picbreeder CPPNs.
  - `https://arxiv.org/abs/2611.11020` (*Unified Factored Representations Resist Catastrophic Forgetting*, Lehman & Stanley, Nov 2026) — companion proof that UFR resists continual-learning forgetting.
  - Cited NEAT repo: `https://github.com/SilvanCodes/set-neat` (HTTP 200, MIT, 51 commits, Rust/Python NEAT adaptation).
  - Key prior regularization/grokking refs: Bhalodia et al. (2019), Sanyal et al. (2020), Kazanskii (2026, PCA/subspace grokking), Lee et al. (2024, Grokfast), Lai & Heimersheim (2025, co-trained SAEs), Power et al. (2022), Nanda et al. (2023).

#### Stage A (Own Terms First)
- **Core Problem & Thesis:** Challenging "representational optimism" (the assumption that low task loss implies clean internal representations), Kumar et al. (2025) showed SGD networks learn **fractured entangled representations (FER)** while open-endedly evolved Picbreeder CPPNs learn **unified factored representations (UFR)** with symmetric, compressible activation maps. **UFOs (Unified Factored Organizers)** induce UFR directly inside gradient descent by co-training an auxiliary non-linear autoencoder $g_\phi$ with a tiny bottleneck (`d=2` or `4`) to compress the normalized internal representations of primary network $f_\theta$, turning compressibility into a differentiable soft auxiliary loss.
- **Formal Objects & Algorithm (Alg. 1, Sec. 3):**
  - Given activation/attention matrix $R_\theta^{(\ell)}(\mathcal{B}) \in \mathbb{R}^{n \times c}$ over batch $\mathcal{B}$ ($n=|\mathcal{B}|$), each column $j$ is $z$-score normalized $(R_{\cdot j} - \mu_j)/\max(\sigma_j, 10^{-6})$ so $f_\theta$ cannot shrink activation norms to cheat reconstruction.
  - **Two dual views:**
    1. **Intracomponent** ($r_{k,\mathrm{intra}}$, columns): one component (hidden node or attention edge) across all inputs in $\mathcal{B}$ (in grokking, fixed `9,312`-slot table $h(x,y) = 96x+(y-1)$ with non-batch slots zero-filled and masked out of MSE!).
    2. **Intercomponent** ($r_{k,\mathrm{inter}}$, rows): all components in layer $\ell$ for a single input $x_i$ (`512`-dim MLP activations at `=` token, or `20`-dim concatenated `=`-query attention row across 4 heads $\times$ 5 causal positions).
  - **Two-update loop per step $t$:**
    1. Primary update on $\theta$ with $\phi$ frozen: $\mathcal{L}_{\mathrm{composite}} = \mathcal{L}_{\mathrm{task}}(\theta;\mathcal{B}) + \lambda(t)\,\mathcal{L}_{\mathrm{aux}}(\theta,\phi;\mathcal{B})$, where $\mathcal{L}_{\mathrm{aux}}$ is MSE over $\widehat{r}_k = g_\phi([m_k; r_k])$ (with layer/activation-type metadata $m_k$) and $\lambda(t)$ warms up linearly (`0 -> \lambda_{set}`).
    2. **Selective UFO update** on $\phi$ with stop-gradient on $r_k$: compute binary mask $M_{k,t}$ selecting only the $n_{\mathrm{sel}} = s(t)\cdot n$ entries/examples with **lowest** reconstruction error, minimizing $\mathcal{L}_{\mathrm{select}}$ (Eq. 3). Motivation: prevent $g_\phi$ from accommodating irregular memorized activations ("chasing" $f_\theta$); instead force irregular representations to conform to the manifold already captured by $g_\phi$.
- **Empirical Claims & Metrics:**
  - **Picbreeder Butterfly (`256×256` full-batch image regression, 50k Adam steps):** Both intracomponent (`2`-dim bottleneck, $\lambda_{\mathrm{set}}=0.1$, $s=0.25$) and intercomponent (`4`-dim bottleneck, $\lambda_{\mathrm{set}}=0.3$, $s:1\to 0.1$) UFOs yield visually symmetric, regular hidden-node maps unlike FER SGD baselines, at the cost of slight body underfitting and seed/hyperparameter sensitivity (App. B Fig. 16).
  - **Grokking Division mod `97` (`9,312` problems, 50/50 train/val split, 2-layer decoder-only transformer `d=128`, `d_ff=512`, `4` heads, ReLU, LayerNorm, `batch=512`, `lr=1e-3`, `8` seeds, Table 1 & 2):**
    - **With `WD=0.03` (150k-step cap, baseline median `98k`):**
      - Selective Intracomponent Attention ($\lambda=3$): `8k` median (`8/8` grok, **`12.25×` speedup**).
      - Selective Intercomponent Attention ($\lambda=5$): `13k` median (`8/8`, **`7.54×`**).
      - Selective Intercomponent MLP ($\lambda=1$): `31k` (`8/8`, **`3.16×`**); Selective Intracomponent MLP ($\lambda=1$): `48k` (`7/8`, **`2.04×`**).
      - Controls: Fixed random intercomponent Attention (`33k`, `2.97×`) & MLP (`41k`, `2.39×`); Non-selective (`s=1`) Attention (`38k` intra / `41k` inter) & MLP (`79k` intra / `59k` inter).
    - **Without weight decay (4M-step cap, unregularized baseline `1.255M` median):**
      - Selective Intracomponent Attention: `11k` median (`6/8` grok, **`114.09×` speedup**; combined with WD vs unregularized = `~157×`).
      - Selective Intercomponent Attention: `16k` median (`8/8`, **`78.44×`**).
      - Selective Intercomponent MLP: `66k` median (`8/8`, **`19.02×`**).
      - **Failure mode:** Selective Intracomponent MLP without WD grokked on only **`1/8` seeds** (`68k*`).
- **Authors' Stated Limitations:** Compute overhead of co-training $g_\phi$; intracomponent UFOs require a fixed slot per input in the entire domain (`9,312`), making them unscalable to open domains and sparse in minibatches; only fixed-length sequences with consistent token roles (`=`) were tested.

#### Stage B (Domain-Stripped Mathematical Primitives)
1. **Minibatch-Normalized Rank/Manifold Regularization via Dual Tensor Transpositions:** Treating $R \in \mathbb{R}^{n\times c}$ under column standardization (zero mean, unit variance) and applying a low-dimensional nonlinear projection bottleneck ($d_{\mathrm{bot}} \in \{2,4\}$) either across batch-samples (columns = functional regularity over input coordinates) or across feature-width (rows = low-dimensional curved manifold intrinsic dimension).
2. **Asymmetric Quantile-Filtered Co-Optimization (Stop-Gradient Selective Bilevel Minimization):** Alternating updates where the regularizer $g_\phi$ trains *only* on the bottom-$s(t)$ quantile of residuals (inlier regular manifold), while $f_\theta$ receives gradient pressure across *all* samples (pulling outlier/memorized points onto the inlier manifold).
3. **Phase-Transition Acceleration via Soft Spectral/Topological Compression:** Accelerating the delayed generalization transition on $\mathbb{Z}_p$ modular division (where Nanda et al. show the generalizing circuit lives on low-dimensional Fourier representations) from $O(10^6)$ steps to $O(10^4)$ steps without weight decay.

#### Adversarial & Steelman Hooks (Laws 2–3)
- **Sharpest Gap / Selective-Mask Bypass & Toy-Domain Confounder:**
  1. Look at `Table 1`: **Even a `Fixed` random-init 2-layer autoencoder (`0` updates!)** in the intercomponent regime achieves `2.97×` (Attention) and `2.39×` (MLP) speedup (`8/8` grok)! That proves a large fraction of the intercomponent effect comes simply from a fixed low-dimensional ($d=2$) bottleneck constraint on standardized activations/attention, yet the paper never tests a simple analytical **PCA/SVD rank-$2$ penalty** or `EpiJEPA` (`log2 det(I + \eta Z^T Z)`) or **Muon/orthogonalized optimizer** as a zero-overhead ablation!
  2. Look at `App. C` (`line 869`): UFO regularizes *only* the `=`-query row and `=`-token MLP activations; earlier tokens (`<|eos|>, x, /, y`) in Layer 1 are unregularized, and `90%` of samples are dropped from UFO updates when $s(t)=0.10$. Furthermore, modular arithmetic $\mathbb{Z}_{97}$ admits exact 2D trigonometric/Fourier factorization—a `2-dim` bottleneck matches its exact minimal intrinsic dimension (`2`), which may collapse higher-rank multi-task LLM reasoning if applied naively!
  3. **Intracomponent indexing leakage:** Indexing a `9,312`-vector over the *entire* finite problem domain (with val slots zero-filled) is non-transferable and drops to `1/8` (MLP) and `6/8` (Attn) reliability without weight decay.
- **Steelman / Exact-Operator Hook:** Connect directly to **`Track S229` (`the-puzzler/ANNA` + `EpiJEPA`)** and **`studies/transformer_gauge_group`**: contrast UFO's *extrinsic* compression bottleneck (which risks rank-1 collapse if $\lambda$ is too large, as in Fig. 16 underfitting) against `EpiJEPA`'s `log2 det` spectral anti-collapse + `GaugeGroup` quotienting ($GL(d_h) / SO(2)^{d_h/2}$).

---

### Portal 3: `https://www.lila.ai/news/a-new-synthesis-for-the-field-of-open-endedness` — *A new synthesis for the field of open-endedness*

#### Metadata & Outbound Link DAG (Depth 1 -> Depth 2, Cycle-Safe)
- **Citation:** Kenneth Stanley (SVP, Open-endedness), Joel Lehman, Alon Albalak, David D'Ambrosio, Sebastian Gabriel, Thomas Sheppard, Joel Simon (`2026-11-10`, Lila Sciences blog / release manifesto).
- **Depth-1 Outbound Links (all triaged HTTP 200):**
  - **Four released Lila papers (Nov 2026):**
    1. `https://arxiv.org/abs/2611.11740` — *Creative Priming: Decoupling Process from Product to Escape the Creative Paradox* (Albalak, Gabriel, D'Ambrosio, Lehman, Stanley, `2026-11-09`): GRPO RL trains a priming model to emit prompt-specific primers that guide a response model toward novel/diverse/high-quality outputs without training on past creative examples.
    2. `https://arxiv.org/abs/2611.11725` — *The Value of Not Knowing: How Fresh Eyes through Naive LLMs Fuel Creativity* (D'Ambrosio, Albalak, Lehman, Stanley, `2026-11-09`): intentional data deprivation / forgetting in `1B` and `7B` models produces out-of-distribution "naive" seed ideas (e.g., "tongue stone"), refined by a stronger "mentor" model.
    3. `https://arxiv.org/abs/2611.11862` — *Are UFOs Real? Introducing Unified Factored Organizers* (Portal 2 above) -> `https://github.com/fl97inc/are-ufos-real`.
    4. `https://arxiv.org/abs/2611.11020` — *Unified Factored Representations Resist Catastrophic Forgetting* (Lehman & Stanley, `2026-11-07`): shows hand-built and Picbreeder UFR networks resist forgetting under fine-tuning on UFR-compatible variations, and distilling UFR transfers this resistance.
  - **External Discovery / Open-Endedness Loops & Benchmarks:**
    - `https://github.com/karpathy/autoresearch` (HTTP 200, MIT, `101.0k` stars, `13.8k` forks): single-GPU `nanochat` `train.py` agent loop with 5-minute fixed budget and `val_bpb` metric steered by `program.md`.
    - `https://github.com/algorithmicsuperintelligence/openevolve` (HTTP 200, Apache-2.0, `7,600+` stars): open-source `AlphaEvolve` implementing LLM-driven mutation + **MAP-Elites** island populations (showcases Metal kernels, SOTA `n=26` circle packing, Rust adaptive sort, Zarankiewicz bounds).
    - `https://arxiv.org/abs/2605.14831` (*Interestingness as an Inductive Heuristic for Future Compression Progress*, Vincent Herrmann & Jürgen Schmidhuber, `2026-05-14`): formalizes interestingness via Kolmogorov complexity & Algorithmic vs Length vs Speed priors; proves expected future discovery decays exponentially with time since last breakthrough and Algorithmic Prior gives a quadratic discovery advantage over Length Prior.
    - `https://oe-science-lab.pages.dev/` (HTTP 200, SvelteKit SPA): interactive branchable discovery-tree demo (creative coding + **circle packing**).
    - Cited milestones: Kumar et al. (`2505.11581`), AlphaEvolve (`2506.13131`), Grokking (`2201.02177`), MAP-Elites (`1504.04909`), Picbreeder (`evco_a_00030`), Hughes et al. (ICML 2024), Sakana AI Scientist (`Nature 651`, 2026), Google Co-Scientist (`Nature`, 2026), SkyDiscover (ACM CAIS 2026).

#### Stage A (Own Terms First)
- **Core Thesis:** Scaling and objective benchmark optimization ("bitter lesson" / test-score optimization) do not automatically produce genuine scientific creativity or continual open-ended discovery. Today's LLM open-endedness largely acts as an outer wrapper around frozen frontier models. Lila proposes a **four-component synthesis** where all four pieces interact:
  1. **Generating Ideas (Escaping Knowledge & Output Anchoring):** *Creative Priming* (`2611.11740`) uses RL (GRPO) on process-level primers rather than product imitation to escape the "creative paradox"; *Naive LLMs* (`2611.11725`) deliberately unlearn target-domain dogma to generate out-of-distribution seeds refined by a mentor model.
  2. **Judging Ideas (Prospective Interestingness):** Because experiments are expensive, labs need pre-execution filters for "interestingness" and "conviction" before testing—explicitly citing Herrmann & Schmidhuber (`2605.14831`), while warning against naive off-the-shelf LLM-as-a-judge.
  3. **Representations Suitable for Creativity & Continual Learning:** Eliminating FER via UFOs (`2611.11862`, `>12x` grokking speedup) so representations compress via shared regularities (starling-flock analogy) and naturally resist catastrophic forgetting (`2611.11020`) when learning within the network's representational affordances.
  4. **The Full Scientific Discovery Loop ("Wheel of Science"):** Branchable **living discovery tree** where each node is a multi-agent swarm writing code, running experiments, and evolving a **shareable world model**. Highlighted empirical claim: in **circle packing**, branching from a run that matched the `26`-circle record reached the best-known `28`-circle record in **only `22` evaluations**, and reached the `32`-circle record a few branches later—demonstrating world-model transfer across related optimization problems, grounded via Lila's physical "AI Science Factories" (AISFs).

#### Stage B (Domain-Stripped Mathematical Primitives)
1. **Bilevel Process-vs-Product Policy Optimization:** Factoring $\pi(y\mid x) = \int \pi_{\mathrm{resp}}(y\mid x,p)\pi_{\mathrm{primer}}(p\mid x)\,dp$ and optimizing $\pi_{\mathrm{primer}}$ via GRPO on diversity/novelty/quality rewards over induced response distributions (avoiding mode-collapse onto training outputs).
2. **Controlled Knowledge-Masking + Mentor Projection:** Deliberate subspace/concept unlearning ($M_{\mathrm{forgetting}}$) to sample high-variance out-of-manifold proposals, composed with an admissible feasibility/refinement projection operator $\Pi_{\mathrm{mentor}}$.
3. **Algorithmic-Probability Compression-Progress Heuristic:** Ordering open-ended search branches by predicted Kolmogorov complexity reduction $\Delta C(t)$ under Solomonoff/Algorithmic vs Length priors (`2605.14831`).
4. **Branchable Quality-Diversity (MAP-Elites) Tree with Persistent World-Model State Transfer:** Tree-structured archive $\mathcal{T} = \{(s_v, w_v, \mathcal{A}_v)\}$ carrying learned surrogate/heuristic state $w_v$ across cross-problem morphisms ($n=26 \mapsto 28 \mapsto 32$ geometric sphere/circle packing).

#### Adversarial & Steelman Hooks (Laws 2–3)
- **Missing Open Artifacts & Unabated Baselines on Circle Packing:** Unlike `2611.11862` (`are-ufos-real`), the `22`-evaluation circle-packing branch claim (`26 -> 28 -> 32`) on `oe-science-lab.pages.dev` lacks an open source repo/trace log, and omits the critical null control: how many evaluations does simple coordinate perturbation / L-BFGS / warm-started Voronoi packing from the $n=26$ configuration take without an LLM world model?
- **Goodhart & Conviction Trap:** Asking models to exhibit "conviction" and filter by compression-progress heuristics (`2605.14831`) without a **fail-closed formal/physical oracle** (like Lean 4 or exact rational bounds) risks self-reinforcing confirmation bias—rewarding persuasive compression illusions rather than true invariants.
- **Steelman Hook:** Coupling Lila's `world-model branching` + `Creative Priming` directly to Aletheia's `exact_operator` / `epistemic_rag.sqlite` + `Lean 4.36.0` + `R5` mutation harness solves *both* sides: Lila supplies divergent hypothesis generation (`2611.11740`, `2611.11725`) and UFR representation regularity (`2611.11862`), while Aletheia supplies the fail-closed verification & anti-smuggle gate!

---

## 3. Turn-0 Full-Portfolio Interposition (`portal_ingest_interpose.py`, SOP-19)

Command executed:
```bash
python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "ext-portals-papers" --text "<domain-stripped primitives>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/EXT_INTERPOSE_PAPERS.json
```

### 7-Pillar Matrix Summary (`7/7` Pillars Hit)
1. **Optimization & Quantization (`score: 5`):** `convex_covering_packing` (`packing`), `discrete_sign_pruning_mask` (`masking`), `zeroth_order_evolution_perturbation` (`fine-tuning`, `perturbation`), `bayesian_surrogate_tree_mcmc` (`metropolis-hastings`) -> Archive: `track-s77`, `track-s31`, `track-s67`, `track-s175d` (`SiliQuant` / `Weft` / `LoRA-ES`).
2. **Verification, Governance & Swarm Efficiency (`score: 5`):** `eval_governance_efficiency` (`mutation`), `reward_hacking_robustness_stability` (`grpo`, `kl divergence`, `reinforcement learning`, `z-score`) -> Archive: `track-s160`, `track-s168`, `track-s201`, `track-s147`.
3. **Architecture & Silicon (`score: 4`):** `fast_transform_fourier_hadamard` (`fourier`, `kernel`), `recurrent_loop_state_transport` (`fixed-point`, `loops`) -> Archive: `track-s164` (`FWHT_256`/`Monarch-3`), `track-s126` (`HoloEmit` `sm_86`/`AVX-512`), `track-s189` (`SiliSphere`), `track-s156b`.
4. **Pure Math & Formal Proofs (`score: 2`):** `spectral_inertia_duality` (`inertia`), `asymptotic_complexity_constructivity` (`polynomial time`) -> Archive: `track-s204` (`quotient-lp-bounds` Farkas), `track-s21h`/`s21d` (`point-charges` Krawczyk/Bareiss), `track-s105` (Dual Chow Matroid).
5. **Biological & Connectome Systems (`score: 1`):** `evolutionary_population_plasticity` (`reinforcement learning`) -> Archive: `track-s102`, `track-s162`, `portal:P106`, `portal:P312`.
6. **Historical & Foundational Corpora (`score: 1`):** `classical_exact_operators` (`rotational`) -> Archive: `track-s164`, `track-s138`, `repo:Foundation-0/bayt-al-hikma`, `portal:P193`.
7. **Physical & Manufacturing Systems (`score: 1`):** `stochastic_diffusion_landscape_control` (`langevin`) -> Archive: `track-s21h`, `track-s21d`, `track-s20a`, `track-s37`.

### Direct `epistemic_rag_graph.py` Exact-Operator Hits (`8/8` `EXACT_OPERATOR_VERIFIED`)
Extracted Law-5 exact operators (`rag_raw_final.json`): `palindromic_strang_bch`, `logfree_power_bracket`, `banach_cubic_contraction`, `spherical_harmonic_gegenbauer`, `procedural_boundary_seed`, `formal_statement_fidelity` (plus obstruction `orthogonal_shrinkage`).

| Rank | Node ID | Gate Status | RRF (`q`) | PPR (`q`) | Exact Operators / Collision Summary |
|---|---|---|---|---|---|
| 1 | `track:track-s138-heritage-fractals-interposition` | `EXACT_OPERATOR_VERIFIED` | `4/29` | `5793/500000` | `banach_cubic_contraction`, `formal_statement_fidelity`, `logfree_power_bracket`, `palindromic_strang_bch`, `procedural_boundary_seed` |
| 2 | `repo:Foundation-0/cave-expedition` | `EXACT_OPERATOR_VERIFIED` | `2/15` | `2333/250000` | `banach_cubic_contraction`, `formal_statement_fidelity`, `logfree_power_bracket`, `procedural_boundary_seed`, `spherical_harmonic_gegenbauer` |
| 3 | `track:track-s149-cave-expedition-historical-theorems` | `EXACT_OPERATOR_VERIFIED` | `4/33` | `3619/500000` | `formal_statement_fidelity`, `logfree_power_bracket`, `procedural_boundary_seed`, `spherical_harmonic_gegenbauer` |
| 4 | `track:track-s133-fns-adaptive-su2-transport` | `EXACT_OPERATOR_VERIFIED` | `417/3515` | `829/125000` | Adaptive search + procedural `SU(2)` Cayley transport (`banach_cubic_contraction`, `spherical_harmonic_gegenbauer`, `formal_statement_fidelity`) |
| 5 | `track:track-s147-continuum-universal-invariants` | `EXACT_OPERATOR_VERIFIED` | `2/17` | `7231/1000000` | Universal cross-civilizational invariants (`palindromic_strang_bch`, `banach_cubic_contraction`, `procedural_boundary_seed`) |
| 6 | `repo:Moissanite-Labs/holosphere` | `EXACT_OPERATOR_VERIFIED` | `4/39` | `6447/1000000` | `palindromic_strang_bch`, `formal_statement_fidelity` |
| 7 | `repo:Foundation-0/fractals` | `EXACT_OPERATOR_VERIFIED` | `2/21` | `1469/250000` | `banach_cubic_contraction`, `logfree_power_bracket`, `procedural_boundary_seed` |
| 8 | `track:track-s120-cross-spine-bridge11-12` | `EXACT_OPERATOR_VERIFIED` | `2/23` | `5153/1000000` | Exact $\mathbb{Z}/\mathbb{Q}/\mathbb{Q}(\sqrt{5})$ cross-spine operator bridges |

*(Additional high-signal local nodes surfaced via keyword/candidate inspection: `track:track-s229-anna-epijepa-gpu` on `EpiJEPA` $\log_2\det(I + \eta(d/n)Z^\top Z)$ rank-1 collapse cure & grokking; `portal:P310` on `whitecircle/halo` + `Sinkhorn-mHC` + `mxfp4/nvfp4`; `track:track-s34-mdl-rosen-similarity-obstruction` on Pure-$\mathbb{Z}/\mathbb{Q}$ Two-Part MDL; `op:lattice_sphere_packing` / `track:track-s21a-conformal-coxeter-shells`.)*

---

## 4. Top Cross-Pollination & Breakthrough Test Ideas

1. **Lean `4.36.0` Pure-`Init` Formalization of KC-Maps Conservation & Gate Bounds (`Foundation-0` / `holoemit_ir_lift`):**
   - Formalize KC-Maps' exact finite-dimensional algebraic invariants without Mathlib or `Classical.choice`: (i) rigid-rotation angular-momentum map $T(P')$ preserving $\sum_i X_{t+\tau,i}\times T(P')_i = \Lambda$ (`Eq. 122`) and determinant factorization $\det T = \det I_{\mathrm{mix}}(X_t,X_{t+\tau}) / \det I_{t+\tau}$ (`Eq. 124`), (ii) mass-weighted orthogonal decomposition $K^{\mathrm{tot}} = K_{\mathrm{rot}} + K^{\mathrm{int}}$ (`Eqs. 131–133`), and (iii) exact-$\mathbb{Q}$ polynomial time-gate bounds $\kappa_n(\tau) \le (\omega\tau)^n$ for Prop. 2 (`Lemma 1`).
2. **Gauge-Invariant UFOs vs `EpiJEPA` on `HALO` & Big-Chip (`nebius_b300_70b` / `transformer_gauge_group` / `Track S229`):**
   - In `studies/transformer_gauge_group`, non-uniform QK-Norm destroys $SO(2)^{d_h/2}$ rotational gauge while leaving $GL(d_h)$ (`V->O`) and `Diag*(d)` intact; in `Track S229`, `EpiJEPA` fights rank-1 collapse with $\log_2\det(I+\eta(d/n)Z^\top Z)$. Test **Gauge-Quotient UFOs** (bottleneck regularizer applied *after* normalizing by $\mathcal{G}_{\mathrm{free}}$) + `EpiJEPA` rank floor against vanilla UFOs and fixed random bottlenecks on modular arithmetic AND `HALO` (`whitecircle/halo`, `mxfp4`/`nvfp4`, Sinkhorn-`mHC`) to see whether UFR compression eliminates `bf16`/`fp4` quantization outliers (`nebius_b300_70b` `nemotron_3p5` fold drift) without rank collapse!
3. **UFR Regularization for Bounded-Edit / Nullspace Continual Learning (`Moissanite-Labs/weft` / `baseten_recursive_loom`):**
   - `arXiv:2611.11020` + `2611.11862` claim UFR networks naturally resist catastrophic forgetting. Test whether UFO-regularized representations reduce collateral drift under `BetaEdit` nullspace patching (`baseten_recursive_loom`) and decrease `Weft16` rollback rates (`Moissanite-Labs/weft`) on `Qwen` `LoRA-ES` (`track-s175d`).
4. **Palindromic Strang-BCH & Metropolis-Exact KC-Maps (`Moissanite-Labs/holosphere` / `brev_blackwell_ptx`):**
   - Replace KC-Maps' unadjusted `Algorithm 2` `RedrawFilter` with a **Strang-BCH palindromic symmetric composition** (`op:palindromic_strang_bch`) + `HoloSphere` rational Cayley $SO(3)$ frames (`op:cayley_su2_unitary`), and benchmark whether symmetric composition restores usable Metropolis-Hastings acceptance rates on `AL4`/`AL6` at $\tau=30\text{ fs}$ while compiling to zero-spill Blackwell/Ampere PTX (`holoemit` / `brev_blackwell_ptx`).
5. **Certified Open-Ended World-Model Branching (`Lila OE` $\times$ `Foundation-0/incentre-lattices` $\times$ `point-charges` $\times$ `Track S34`):**
   - Couple Lila's **Creative Priming (`2611.11740`) + OpenEvolve MAP-Elites branching** (used for $n=26 \to 28 \to 32$ circle packing) with `Track S34`'s exact-$\mathbb{Q}$ Two-Part MDL (replacing ungrounded compression-progress heuristics from `2605.14831`) and `point-charges` / `quotient-lp-bounds` Krawczyk + Bareiss Sylvester-inertia + Farkas certificates—yielding an open-ended discovery loop where every surviving branch carries a machine-checked certificate!
