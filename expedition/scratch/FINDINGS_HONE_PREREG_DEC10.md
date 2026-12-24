# FINDINGS — `Moissanite-Labs/hone` Pre-Registration (`H1–H23` to Physical Bedrock), 103-Theorem Zero-Axiom Lean 4.36.0 Core & L3–L6 Pages Strata (`LPI-21`)

- **Date (UTC):** `2026-12-11`
- **Living PI Thread:** `LPI-21` (**PRIORITY ONE** — `EXP-LPI21-HONE-ITERATIVE-REFINEMENT-ENGINE`, Rank `#1`, `EV/cost = 60/1`)
- **Public Repo:** `https://github.com/Moissanite-Labs/hone` (bootstrap `main@03b82c5`, code-scanning `not-configured`, rulesets `[]`)
- **PR #2 (Pre-Registration + Architecture + Roadmap + Lean Core):** `https://github.com/Moissanite-Labs/hone/pull/2` (`feat/preregistration-and-formal-core@53095871d30793f97aaec7ec621108a1dff2be9c`, **CI `1/1 GREEN` in `18s`**)
- **PR #1 (GitHub Pages Convergence Story — Strata L1–L6):** `https://github.com/Moissanite-Labs/hone/pull/1` (`feat/github-pages-convergence-story@a933034ad8ca0cb60b913efd0dcd076a5fa84e7c`, static Pages branch: `node --check PASS`, HTML/anchor/hygiene `PASS`, `aletheia audit-check PASS`)
- **Breakthrough Tracker Issue:** `https://github.com/Moissanite-Labs/hone/issues/3` (updated with Addendum A `H1–H23`, 4 Bedrock Walls, Layer-6 Stop Sign, `103/103` Lean theorems, and both SHA-256 seals)
- **Compliance:** `H4`-clean (`0` Claude anywhere), `K-06`-clean (`LEAN_NUM_THREADS=1`, `0` local GPU/PyTorch loads, `0` `chabi/` or `.env` reads), `SOP-24` (`apros` prose across all public files, PRs, and Issue #3), `aletheia audit-check`:
  - PR #2 (`--safety-scan --include-host-hygiene --lean-audit --allow-project-import HoneCore`): **`PASS`** (`19` files, `9` Lean files, `0` leaks, `0` host paths, `0` Lean/safety findings, `WEIGHTS=0`, `0` internal IDs).
  - PR #1 (`--safety-scan --include-host-hygiene`): **`PASS`** (`9` files, `0` leaks, `0` host paths, `0` safety findings, `0` internal IDs).

---

## 1. Exact Artifact SHA-256 Manifest

| File | SHA-256 | Notes |
| :--- | :--- | :--- |
| `Moissanite-Labs/hone:docs/PREREGISTRATION.md` (Base `H1–H14`) | `9c006412158d58d0b05be96062cd007c85626c25ac2d5c96cd1e267e650d4c41` | Preserved verbatim (§1–§7) |
| `Moissanite-Labs/hone:docs/PREREGISTRATION.md` (**Addendum A `H1–H23`**) | **`5d2dd1b886daf349f674a689e7c87aea8af093605dce8e85440a7a7a5c66fee7`** | Sealed PR #2 `@5309587` |
| `Moissanite-Labs/hone:README.md` | `56e3a4c5cb399b922c050b831b01005b0eba3ef30336dc4f5b702d5430b47cc9` | PR #2 `@5309587` |
| `Moissanite-Labs/hone:docs/ARCHITECTURE.md` | `221582115757b51b100317250b182a9e58446dce09febcd43be02bc427a67fae` | PR #2 `@5309587` |
| `Moissanite-Labs/hone:docs/COMPUTE_ROADMAP.md` | `4c5b6d05740847b8bf08cff72595c0cd1801d27e708174589e4ed00a1883aa9d` | PR #2 `@5309587` |
| `Moissanite-Labs/hone:.github/workflows/ci.yml` | `7d818dfe913bd6a24d9aa1f993794311f3da6bd982fc46fba124888994dcdcff` | Asserts `103/103` |
| `Moissanite-Labs/hone:site/index.html` (PR #1) | `7d49b5dd4132452aced07f1d27dcc6a35b642efd59057afcb854744f0272cd03` | PR #1 `@a933034` (`L1–L6`) |
| `Moissanite-Labs/hone:site/assets/site.css` (PR #1) | `aadfb51616afca60d5122ac2ff91feb5ee906e5f04c1f681f61f7902425987e7` | PR #1 `@a933034` |
| `Moissanite-Labs/hone:site/assets/site.js` (PR #1) | `44e6d48b7f91226438c36a1d10af3def3f0648705129ce88aa694ae729d905dc` | PR #1 `@a933034` |
| `expedition/scratch/hone_interpose_dec10.json` | `6a783a7e2b581699d2e58720125889ef5eb8cb68adf3c17633e37e296459d253` | Turn-0 `SOP-19` interposition |

---

## 2. Core Claim, Verbatim Equations & Falsifiers (`H1–H23` + 4 Bedrock Walls + Layer-6 Stop)

- **Core Claim (Pre-registered, `N0`/`N1` anchors -> `N2` candidate post-Scale-1/2):** Compact local-device intelligence is memory-bandwidth and gauge-redundancy bound; an SRAM-resident, gauge-canonical, contractive quotient-manifold refinement engine (`H1–H7` Layer-1 core + `H8–H14` Layer-2 asymptotic operator layer + `H15–H23` Layers 3–5 deep horizon to physical bedrock, halting at Layer 6 with `0` buildable primitives) will beat iso-parameter and iso-FLOP dense RMSNorm/RoPE/SwiGLU/GQA Transformers on held-out accuracy per active byte and per joule.
- **Verbatim Core Equations (Layers 1–2 `H1–H14`):**
  - `H2` Gauge + `0-bpw` RoPE Split: $\hat{w}_i = w_i / (\|w_i\|_2 + \varepsilon) \in S^{d-1}$; $R_t(W_k h_t + b_k) = R_t(W_k h_t) + R_t(b_k)$.
  - `H3` Contractive Halting: $x_{k+1} = T_\theta(x_k, c)$, halt at $\|x_k - x_{k-1}\|_2 / (\|x_{k-1}\|_2 + \varepsilon) < \tau$, $\|x_n - x^*\| \le \frac{L}{1-L}\|x_n - x_{n-1}\|$.
  - `H5` Unit-Mean Failure MDL: $w_{it} = 1 + p_{it} - \bar{p}_i$ ($\frac{1}{T}\sum_t w_{it} = 1$, $w_{it} \in [1/T, 2-1/T]$).
  - `H6` Multiplier-Free Ternary/Voronoi SRAM: $\sum_i q_i x_i = \sum_{q_i=+1} x_i - \sum_{q_i=-1} x_i$; $\arg\min_{c \in S^{d-1}} \|w-c\|_2^2 = \arg\max_c \langle w, c \rangle$.
  - `H7` Wishart Pullback: $g_a = J^\top J + aI$ ($a_{\mathrm{rel}} = 0.05$), $J \Delta w = 0 \implies E_a(\Delta w) = a \|\Delta w\|_2^2$.
  - `H8` Woodbury Fast Weights: $(aI + UU^\top)^{-1} = a^{-1}I - a^{-2}U(I_r + a^{-1}U^\top U)^{-1}U^\top$.
  - `H9` Multigrid Galerkin: $A_c = P^\top A P$, $\langle P c, A P c \rangle = \langle c, A_c c \rangle$.
  - `H10` Quotient Risk: $Q(g \cdot x) = Q(x) \implies \mathcal{L}_{\mathrm{quot}}(g \cdot x) - \mathcal{L}_{\mathrm{quot}}(x) = 0$.
  - `H11` Rational Cayley & Householder ($O(d \log d)$): $C(c,s) = (c^2+s^2)^{-1}\begin{pmatrix} c^2-s^2 & -2cs \\ 2cs & c^2-s^2 \end{pmatrix} \in SO(2)$; $H_u = I - 2 u u^\top / \|u\|_2^2$.
  - `H12` Delta-Sparse Linearity: $M(x_{k-1} + \Delta x_k) - M(x_{k-1}) = M(\Delta x_k)$.
  - `H13` Proximal Splitting: $x_{k+1} = \Pi_{\mathcal{C}}(T_\theta(x_k, c))$ preserving exact contraction rate $L$.
  - `H14` Implicit Fixed-Point Adjoint & Orthogonal Patches: $(I - J_{T_\theta}(x^*))^\top v = \nabla_{x^*}\mathcal{L}$, $\|(I-J)^{-1}\| \le (1-L)^{-1}$; $\langle w_1, w_2 \rangle = 0 \implies \|\Delta_1 + \Delta_2\|^2 = \|\Delta_1\|^2 + \|\Delta_2\|^2$.
- **Verbatim Addendum A Equations (Layers 3–6 `H15–H23` + 4 Hard Walls + Stop Sign):**
  - `H15` Mixed-Curvature Fibre Bundles: $\mathcal{M}_{\mathrm{act}}(x) = \mathbb{H}^{k(x)} \times S^{m(x)} \times \mathcal{S}_{\mathrm{symp}}^{2r(x)} \times \mathcal{D}^{q(x)}$ with exact Lorentz boost invariance $t'^2 - x'^2 = (a^2-b^2)^2(t^2-x^2)$ and symplectic 2-form invariance $\omega = q_1 p_2 - p_1 q_2$.
  - `H16` Set-Valued Refinement: nested feasible sets $\mathcal{U}_{k+1} \subseteq \mathcal{U}_k$, mode-split barycentre conservation $(x+\delta)+(x-\delta)=2x$ & variance lift $\delta^2 \ge 0$.
  - `H17` Pareto Conditioning: $x^*(\beta) = \arg\min_x [R(x) + \beta_{\mathrm{compute}} C(x) + \beta_{\mathrm{bits}} B(x) + \beta_{\mathrm{risk}} V(x)]$ with revealed-preference comparative statics $(\beta_2-\beta_1)(C_1-C_2) \ge 0$.
  - `H18` Active Experimental Bisection: $V_n \cdot 2^n \le V_0$, strictly beats linear sampling ($n+1 \le 2^n$).
  - `H19` Analog/Digital Split: cascaded MZI unitary norm preservation + crisp digital projector $\Pi_{\mathcal{C}}$ non-expansiveness.
  - `H20` Stall-Triggered Reflexive Basis Discovery: stall ($\|x_{k+1}-x_k\| \ge \|x_k-x_{k-1}\|$) excludes strict contraction; orthogonal Cayley basis fold $\phi$ preserves contraction; bounded Levin budget $B$ (Wall 1: Kolmogorov/Rice).
  - `H21` Blackwell Decision-Quotient Compression: sufficient statistic $S(X)$ preserves optimal decision risk; post-processing cannot beat raw optimal risk (Wall 2: Shannon $R(D)$/NFL).
  - `H22` Dyadic Co-Evolving Codebooks: MDL gain $C_{\mathrm{dict}} < m\cdot\Delta_{\mathrm{bits}}$ + exact lossless roundtrip $\mathrm{expand}(\mathrm{compress}(s)) = s$.
  - `H23` Landauer-Optimal Reversible Refinement: bijective mixing erases $0$ bits ($E_{\mathrm{rev}} = 0$); dissipative collapse obeys $E_{\mathrm{step}} \ge b_{\mathrm{erased}} \cdot k_B T \ln 2$ (`J / bit collapsed` vs `~10^{11} k_B T ln 2`, Wall 3: Second Law/Landauer; Wall 4: Gödel/Lawvere self-reference cut).
  - **Layer 6 Stop Sign:** yield sequence $(7, 7, 5, 3, 1, 0)$, sum $= 23$, monotonically non-increasing, identically $0$ for all $k \ge 6$.
- **Falsifiers (Pre-Committed Kill Gates):** Every single hypothesis `H1–H23` carries an explicit iso-resource baseline, a mechanism-specific null control, Holm–Bonferroni control ($\alpha_{\mathrm{FWER}} = 0.05$), and 4 explicit pairwise destructive-interference seam kill tests (`Quant×Contraction`, `Butterfly×Delta`, `Proximal×Implicit`, `Woodbury×Wishart`). `H15–H23` spend `$0` GPU until Scale-1/2 clear their gates.

---

## 3. Machine-Checked Pure-`Init` Lean `4.36.0` Structural Core (`103 / 103` Literal `[]` Axioms)

- **Build:** `LEAN_NUM_THREADS=1 lake build` (`18/18` jobs, `-DwarningAsError=true`, zero Mathlib, `0` warnings).
- **Axiom Verification:** `LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean` -> **`103 / 103` theorems print `does not depend on any axioms`** (zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorryAx`).
- **Independent Kernel Replay:** `[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh HoneCore` -> **`RC=0`**.
- **GitHub Actions CI (`HoneCore Lean 4.36.0 Formal CI`):** **`1/1 PASS` in `18s`** on PR `#2@5309587`.

| Module | File Path (`Moissanite-Labs/hone`) | Hypotheses | Exported Theorems (`[]` Axioms) |
| :--- | :--- | :---: | :---: |
| `HoneCore.Arith` | `lean/HoneCore/Arith.lean` | Foundation | Constructive `Nat`/`Int` ring & order (`D p n := Int.subNatNat p n`) |
| `HoneCore.GaugeInvariance` | `lean/HoneCore/GaugeInvariance.lean` | `H2` | `14` |
| `HoneCore.ContractiveRefinement` | `lean/HoneCore/ContractiveRefinement.lean` | `H3`, `H5` | `11` |
| `HoneCore.WishartPullback` | `lean/HoneCore/WishartPullback.lean` | `H7` | `9` |
| `HoneCore.SphericalQuantization` | `lean/HoneCore/SphericalQuantization.lean` | `H2`, `H6` | `9` |
| `HoneCore.Layer2Operators` | `lean/HoneCore/Layer2Operators.lean` | `H8–H14` | `25` |
| `HoneCore.BedrockHorizon` | `lean/HoneCore/BedrockHorizon.lean` | `H15–H23` + Layer 6 | `35` |
| **Total** | `lean/VerifyAxioms.lean` | **`H1–H23` + Layer 6** | **`103 / 103` literal `[]` axioms** |

---

## 4. Turn-0 Domain-Stripped Interposition (`SOP-19` & `SOP-16`)

- **Artifact:** `scratch/hone_interpose_dec10.json` (`sha256: 6a783a7e2b581699d2e58720125889ef5eb8cb68adf3c17633e37e296459d253`, `portal_ingest_interpose.py` over `epistemic_rag.sqlite`).
- **Automated Pillar Resonance (`3/7` raw primitive match + explicit `7`-pillar exact-operator map):** `architecture_silicon` (`score 4`), `optimization_quantization` (`score 3`), `verification_swarm` (`score 1`); explicit `LAW5_NO_FORCED_BRIDGE` on `bio_connectome` (`S102`) and `physical_engineering` (outside `NeDO×Caelis` $SO(d)$ Gram geometry).
- **Exact Cross-Referenced Anchors (`N0`/`N1`):**
  - `PC-WSC` (`Moissanite-Labs/pc-wsc#5/#7`): $H_a = H + aI$ (`a=0.15`, Qwen3.5-9B 3b `507.9k->24.53`, 2b `1911->27.36`, `19.8x < RTN`).
  - `GI-4` Wishart Pullback (`math0#84`, `RESULTS_LPI17_GPU_DEC09.json`): $g_a = J^\top J + aI$ (`a_rel=0.05` stab `0.990/0.956`, live KL `3.93x/2.67x` vs null, `38.5x/9.67x` vs bot, `p_Holm=0.0072`).
  - `S220` / `P556`: `0-bpw` linear-RoPE key-bias split (`WT2 PPL 21,926->14.242` at `2.0897 bpw`; `40/40` NIAH at `2.5625 bpw`) × `Wu et al., arXiv:2612.12933` Poisson-kernel pre-rotation Q/K bias (`-39%` tokens).
  - `Caelis` / `NeDO` (`ahrazzle/caelis-v1`, `optifab#30`, `holosphere`): $S^{d-1}$ Gram lift $G = \hat{X}\hat{X}^\top$ (`max err <= 8.10e-16` vs `35.5%–57.0%` Cartesian defect).
  - Wave-1 AlphaXiv Portals (`N1`): `P550` (`2612.13385` Looped MoE), `P553` (`2611.39190` CMPQ), `P554` (`2609.14706` WaterKron), `P555` (`2611.38504` Manifold Pretraining), `P557` (`2612.11646` ARG $w_{it} = 1 + p_{it} - \bar{p}_i$).
  - `SOP-16` `Bayt al-Ḥikma` (`OWN_TERMS_FIRST`): Al-Kāshī (`1427 CE`) contractive fixed-point iteration ($L = 1/625$) and Al-Ṭūsī (`1261 CE`) rotational decomposition & $S^2$ hippopede obstruction (`288/3125`).
