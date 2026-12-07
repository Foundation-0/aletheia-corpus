# Wave-27 Cluster C Excavation: *Beautiful on the Inside* + `the-puzzler/ANNA` (`SOP-9/10/16/18/19/22`, `EXP-Q111a..d`)

- **Timestamp:** `2026-11-29` (`SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-22`, `Laws 1–5`)
- **Execution Mode & Public Boundary:** Strictly **CPU-only** (`0` GPU allocations, `0` PyTorch imports/weight loads, `0` CAPTCHA/paywall bypasses, `0` edits to global user config directories, `cartography/*`, or shared ledgers). All intermediate HTTP/JSON caches live outside the repository under `$HOME/.cache/wave27-cluster-c/`.
- **Deliverables:**
  - Cycle-Free Link DAG (`55` nodes, `69` directed edges, Kahn `topo_visited = 55`, `cycle_free_verified = true`, `SMITH_ORDER_VALIDATED_PASS`): [`scratch/WAVE27_CLUSTER_C_DAG.json`]($HOME/Projects/expedition/scratch/WAVE27_CLUSTER_C_DAG.json) (`48,121` B, `SHA-256 = d2ce7612542938374d8fe10cfc95441124b4025d20c97403ebd39ed675965820`)
  - Excavation & Steelman Dossier (this report): [`scratch/WAVE27_CLUSTER_C_ANNA.md`]($HOME/Projects/expedition/scratch/WAVE27_CLUSTER_C_ANNA.md)

---

## 1. Live Portal Excavation (`SOP-9`): Blog, Codebase, Git Evolution (`TC -> ANNA`), & Quantitative Audit

### 1.1 Primary Portals & Baseline Audit

| Portal | Live Status & Provenance | Core Mechanism & Settings | Honest Novelty vs Prior Archive (`N0`/`N1`) |
|---|---|---|---|
| **Blog:** [`the-puzzler.github.io/blog/beautiful-on-the-inside/`](https://the-puzzler.github.io/blog/beautiful-on-the-inside/) | `HTTP 200` (`354,633` B HTML, `12,249` B extracted text, `10` unique links) | **Matteo Peluso** (`the-puzzler`). Introduces **ANNA** (*Activation Nearest-Neighbour Alignment*) as a parameter-free, auxiliary-network-free replacement for Sheppard et al.'s **UFO** (`arXiv:2611.11862`) to induce regular representations (symmetry in CPPNs, accelerated grokking in modular division). | **`N0`** (`0` prior mentions of `the-puzzler`, `ANNA`, `UFO`, `2611.11862`, or `2505.11581` in `epistemic_rag.sqlite` / `frontier_portals.md`). |
| **Repo:** [`github.com/the-puzzler/ANNA`](https://github.com/the-puzzler/ANNA) | `isPrivate == false`, `MIT`, `34★`, `2` forks, `master @ 7d2f109b22e354c0d9d2502bd41289be8039bb20`, `0` ND branches, `0` open PRs, `0` open issues (`12` commits, `2026-11-24..2026-11-29`) | Implements `anna_loss` (`anna/regularisers.py`), `16L x 23` CPPN (`anna/cppn.py`, `17 id, 4 Gaussian, 1 sigmoid, 1 sin`), `train.py` with **per-seed unit-norm gradient clipping** (`q.grad /= gn`), `grok/anna_grok.py` (`x / y mod 97`), `analysis/offset_share.py`, and precomputed `results/*.tsv`. | **`N1`** algebraic isomorphism to dynamic spherical $k_\ell$-NN Laplacian Dirichlet smoothing + Rank-1 Collapse Obstruction & cross-portfolio bridge (`epijepa` + `flm` `MaleCNS` + `aag`). |

### 1.2 Exact Mathematical Formulation (`anna/regularisers.py`, `anna/train.py`, `grok/anna_grok.py`)

For each hidden layer $\ell \in \{1,\dots,L\}$ with activation matrix $H^{(\ell)} \in \mathbb{R}^{n \times C}$ (`F` of shape `[S, L, n, C]` in CPPN multi-seed training):

1. **Column-wise batch standardization** (zero mean, unit variance per neuron):
   $$Z^{(\ell)}_{i,j} = \frac{H^{(\ell)}_{i,j} - \mu_B\!\left(H^{(\ell)}_{\cdot,j}\right)}{\max\!\left(\sigma_B\!\left(H^{(\ell)}_{\cdot,j}\right),\, 10^{-6}\right)}$$
2. **Row-wise projection onto the unit hypersphere $S^{C-1}$**:
   $$\hat{z}^{(\ell)}_i = \frac{Z^{(\ell)}_i}{\max\!\left(\|Z^{(\ell)}_i\|_2,\, 10^{-8}\right)} \in S^{C-1}$$
3. **Detached (`torch.no_grad()`) spherical $k_\ell$-NN graph $G_\ell$** over `anchors = 512` into `pool = 1,024` (self-similarity masked to `-2.0`):
   $$N_\ell(a) = \operatorname{TopK}_{b \in P \setminus \{a\}}\!\left(\langle \hat{z}^{(\ell)}_a, \hat{z}^{(\ell)}_b \rangle,\, k_\ell\right), \qquad k_\ell = \operatorname{round}\!\left(k_{\mathrm{first}} \left(\frac{k_{\mathrm{last}}}{k_{\mathrm{first}}}\right)^{\frac{\ell - 1}{\max(1, L - 1)}}\right)$$
   - `16`-layer CPPN (`128 -> 5`): `[128, 103, 83, 67, 54, 43, 35, 28, 23, 18, 15, 12, 10, 8, 6, 5]`; $\lambda = 0.3$ (off for steps `0..999`, linear ramp `1,000..2,000`).
   - `2`-layer modular-division transformer (`x / y mod 97`, `=` token): attention (`384 -> 5`, $\lambda = 1.0$) or MLP (`511 -> 32`, $\lambda = 1.0$).
4. **Spherical chordal / Graph-Laplacian Dirichlet objective** (`anna/regularisers.py:28`, `grok/anna_grok.py:56`):
   $$\mathcal{L}_{\mathrm{ANNA}} = \frac{1}{L} \sum_{\ell=1}^L \frac{1}{|A| k_\ell} \sum_{a \in A} \sum_{b \in N_\ell(a)} \|\hat{z}^{(\ell)}_a - \hat{z}^{(\ell)}_b\|_2^2 = \frac{2}{L |A| k_\ell} \sum_{\ell=1}^L \operatorname{Tr}\!\left(\hat{Z}^{(\ell)\top} L_{G_\ell} \hat{Z}^{(\ell)}\right)$$
5. **Undocumented optimization detail (`anna/train.py:104-106`)**: Per-seed global gradient vector normalization `q.grad /= sqrt(sum ||grad||^2)` before every `Adam` step (`lr = 3e-3`), decoupling update step scale from $\lambda$ and $\mathcal{L}_{\mathrm{ANNA}}$ curvature!

### 1.3 Git History Excavation (`111a9d7..7d2f109`): Prototype `TC` Failure & Four UFO Baseline Fixes

Inspecting `git show 1b0cecd`, `git show d0da0c0`, `git show ab8c54b`, and `git show 7d2f109` reveals critical engineering context omitted from the final `README.md`:

- **Predecessor Prototype `TC` (*Teacher Contraction*, `1b0cecd:tc/regularisers.py`):** Used an `EMA(0.999)` copy `Ft` (initialized at step `1k`) to pick $k_\ell$-NNs on raw $L_2$-normalized activations `F / ||F||_2`, plus an explicit variance hinge `0.06 * relu(0.25 - F.std(2))`.
- **Two Failure Modes Diagnosed & Fixed in `d0da0c0` (`ANNA`):**
  1. **Shared-Offset Collapse (`analysis/offset_share.py` + `7d2f109` diff):** Comparing raw $L_2$-normalized vectors allowed all samples to collapse toward a single nonzero constant vector $\mu \ne 0$ (`offset_share = ||mean(F)||^2 / mean(||F||^2)`). BatchNorm centering ($\sum_i Z^{(\ell)}_i = 0$) structurally blocks constant-offset collapse and eliminated both the EMA teacher (`Ft`) and the variance hinge.
  2. **The `apple.png` Variance-Floor Failure (`1b0cecd:README.md`):** On `apple.png` (`64` seeds `16..79`), `TC`'s variance hinge *"destroyed the colour"* and had to be turned off (`keeps_colour`: `19/64 TC, 17/64 UFO, 0/64 none`; `none_mean MSE = 0.1297`); `data/apple.png` was deleted in `d0da0c0` when switching to `ANNA` (`butterfly, skull, cat` only).
- **Four Crucial Baseline Changes vs. Sheppard et al. (`arXiv:2611.11862`, `1b0cecd:README.md`):**
  1. `ste01` straight-through HSV clamp (`x + (clamp(x,0,1)-x).detach()`) instead of hard clamp (cured butterfly colour collapse `2/8 -> 8/8`).
  2. Initial weights scaled by `0.5` (`symmetry >= 0.9` on `8/8` butterfly seeds).
  3. `4,096` pixels/step (`10x` faster than full `65,536`).
  4. UFO `λ` turned ON from step `0` (vs `1k..5k` warm-up; improved early-layer symmetry `6/8` seeds). Blind scores (`1..5`): `4.25 / 2.50 / 2.75` vs paper's `3.00 / 1.75 / 1.75`.

### 1.4 Empirical Tables, Target-Symmetry Audit, & MSE Trade-off (`results/*.tsv`, `data/*.png`)

Direct pure-Python (`zlib` RGB) horizontal symmetry audit of `data/*.png` (`256x256`) juxtaposed with `results/images_summary.tsv` (`16` paired seeds `16..31`) and `results/cat_stages.tsv`:

| Task / Image | Target RGB Horiz Sym | Symmetry Mean (`ANNA / UFO / none`) | Symmetry Median (`ANNA / UFO / none`) | Image MSE Median (`ANNA / UFO / none`) | Wilcoxon `p` (`ANNA vs UFO` Sym / MSE) & Audit Notes |
|---|---:|---|---|---|---|
| **`butterfly.png`** | `0.8471` | `0.9209 / 0.9134 / 0.8281` | `0.9542 / 0.9519 / 0.8374` | `0.0045 / 0.0059 / 0.0056` | `p = 0.744 / 0.495` (`8/16` seeds). Note: `README.md` prints *mean* sym (`0.92/0.91/0.83`), blog prints *median* (`0.95/0.95/0.84`). |
| **`skull.png`** | `0.7214` | **`0.9374`** `/ 0.7845 / 0.6743` | **`0.9548`** `/ 0.8195 / 0.7020` | `0.0024 / 0.0040 / 0.0010` | **`p = 0.00629 / 0.011`** (`12/16` sym, `11/16` MSE vs UFO). `none_mean MSE = 0.0210` is skewed by diverged `seed 18` (`0.318910`). |
| **`cat.png`** | **`0.4437`** | `0.6654 / 0.6155 / 0.3525` | `0.6403 / 0.5907 / 0.3586` | **`0.0139 / 0.0138 / 0.0077`** | `p = 0.464 / 0.94`. On the asymmetric cat, **both ANNA and UFO pay a `~1.80x` MSE penalty** over unregularized (`0.0077`)! |
| **3-Stage Polish Cat** | `0.4437` | `ANNA seed 3: 0.8669` (`early 0.9853`) | `UFO seed 2: 0.8269` (`early 0.7364`) | `ANNA 0.006295 / UFO 0.006150 / none 0.0049` | Stage `1_organise` (`0.3 / 0.1`) selects best of `8` seeds, then polishes twice (`0.05`, `0.02` + LR decay `0.6`); `none` reference (`sym 0.34`, `early 0.52`). |

**Grokking (`x / y mod 97`, `50%` split, `8` seeds, `results/grokking_summary.tsv` vs `arXiv:2611.11862` Tables 1–2):**
- **`wd = 0.03`:** `ANNA attention (384->5, lam=1)` groks in **`16,000`** median steps (`8/8`, range `12k..27k`, **`6.53x`** vs `WD only 104,500`), matching `UFO attention` (`15,500`, `8/8`; Sheppard et al. Table 1 reported `13k` intercomponent / `8k` intracomponent vs `98k` WD-only). `ANNA MLP (511->32)` takes **`37,500`** (`8/8`, `24k..65k`) vs `UFO MLP` `30,000` (`8/8`; Sheppard et al. `31k` inter / `48k` intra).
- **`wd = 0.0` (no weight decay):** `ANNA attention` groks **`8/8`** in **`26,500`** median steps (`18k..77k`) vs `UFO attention` `30,000` (`8/8`, `8k..75k`; Sheppard et al. Table 2 reported `16k` inter / `11k` intra vs `1.255M` unregularized).

---

## 2. Author Graph, Symmetric GH+HF Portfolios (`SOP-10`, `SOP-18`), & Recursive Link DAG (`Depth 1 -> 2`)

### 2.1 `the-puzzler` (Matteo Peluso) GitHub + `basilboy` Hugging Face Symmetric Audit

- **GitHub (`the-puzzler`):** `32` public repos (`29` non-fork, `3` fork, `0` private), Zurich, X `@MozarellaPesto`.
- **Hugging Face Alias Discovery (`SOP-18`):** `huggingface.co/the-puzzler` returns **`HTTP 404`**, **but traversing sibling blog post `/blog/epiwm/` uncovered Matteo Peluso's live public HF handle `basilboy`** (`HTTP 200`, `2` models, `1` dataset, `4` Spaces, `0` collections).
- **High-Signal Non-Default Branches, Open PRs (`SOP-9`), & Cross-Domain Twins:**

| Repo / HF Asset | Public Status & Branches / PRs | Key Mechanism & Cross-Expedition Significance |
|---|---|---|
| **`the-puzzler/epijepa`** (`12★`) + `/blog/epijepa/` | `main` + ND **`worldmodel-release` (`+12/-2`, `45` files)**, `0` PRs | `epiplexity.py` maximizes $S_{\mathrm{epi}} = \frac{1}{2}\log_2\det(I + \eta W^\top W)$ where $W = A(Z - \bar{Z})$ is an analytical QR ridge readout from a frozen CNN reservoir (`76.64%` CIFAR-10 vs `LeJEPA SIGReg 77.53%`). **Direct spectral anti-collapse complement to ANNA!** |
| **`the-puzzler/flm`** (`0★`, fork of `nftechie/flm` `93★`, `1` open PR `#1`) | Default **`wiring-control` (`+1/-0`, `288` files)** vs `main` | **Independent randomized-wiring control on FlyEM `MaleCNS v1.0` (`166,700` retained nodes, `25,582,938` edges)!** Proves passive frozen-LM linear readout gives intact `1.312864` vs randomized `1.312807` vs direct input `1.313193` NLL (`+0.000057`, 95% CI `[-0.000931, +0.001215]` -> **no fly-wiring gain**). Intersects **`Track S102` / `S162`** directly! |
| **`the-puzzler/aag`** (`3★`) + `/blog/aag/` | `6` ND branches (`worktree-aag-scale256 +499/-0`, `worktree-vpt-cache-hardening +54/-0`, `research +2/-0`, `aag-pipeline-reorg -11`, `worktree-cifar-retry-notes +1/-10`, `worktree-readme-refresh +3/-10`) | *Amortised Assignment Generation*: persistent offline optimal-transport assignment of latents to $\mathcal{N}(0,I)$ for single-pass generation (`arXiv:1809.09087` IMLE lineage). |
| **`the-puzzler/leautoencoder`** (`32★`) + `/blog/self-teaching-autoencoder/` | `main`, `0` ND, `0` PRs | Self-teaching masked/clean latent agreement without pixel reconstruction loss (`512`-dim, `96x` compression). |
| **`the-puzzler/selfplay`** (`3★`) + `/blog/curriculum-mining/` | `2` ND (`worktree-fighter2d-selfplay +32/-10`, `zero-search-sweep +0/-0`), **`1` open PR `#1`** (`2D self-play fighter`, `+12,249/-507`) | Search-free self-play PPO beating Gumbel AlphaZero baselines on Othello, Hex `11x11`, and Go `9x9`. |
| **Other GH Non-Forks (w/ ND or notable):** `fixed-key-value-RMF-attention` (`0★`, radial metric CPPN fields), `pan1ni` (`2★`, action-free NetHack latent world model), `Microbiome-Modelling` (`9★`, Susagi), `program_synth_llm` (`2★`, ND `extension +6/-2`), `Prompt2Policy` (`3` ND `explore/simplify/structure`), `computational_life` (ND `split-keep +12/-0`), `le-wm` (`15★` fork of `lucas-maes/le-wm`, ND `mario +10/-20`), plus `18` single-branch repos (`the-puzzler.github.io`, `2-D-Ising-Disruptor-Modelling`, `enwik8unet`, `cdcd_hmp*`, `ebm-hmp`, etc.). |
| **HF Portfolio (`basilboy`):** `models`: `basilboy/epiwm` (`MIT`), `basilboy/microbiome-model`; `datasets`: `basilboy/temp` (`8` dl, `MIT`); `spaces`: `basilboy/SelfOrganisingText` (*"Local Self Attention Allows text to coherently self evolve"*), `basilboy/simple-unet-transformer`, `basilboy/microbiome-space`, `basilboy/test3`. |

### 2.2 Depth `1 -> 2` Outbound Link Graph (`55` Nodes, `69` Edges, Cycle-Free Verified)

- **Depth-1 Citations from `beautiful-on-the-inside` & `ANNA`:** `arXiv:2611.11862` (*Are UFOs Real?*, Sheppard, Albalak, Lehman, Stanley — `Lila Sciences`), `arXiv:2505.11581` (*FERH*, Kumar, Clune, Lehman, Stanley), `fl97inc/are-ufos-real` (`8★`, `Apache-2.0`, `main`, `0` PRs), `x.com/MozarellaPesto` (logged without scraping).
- **Depth-2 Downstream Repos & Sibling Papers:** `fl97inc` (`4` public repos, `Lila Sciences`), `akarshkumar0101/fer` (`230★`, `Apache-2.0`, `1` branch, `0` PRs), `SilvanCodes/set-neat` (`0★`, `MIT`, cited in `2611.11862`), `nftechie/flm` (`93★`, `1` open PR `#1` *Add anatomical input/output interfaces for the reservoir* by `MohamedEmad300`), `galilai-group/lejepa` (`1,421★`, `4` PRs; `arXiv:2511.08544`), `lucas-maes/le-wm` (`4,677★`, `MIT`, `14` PRs; `arXiv:2603.19312`), `arXiv:2601.03220` (*From Entropy to Epiplexity*), `arXiv:2607.18433` (*Intelligence from Learnable Novelty*), `arXiv:1809.09087` (*IMLE*).

---

## 3. Steelman, Prototype Quirks vs. Deep Structure, & `Law 5` Obstructions (`Laws 2, 4, 5`)

### 3.1 Domain-Stripped Steelman (`Stage A`)

Strip all neural-network labels: given matrix $H^{(\ell)} \in \mathbb{R}^{n \times C}$, define column standardization $\Pi_{\mathrm{col}}$ ($\mathbf{1}_n^\top Z^{(\ell)} = \mathbf{0}^\top$, $\|Z^{(\ell)}_{\cdot,j}\|_2^2 = n$) and row sphere projection $\Pi_{\mathrm{row}}: Z^{(\ell)}_i \mapsto \hat{z}^{(\ell)}_i \in S^{C-1}$. Then **ANNA is exact Graph-Laplacian Dirichlet minimization on a detached, depth-decaying $k_\ell$-NN spherical subgraph**:
$$\mathcal{L}_{\mathrm{ANNA}} = \frac{2}{L |A| k_\ell} \sum_{\ell=1}^L \operatorname{Tr}\!\left(\hat{Z}^{(\ell)\top} L_{G_\ell} \hat{Z}^{(\ell)}\right), \qquad G_\ell = \mathrm{stop\_grad}\!\left(\operatorname{TopK}_{k_\ell}(\hat{Z}^{(\ell)}\hat{Z}^{(\ell)\top})\right)$$
1. **Why it matches `UFO` without an auxiliary network:** Detached $k_\ell$-NN selection acts as a *non-parametric selective compressor*: samples already clustered on $S^{C-1}$ pull tighter, while distant clusters are excluded from $N_\ell(a)$ — matching `UFO`'s `lowest_fraction_per_group` selective masking without co-training $\phi$.
2. **Why geometric $k_\ell$ decay works:** Shallow layers enforce coarse global manifold smoothing (broad neighborhood quotient), while deep layers preserve multi-cluster separation ($k_L \ll k_1$), mirroring multiscale diffusion (`Track S37` `JKO` steps).

### 3.2 Deep Structure vs. Prototype Quirks & Four Exact `Law 5` Obstructions (`⧇`)

1. **`Law 5` Obstruction #1 — Rank-1 Antipodal Collapse Theorem (Missing Spectral Floor):** BatchNorm + $L_2$-norm kills constant offsets ($\mu = 0$), **but does NOT prevent feature-rank collapse**. Setting $H_{i,j} = s_j u_i + m_j$ with balanced signs $u_i \in \{-1, +1\}$ yields $Z_{i,j} = \mathrm{sgn}(s_j) u_i$ for all $j$, collapsing all $n$ samples onto **two antipodal points** $\pm \sigma / \sqrt{C} \in S^{C-1}$ where $\mu_B=0, \sigma_B=1, \|\hat{z}_i\|_2=1$, and **$\mathcal{L}_{\mathrm{ANNA}} = 0$ identically** despite $\operatorname{rank}(\hat{Z}) = 1$! This explains why `ANNA` relies on $\mathcal{L}_{\mathrm{task}}$, ramp delay, and `q.grad /= ||grad||` — and why `the-puzzler`'s own `epijepa` (`0.5 * log2 det(I + eta W^T W)`) is its exact missing algebraic stabilizer!
2. **`Law 5` Obstruction #2 — Target Symmetry Bias & Batch-Ratio Scaling:** `ANNA` is strictly *intercomponent* (across samples) and penalizes intrinsically asymmetric target fields (`cat.png` horizontal sym `0.4437` suffers `1.80x` MSE penalty `0.0077 -> 0.0139`), while raw integer `k_l` (`128 -> 5` out of `1,024` vs `511 -> 32` out of `512`) is unnormalized by batch/pool ratio $k_\ell / |P|$ and intrinsic dimensionality.
3. **`Law 5` Obstruction #3 — Spherical Soft Penalty vs. Hard Weight Constraint (`Track S107`):** `Track S107` (`H7a..c`, `111` RTX 3080 runs) falsified pure `S3-Equatorial` weight schedules (`+3.40%` BPB regression) and showed `H7c` gains stem from orthogonal per-pass symmetry breaking (`RandRotClock 2.6378` vs `NoClock 2.9397`), whereas `ANNA` acts softly on standardized activations without restricting weight updates to geodesics.
4. **`Law 5` Obstruction #4 — Connectome Passive-Wiring Null vs. Dale-Signed Dynamics (`the-puzzler/flm` vs `Track S102`/`S162`):** `flm` proves passive linear readouts over an unsigned `MaleCNS` reservoir show zero topological lift (`+0.000057` NLL). `Track S162` (`Theorems 2, 10, 12, 13`) explains *why*: unsigned reservoirs (`W6_u`, `W8_u`) trigger Perron runaway (`gamma* = 0`) and mask the **Dale-signed `6x6` Central Complex frustration (`[6,0,0]`, `98.60%` negative 3-cycle mass, cavity-excluded Hashimoto $B_{\mathrm{NB}}$)**. `flm` falsifies passive unsigned reservoir claims without touching `S162`'s signed recurrent dynamics.

---

## 4. Turn-0 7-Pillar Interposition (`SOP-19`), `SOP-16` Corpus Audit, & `SOP-22` Unlock Sweep

Executed `portal_ingest_interpose.py` (core probe `3/7` pillars; full sub-probe `6/7` pillars), `epistemic_web_indexer.py --interpose`, and `forward_unlock_explorer.py --live-wave22 --max-depth1 3 --max-depth2 2` (`149` paths: `50` depth-1, `99` depth-2, `40` Law-5 rejections):

### 4.1 Complete 7-Pillar Interposition Matrix (`SOP-19` Automated + Manual Audit)

| Pillar | Automated Tool Hits (`Core` / `Full` / `WebIdx`) | Exact Operator Transfer (`Stage B`, `⧅`) | `Law 5` Obstruction / N/A Pruning (`⧇`) |
|---|---|---|---|
| **1. Optimization & Quantization** (`SiliQuant` / `Weft` / `S32` / `S69` / `S222`) | Core `0` / Full **`6`** (`codebook`, `lattice`, `quantization`, `whitening`, `low-rank`); RAG: `S32`, `S69`, `S222` | BatchNorm whitening + $S^{C-1}$ $k_\ell$-NN contraction mirrors `ActGram` column scaling + spherical Voronoi codebook clustering (`Block-H4` / `S69`); `aag` mirrors Gaussian prior transport. | Continuous SGD activation loss does NOT directly compress fixed-bit `RTN` quantization residuals (`S222`) unless integrated as QAT regularizer. |
| **2. Architecture & Silicon** (`HoloSphere` / `SiliKernels` / `S107` / `S218`) | Core **`2`** (`kernel`, `contraction`) / Full **`5`**; RAG: `S117`, `S123`, `S126`, `S156`; WebIdx: `S107`, `S210` | Links to **`S107`** (`nGPT` $S^{d-1}$ normalization), **`S218`** (`2-DCA` Eckart-Young & Gram SPD $\leftrightarrow$ `epijepa` $\log\det(I+\eta W^\top W)$), and **`S211`** (`SU(2)`). | Pairwise `Z @ Z.T` (`O(n^2 C)`) violates `HoloSphere` $O(d)$ recurrent and `SiliKernels` `0 B` spill bounds unless anchored to fixed pool/landmark subgraphs (`512 x 1024`) or `FWHT`. |
| **3. Pure Math & Formal Proofs** (`math0` / `quotient-lp` / `incentre` / `S37`) | Core **`1`** / Full **`1`** (`harmonic`); RAG: `S37`, `S105`, `S161`, `S176`, `S204`; WebIdx: `S35`, `S181` | **Exact Dirichlet–Laplacian & JKO duality (`S37`):** $\sum \|\hat{z}_a-\hat{z}_b\|^2 = 2\operatorname{Tr}(\hat{Z}^\top L_{G_\ell}\hat{Z})$ parallels `S37` discrete `JKO` Dirichlet contraction, while `epijepa` $\det(I+\eta W^\top W)$ parallels `S37` Jaynes MaxEnt orthogonal-mode completeness. | Real-valued $S^{C-1}$ cosine geometry relies on irrational square roots unless cleared to integer chordal norms in pure-`Init` `Lean 4.36.0` + `Fraction`. |
| **4. Bio & Connectome** (`Track S102` / `S162` `MaleCNS v1.0`) | Core **`1`** / Full **`2`** (`connectome`, `topology`); RAG: `S102`, `S162`, `P106`, `P108` | **Live portfolio overlap (`the-puzzler/flm` `wiring-control`):** tests `MaleCNS v1.0` (`166,700` nodes, `25.58M` edges) with `3` random reservoirs $\times$ `10` adapters, directly cross-validating `S102`/`S162`. | Passive linear readouts on unsigned `flm` erase Dale frustration (`[6,0,0]` -> `[5,0,1]`) and `B_NB` non-backtracking dynamics (**Obstruction #4**). |
| **5. Physical Engineering** (`OptiFab` / `point-charges`) | Core `0` / Full `0`; WebIdx: `point-charges` (`23/60`), `S21h` | Shares quadratic Dirichlet Laplacian $x^\top L x$ (`OptiFab` thermal/truss conductance) and spherical charge repulsion intuition (`point-charges`). | **Pruned (`N/A`):** `OptiFab` solves fixed conservation PDEs/trusses (`0` stop-gradient combinatorial $k_\ell$-NN representation training). |
| **6. Verification & Swarm** (`Aletheia` / `CS-08` / `CS-09`) | Core `0` / Full **`1`** (`harness`); WebIdx: `S129` (`97/200`) | `ANNA` `4` UFO baseline fixes, paired seeds, `offset_share.py`, and `flm` null controls mirror `CS-08/CS-09`. `Aletheia` `exact_pythagorean_latch_check` guards against symmetry-Goodharting (`cat.png` `1.80x` MSE loss). | `ANNA` provides no cryptographic or Ring-0 evaluator lock; requires `Aletheia` AST/rational gates for autonomous hyperparam search. |
| **7. Historical Heritage** (`Bayt al-Hikma` `Track S90` `SOP-16`) | Core `0` / Full **`2`** (`iterative contraction`, `recurrence`); WebIdx: `bayt-al-hikma` (`13/40`), `S89`, `S90`, `S140` | **`1. Ibn al-Nafīs` (`nafis_septal_wall_rerouting_firewall`):** Exact structural analog of detached $k_\ell$-NN / selective `UFO` cluster isolation preventing global rank-1 leak.<br>**`2. Al-Ṭūsī` (`tusi_spherical_rotation_norm_preserved`):** Norm preservation on $S^{C-1}$.<br>**`3. Al-Kāshī` (`kashi_cubic_banach_contraction`, `kashi_cancellation_bit_loss_wall`):** Geometric $k_\ell$ contraction & `clamp_min(1e-6)` std singularity guard. | Pure-`Int` `S90` theorems contain zero minibatch SGD dynamics or non-linear attention grokking phases (`x/y mod 97`). |

---

## 5. Ranked `EXP-Q111a..d` Proposals (`SOP-22`, Pure-$\mathbb{Q}$ `SMITH_ORDER_VALIDATED_PASS`)

All scores computed strictly in `fractions.Fraction` (`EV = p * gross`, `Smith = EV / cost`, zero floats) and validated descending by `tools/forward_unlock_explorer.validate_smith_priority_order`:

| Rank | Queue ID (`Lane`) | Title, Unlock Class, & Novelty | `p` / `gross` / `EV` / `cost` (`Q`) | Smith `EV/cost` (`Dec`) | Concrete Protocol, Matched Controls, & `KILL_IF` |
|---:|---|---|---:|---:|---|
| **1** | **`EXP-Q111a`** *(CPU-ONLY)* | **Pure-`Init` `Lean 4.36.0` + `Fraction` Audit of ANNA Rank-1 Collapse, `EpiJEPA` Log-Det Complement, & `offset_share` Gate** (`U-2, U-4` · `N1/N2`, `exact`) | `21/25` / `33/2` / `693/50` / `2/1` | **`693/100`** (`6.9300`) | **Protocol:** Zero-Mathlib `Lean 4.36.0` + `3x -I` `Fraction` suite certifying: (`a`) cleared-integer identity $\|\hat{z}_a-\hat{z}_b\|^2 = 2(1-\langle\hat{z}_a,\hat{z}_b\rangle)$ & `JKO` Dirichlet decay (`S37`); (`b`) explicit integer witness of BatchNorm+$L_2$ Rank-1 Antipodal Collapse ($\mathcal{L}_{\mathrm{ANNA}}=0$, $\mathrm{rank}=1$) vs `TC` offset collapse (`offset_share -> 1`); (`c`) proof `EpiJEPA` $\det(I+\eta W^\top W)$ separates rank-1 vs full-rank (`S218` SPD Gram); (`d`) `S90` `nafis` septal cutoff vs global leak. **Controls/`R5`:** `TC` offset mutant + rank-1 mutant (`100%` `aletheia mutate` kill). **`KILL_IF`:** Any axiom/`sorryAx`, `3x -I` drift, `<100%` `R5`, or missing rank-1 zero-ANNA-loss witness. |
| **2** | **`EXP-Q111b`** *(CPU-First -> GPU `K-06`)* | **Batch-Scaled `ANNA + EpiJEPA` Log-Det Hybrid on Modular Grokking & Asymmetric Fields** (`U-1, U-3` · `N1/N2`, `exact+sampled`) | `19/25` / `20/1` / `76/5` / `5/2` | **`152/25`** (`6.0800`) | **Protocol:** (`1`-CPU) `3x -I` `Fraction` check of $k_\ell/|P|$ batch-ratio scaling & `EpiJEPA` QR-ridge conditioning; (`2`-GPU `<4 GiB`) Pit `ANNA + EpiJEPA` against `ANNA`, `UFO`, `WD-only`, and random-$k_\ell$ null (`CS-08` FLOP-matched, `5` seeds) on $x/y \bmod 97$ (`wd=0.0, 0.03`) and `cat.png` (`0.4437` sym) + asymmetric targets. **`KILL_IF`:** CPU conditioning gate fails; OR GPU `ANNA+EpiJEPA` fails to prevent rank collapse and trails `ANNA` on MLP grokking or exceeds unregularized MSE by `> +15%` on asymmetric targets (`p < 0.05`). |
| **3** | **`EXP-Q111c`** *(CPU-ONLY)* | **`MaleCNS` `FLM` Passive-Wiring Null vs. `Track S162` Dale-Signed Recurrent BP & Hashimoto `B_NB` Audit** (`U-4, U-5` · `N1`, `exact`) | `41/50` / `25/2` / `41/4` / `2/1` | **`41/8`** (`5.1250`) | **Protocol:** Pure-`Fraction` `3x -I` cross-audit comparing passive linear readouts over unsigned `flm`-style reservoirs (`W6_u`, `W8_u`, `20` Maslov-Sneppen seeds) vs Dale-signed `6x6` CX recurrent BP (`gamma* = 0.8726`) & non-backtracking `tr(B_NB^3)` (`98.60%` neg 3-cycles), plus auditing `nftechie/flm#1` anatomical I/O interfaces against `S102` Schur shadow (`0.1355`/`0.7541`). **`KILL_IF`:** `3x -I` drift, `<100%` `R5` Dale-sign kill, or passive linear readout shows `> 5%` structural separation vs Maslov-Sneppen nulls contradicting `flm`. |
| **4** | **`EXP-Q111d`** *(CPU-First -> GPU `K-06`)* | **`ANNA` Spherical `kNN` + `AAG` Assignment Regularization on `SiliLoop` & `SiliQuant` QAT** (`U-1, U-5` · `N1/N2`, `exact+sampled`) | `3/5` / `16/1` / `48/5` / `5/2` | **`96/25`** (`3.8400`) | **Protocol:** (`1`-CPU) `3x -I` `Fraction` test of `Had.16.3`/`Block-H4` codebook dispersion under BatchNorm+$L_2$ preconditioning vs unwhitened `RTN`; (`2`-GPU `<6 GiB`) Test lightweight `ANNA` (`k=32->4`, $\lambda=0.05$) + `EpiJEPA` floor on `SiliLoop` (`K=2..3`) & `Block-H4` QAT vs unregularized & shuffled-neighbor (`no_knn`) controls (`3` seeds). **`KILL_IF`:** CPU fails spherical dispersion reduction; OR GPU `ANNA` QAT degrades `WT2 PPL > +0.15` or fails `>= +0.5 pp` loop consistency over shuffled-neighbor null. |

---

## 6. Verification Ledger

- `scratch/WAVE27_CLUSTER_C_DAG.json`: `55` nodes, `69` edges, Kahn `topo_visited = 55`, `cycle_free_verified = true`, `SMITH_ORDER_VALIDATED_PASS`, `SHA-256 = d2ce7612542938374d8fe10cfc95441124b4025d20c97403ebd39ed675965820`.
- `SOP-19` / `SOP-16` / `SOP-22`: Executed `portal_ingest_interpose.py` (`3/7` core, `6/7` full sub-probe), `epistemic_web_indexer.py --interpose`, and `forward_unlock_explorer.py --live-wave22` (`149` paths, `40` Law-5 rejections); manual audit completed for all `7/7` pillars.
- `aletheia audit-check`: Both deliverables audited independently (`--safety-scan --include-host-hygiene --strict-ancestors`, `0` `unix_home_path` leaks, `0` CRLF, `0` safety findings).
