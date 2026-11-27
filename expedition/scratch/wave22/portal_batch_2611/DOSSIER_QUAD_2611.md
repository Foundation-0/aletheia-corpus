# Wave-22 Quad Portal Dossier (`Portals 203–206`): Full-Text Excavation, Recursive `SOP-18` GH/HF Graphs, `CS-28` Interpose Closure, & `EXP-Q54a..d` Operator Specs

- **Portal Batch:** `Portals 203–206` (`arXiv:2611.33102v2`, `arXiv:2410.23244v3`, `arXiv:2611.30325v1`, `arXiv:2611.33158v2`)
- **Primary Sources Audited:** Full `arxiv.org/html/<id>` (HTTP 200 across all 4 papers, zero CAPTCHA bypass), `https://omniact.github.io/`, live public GitHub & Hugging Face API trees/commits/JSON results (all `isPrivate == false` / `private == false`), and cycle-safe [`nested_link_graph.json`](nested_link_graph.json) (`45` nodes, `41` tree edges, `10` cross-links, `0` cycles, `23` public GH repos, `17` public HF artifacts).
- **Turn-0 `CS-28` Interpose Tooling:** [`tools/portal_ingest_interpose.py`](../../../tools/portal_ingest_interpose.py) (`SHA-256 = 8c505ba483f9c2dd7a370c5121f42aef7d93715a821c91cb1f68b54570334a88`, `3x -I PASS`, `aletheia audit-check --safety-scan --strict-unseeded PASS`).
- **Scope & Telemetry Policy:** `CPU_ONLY_EXCAVATION_NO_NEW_GPU_RUNS`; `WEIGHTS=0`; `UNCONTROLLED_LAPTOP_NOT_CLAIMED`. All numbers below come verbatim from audited HTML/code/JSON sources.

---

## 1. Portal 203 (`arXiv:2611.33102v2`): *Reinforcement Learning Can Be Recovered From Its Own Rollouts*

- **Authors & Affiliations:** Jiayi Sheng, Jingwen Gu, Guanning Zeng, Zhaoyi Zhou, Fahim Tajwar, Andrea Zanette (Carnegie Mellon University), Jingwen Gu (UIUC), Stefano Viel (Tufa Labs), Qianqian Wang (Harvard); `25 Nov 2026`.
- **Live GH/HF Portfolio (`isPrivate=false`):**
  - **`JingwenGu/MaxRL_Data_Reuse`** (`main @ 762457300e`, pushed `2026-09-23`, `0` stars, `1` branch, `0` open PRs) — actual rollout-replay experimental codebase (`maze/sft.py`, `maze/sft_*.sh`, `verl/cifar10_experiments/rollout_sft.py`, `imagenet/rollout_sft_script.sh`).
  - **`tajwarfahim/maxrl`** (`main @ 7197bbb46a`, `224` stars, `arXiv:2602.02710` ICML 2026 Oral), **`Zanette-Labs/MaxRL`** (`master @ 8bafaa9cf0`, `1` star), **`Zanette-Labs/TailRL`** (`19` stars), **`Zanette-Labs/mplm`** (`11` stars, COLM 2026 Outstanding Paper), **`Zanette-Labs/speed-rl`** (`18` stars).
  - **HF (`max-rl`, `ftajwar`, `guanning-ai`, `tokenintelligence`, all `private=False`):** `max-rl/{maxrl,grpo,rloo}_qwen3_1p7B_base_polaris_rollouts`, `max-rl/{maxrl,grpo,rloo}_knk_3_12_rollout1000`, `max-rl/knk_3_12_final_policy_step1000_rollouts`, `max-rl/grpo_acecode87k_rollout1000`, `max-rl/maze_17x17_diverse_1.3m`, `ftajwar/qwen3_{1.7B,4B}_Base_MaxRL_Polaris_1000_steps`, `guanning-ai/smollm2_0.3B_MaxRL_gsm8k_1000_steps`, `tokenintelligence/maxrl_full_training_outputs_gsm8k_bz256_ns64`.

### 1.1 Exact Mechanism: Baseline Divergence vs. Maximum Likelihood Replay
1. **Why Offline RL Replay Collapses (`§3.1`, Eqs. 1–3):** Online policy-gradient methods (`REINFORCE`/`RLOO` $w_t=1$, `GRPO` $w_t=1/\sqrt{p_t(1-p_t)}$, `MaxRL` $w_t=1/p_t$) rely on the zero-mean on-policy score identity $\mathbb{E}_{y\sim\pi_t}[\nabla\log\pi_t(y\mid x)] = 0$. When replaying archived batches $D_t \sim \pi_t$ at a drifted replay policy $\hat{\pi}_t \ne \pi_t$, the score mean no longer vanishes, turning Eq. (2) into ascent on
   $$w_t(x)\,p_t(x)\Bigl[-\mathrm{KL}(\pi_t^+\,\|\,\hat{\pi}_t) + \mathrm{KL}(\pi_t\,\|\,\hat{\pi}_t)\Bigr].$$
   The positive baseline term **actively pushes $\hat{\pi}_t$ away from $\pi_t$**, causing multi-order-of-magnitude KL explosion and `pass@1 -> ~0` collapse on `MATH-500` (`Qwen3-1.7B-Base`) and `GSM8K` (`SmolLM2-360M-Instruct`), which truncated token-level IS ($\rho_{ij,l} = \min(\hat{\pi}_t/\pi_t, C)$) and score centering (`arXiv:2609.20807`) only delay or partially mitigate.
2. **Maximum Likelihood Replay (`§3.2`, Eqs. 4 & 11):** Starting from the **same base model $\hat{\pi}_0 = \pi_0$**, take **1 SFT update per archived batch $D_t$ in chronological order** over **ALL rollouts (correct and incorrect, zero reward labels)**:
   $$\mathcal{L}_{\mathrm{SFT}}(\hat{\pi}_t; D_t) = -\frac{1}{N_t}\sum_{i,j}\sum_{l=1}^{|y_{ij}|} \log \hat{\pi}_t(y_{ij,l}\mid x_i, y_{ij,<l}),$$
   whose population limit minimizes $\mathbb{E}_{x\sim\rho}[\mathrm{KL}(\pi_t(\cdot\mid x)\,\|\,q(\cdot\mid x))]$ — directly opposing the divergent baseline term of Eq. (3).

### 1.2 Exact Recovery Ratios & Role of Rejected/Negative Rollouts (`Table 5`, `§3.2–3.4`, `App. B`)
| Setting / Schedule | Benchmark | Replay Metric | Base Gap ($\epsilon$ of $\pi_0$) | Online RL Match | Source |
|---|---|---|---|---|---|
| Chronological full archive (`1,000` steps) | `Qwen3-1.7B` `MATH-500` | $\epsilon_{\mathrm{traj}}=0.002$, $\epsilon_{\mathrm{end}}=0.004$ | `0.055` / `0.079` | `~0.4 pp` | Table 5(a) |
| Chronological full archive (`1,000` steps) | `Qwen3-1.7B` `AIME25` | $\epsilon_{\mathrm{traj}}=0.011$, $\epsilon_{\mathrm{end}}=0.007$ | `0.025` / `0.042` | `~0.7 pp` | Table 5(a) |
| Chronological full archive (`1,000` steps) | `Qwen3-1.7B` `GPQA-Diamond` | $\epsilon_{\mathrm{traj}}=0.004$, $\epsilon_{\mathrm{end}}=0.004$ | `0.043` / `0.059` | `~0.4 pp` | Table 5(a) |
| Chronological full archive (`1,000` steps) | `Qwen3-1.7B` `KnK` | $\epsilon_{\mathrm{traj}}=0.006$, $\epsilon_{\mathrm{end}}=0.003$ | `0.490` / `0.719` | `~0.3 pp` | Table 5(a) |
| Chronological full archive (`1,000` steps) | `Qwen3-4B` `MATH-500`/`AIME25`/`GPQA` | $\epsilon_{\mathrm{end}} = 0.004 / 0.013 / 0.008$ | `0.068 / 0.060 / 0.050` | `0.4–1.3 pp` | Table 5(a) |
| **Last-step only (`m=1`, `0.1%` rollouts = `4,096`)** | `Qwen3-1.7B` `MATH-500`/`AIME25`/`KnK` | $\epsilon_{\mathrm{end}} = 0.007 / 0.008 / 0.009$ | `0.079 / 0.042 / 0.719` | **`< 1 pp`** (`200–500` updates) | Table 5(b) |
| Subset of step 1000 (`100` updates) | `MATH-500` / `Minerva` | `2048` rollouts (`0.708 vs 0.709`); `64` rollouts (`<=0.006` gap) | — | `64/4,096` on Minerva! | App. B.3 |
| Last-`m` steps (`420` updates) | `SmolLM2-360M` `GSM8K` | `m=1`: `0.052`, `m=5`: `0.030`, `m=50`: `0.009` | `0.226` | Needs `m=50` window | Fig. 8, Table 5(b) |
| All vs Last-`k` (`8000` updates) | `17x17 Maze` (`MaxRL`) | All: `0.238`, `m=1`: `0.157`, `m=10`: `0.247` | — | `0.252` online (`m=10` suffices) | App. B.4 |
| All epochs (`1..20`, ResNet-50) | `ImageNet` (`K=1024`) | ML replay: `0.56` `pass@1` (`<=0.01` for $k\ge 16$); Offline MaxRL `<=0.006` | — | `0.60` (`Offline REINFORCE` `-0.046`) | App. B.4 |
| Multi-specialist data composition (`Polaris+KnK`) | `All Math` / `KnK` (`pass@1`) | `46.4–46.9` / `68.0–68.8` (beats `TIES` `46.1/64.1`, `TaskArith` `45.5/54.3`, `Avg` `45.4/30.2`) | `36.2` / `2.1` | Specialists: `46.4` / `69.7` | Table 6–7 |

- **Role of Rejected / Negative vs. Positive Rollouts (`§3.2`, `B.4`, `MaxRL_Data_Reuse`):** On LLMs (`Polaris-53K`, `KnK`, `GSM8K`) and `17×17 Maze`, ML replay uses **all unfiltered rollouts (keeping rejected/negative traces)** and outperforms/stabilizes without rewards because $D_t \sim \pi_t$ preserves the full conditional distribution and avoids baseline divergence; ordering is critical (`chronological < shuffled < reverse` endpoint error, `Fig. 6–7`). By contrast, on discrete-label ImageNet (`rollout_sft.py` docstring), `correct_only` collapses to weighting images by $p_t(x)$ (`Offline REINFORCE`, trailing by `-0.046` at large $k$), whereas `conditional-expectation` $n_{\mathrm{correct}}/\hat{p}$ equalizes per-image contribution and keeping all rollouts matches within `0.01` for $k\ge 16$. Also generalizes across `MaxRL`, `GRPO`, and `RLOO` (`Fig. 13`).
- **`CS-08` Compute Parity Audit:** ML replay does **not** eliminate initial online RL discovery compute (`4.096M` rollouts + verifier evaluations for `T=1,000` steps). What it slashes is **reproduction/transfer/composition compute**: endpoint replay on `m=1` consumes `0.1%` of distinct rollouts (`4,096` vs `4.096M`), **`0` autoregressive rollout generation**, **`0` verifier calls**, and **`0` frozen reference forward passes** (though note `m=1` performs `200` SFT gradient passes over those `4,096` rollouts, and assumes identical initialization $\pi_0$ or shared tokenizer for cross-model `1.7B -> 0.6B` transfer).
- **Synergy (`2611.32606` RCI + `2509.24372v3` ES + `aletheia-corpus`):**
  1. **`2611.32606` (RCI):** Explains why training `G1/G2` on the immediate predecessor generation's verified collective turns (`SplitBench` `+0.192/+0.268` vs $G_0$ control) succeeds while $G_0$ replay stalls, and provides `§4.1` token-balanced data-space specialist composition (`w_m` scaled by tokens, not sample counts).
  2. **`2509.24372v3` (ES at Scale):** ES uses forward-only `2PL` perturbations (`temperature=0.0`) to find a heat-kernel-smoothed distribution $\pi_T$ without saving gradients; archiving ES's late-step population rollouts `{y_n(theta_T + sigma*eps_n)}` lets a distinct/quantized student recover ES's discovered behavior in data space (`EXP-Q54a`).
  3. **`Foundation-0/aletheia-corpus` (`6,442` files):** Contains chronological swarm transcripts (`seq #1..#4268`). **Law-4 Warning:** Because `aletheia-corpus` mixes `PASS` tracks with intermediate `NEEDS-FIX` remediation traces, unfiltered ML replay would absorb unverified bugs unless verifier/ratchet-gated (`AUDIT_LOG` + Portal 205 VOPD `EXP-Q54c`).

---

## 2. Portal 204 (`arXiv:2410.23244v3`): *Very Fast Bayesian Additive Regression Trees on GPU* (`bartz`)

- **Author:** Giacomo Petrillo (Independent / formerly DISIA, University of Florence; `Gattocrucco`), with `bartz` co-contributor Miaoqing Yu (`07 Nov 2026`).
- **Live GH Portfolio (`isPrivate=false`):**
  - **`bartz-org/bartz`** (redirected from `Gattocrucco/bartz`, `102` stars, `8` forks, `MIT`, branches `main @ 0cb2553c2a` & `misc-maint @ 586e80e45b`, open draft PR `#241` *Misc backlog*).
  - **`Gattocrucco/bart-gpu-article`** (`main @ 46fb46051c`, Zenodo `10.5281/zenodo.24033756` / `23932737`), **`bartz-org/rbartpackages`**, **`Gattocrucco/bart-gp-article`** (`arXiv:2410.20289`), **`Gattocrucco/lsqfitgp`** (`11` stars), **`Gattocrucco/bls-missbart`** (open PR `#1`), **`Gattocrucco/uncertainties-cpp`** (`6` stars), **`Gattocrucco/estatic`**.

### 2.1 Exact GPU Data Structures & Bit-Packed Memory Layout (`§3`, `App. B`, `bartz-org/bartz` Source)
| Structure / Module | Layout & Dtype Packing | Footprint / Complexity | Hardware Mechanism |
|---|---|---|---|
| **Branchless Heap (`src/bartz/grove/_grove.py`)** | `var_tree`, `split_tree` (`2^D` = `32` @ `D=5`; index `0` unused, `split==0` marks leaf/unused); `leaf_tree` (`2^D` via right-child chain-index `node >> popcount(~node & (node-1)) >> 1`) | `<= 224 B/tree` (`App. B` `7*2^D` bound for $p>256$, `uint8` split, `uint16` var, `fp16` leaf vs `32 B/node` linked C++ / `64 B/node` R `BART`) | Eliminates pointer chasing & dynamic control flow for XLA static tracing |
| **Quantized Predictors (`§3`)** | Cutpoint bin indices in `uint8` (`<= 255` splits, `100` default) | **`n * p` bytes** total on GPU | Keeps full predictor matrix resident in GPU HBM |
| **Leaf Indices Cache (`_state.py:Forest`)** | `leaf_indices`: `minimal_unsigned_dtype` (`uint8` for $D \le 7$) `[chains, num_trees, n]` + deferred `to_prune` flags | **`n * num_trees` bytes/chain** (`2–3x` speedup over re-traversal) | GROW $\supset$ current $\supset$ PRUNE avoids proposal overlap |
| **SWAR Bit-Packed Count (`_reduction.py:PopcountReduction`)** | Packs `lanes = 32 // bits` indices per `uint32` word via `lax.bitcast_convert_type`, evaluates `flags = ~(((diff & low) + low) | diff | low)`, calls `lax.population_count(flags)` in `_POPCOUNT_CHUNK=32` chunks | `4x` (`uint8`) or `2x` (`uint16`) counts per 32-bit word (`CPU` branch of `AutoOneHotOrPopcountReduction`) | Exact SWAR + hardware POPCNT; GPU uses `AutoOneHotReduction`/`AutoBatchedReduction` (`beta_sm=48.0 * n_sms * m**(-0.4)`) |
| **Dyadic Leaf Quantization (`_state.py:489`, `_step.py:315`)** | Power-of-two `leaf_unit` / `resid_eff_scale`, snaps leaves to multiples of `eps(resid_dtype) * 2**leaf_quantization` | Bounds residual random-walk drift (`~1e-7 * sqrt(n_tree)` in `fp32`; enables `fp16` residuals) | Exact dyadic exponent alignment |

### 2.2 Speedup, Accuracy & RTX-Class Scaling (`Table 1–2`, `App. F`, `bart-gpu-article` JSONs)
- **Single-Iteration Timings (`p=100, n_tree=200`):**
  - `Apple M1 Pro` CPU (`n=1,048,576`): `dbarts = 1.3449 s/iter` vs `bartz CPU = 0.2410 s/iter` (**`5.58x`**) vs `bartz RTX PRO 5000 Blackwell = 0.004675 s/iter` (**`287.7x` vs `dbarts`**, `51.5x` vs `bartz CPU`).
  - Large-$n$ Scaling (`RTX PRO 5000 Blackwell`): at `n=8,388,608`, `bartz GPU = 0.01960 s/iter` vs `M1 Pro CPU = 1.86995 s/iter` (**`95.4x` GPU/CPU**, reaching **`100x` GPU/CPU** & **`~500x` vs `dbarts`** at $n \gtrsim 10^7$; runs up to $n=67,108,864$ at `0.1893 s/iter`!). vs GPU `XGBoost` at `n=16,777,216`: `0.03912 s` vs `8.0640 s` (**`206.1x` per-iter**).
- **Full-Run End-to-End (`2000` MCMC iters vs `XGBoost`, `Table 1–2`):** `bartz` (`200` trees) is `46x` slower than `XGBoost` (`100` trees) on `higgs` (`10.99M × 28`: `74.1 s` vs `1.62 s`, RMSE `0.417` vs `0.414`), `50–80x` slower on `electricity`/`radar`/`zurich`, better RMSE on `poker` (`0.116` vs `0.32`), and **only `3.8x` slower on high-$p$ simulated (`3.99M × 1000`: `42.6 s` vs `11.09 s`)** where `bartz-2000` beats `xgboost-es` on RMSE (`0.601(3)` vs `0.621(2)`).
- **RTX-Class Scaling & Limits (`App. F`, `README.md`):** GPU crossover starts at $n > 10^4$; RTX PRO 5000 transitions from constant launch-overhead (`~2.2 ms`) to linear scaling around $n \approx 10^6$ due to the **tree-serial residual scan** (steps 5–8 of `§3`). On 8 GiB consumer GPUs (e.g., RTX 3080 `sm_86`), peak VRAM (`22.0–23.8 GB` at `p=1000` or `2000` trees on `higgs`) forces smaller $n$/$p$/$n_{\text{tree}}$ or dropping `leaf_indices` cache (`2–3x` slower), bounding high-$p$ GPU speedups to `25–50x`; `bartz` also lacks scalable inference of $n_{\text{tree}}$.
- **Synergy (`SiliKernels` + `OptiFab`/`SiliQuant` -> `EXP-Q54b`):**
  1. **`SiliKernels` (`sm_86`):** `bartz`'s `AutoOneHotOrPopcountReduction` disables `PopcountReduction` on CUDA because XLA:GPU prefers fusing one-hot mats (`O(n * size)`), whereas `SiliKernels` (`aletheion_sm86_ptx_foundry.cu`) already achieves `643.29 Gw/s` zero-spill `1 LOP3 + 5 POPC` `[16,11,4]` syndrome verification (`0.4%` overhead). Packing `D<=5` `leaf_indices` directly into `uint32` words inside a custom `sm_86` `lop3.b32 + __popc + __shfl_down_sync` kernel can test fusing bit-packed leaf counting and residual scatter without HBM one-hot bloat, while `bartz`'s `leaf_quantization` dyadic invariance (`resid_eff_scale`) mirrors `Al-Kāshī`/`SiliQuant` power-of-two scale folding.
  2. **`OptiFab` & `SiliQuant` Surrogates:** Provides zero-tuning, UQ-calibrated (`50%` credible intervals, BCF, missingness) surrogate modeling over mixed discrete/continuous `OptiFab` (`12`-margin design space) & `SiliQuant` config sweeps (`n ~ 10^3–10^6`), noting honestly that for small $n < 10^4$ CPU `bartz` or `Gattocrucco/lsqfitgp` GP beats GPU!

---

## 3. Portal 205 (`arXiv:2611.30325v1`): *Verifiable On-Policy Distillation* (`VOPD`)

- **Authors & Affiliations:** Juntong Shi, Stefano Ermon, Jure Leskovec (Stanford University), Minkai Xu (Google DeepMind); `23 Nov 2026`.
- **Live GH/HF Portfolio (`isPrivate=false`):**
  - **`juntongshi48/VOPD`** (`main @ 21c6c15b4c`, `5` stars, `0` open PRs) — **currently a code-pending `README.md` placeholder** (*"Our code will be released soon!"*), requiring clean-room implementation directly from Paper Eqs. (6)–(18) & Alg. 1.
  - **`juntongshi48/TC-OPD`** (`main @ 050b24f29a`, Teacher-Contrastive OPD built on **`RUCBM/G-OPD`** `302` stars `arXiv:2602.12125`), **`juntongshi48/poe-bridge`** (`7` stars, ICML 2026).
  - **HF Benchmarks (`private=False`):** `AI-MO/aimo-validation-aime`, `AI-MO/aimo-validation-amc`, `opencompass/AIME2025`.

### 3.1 Exact VOPD Loss, Verifier Projection & Adaptive Extrapolation (`§3–4`, Eqs. 1–18)
1. **Common Implicit-Reward Space:** Given student $p_\theta$, frozen teacher $p_T$, frozen reference $p_{\mathrm{ref}}$ (student init), define token-wise implicit reward $d(s,a) = \log\frac{p_T(a\mid s)}{p_{\mathrm{ref}}(a\mid s)}$ and cumulative trajectory reward $D_i = \sum_{t=1}^{|Y_i|} d(s_{it}, y_{it}) = \log\frac{p_T(Y_i\mid x)}{p_{\mathrm{ref}}(Y_i\mid x)}$ over a student on-policy group $\mathcal{G}_x = \{Y_i\}_{i=1}^n \sim p_\theta(\cdot\mid x)$ (`n=4` default; **no teacher-generated rollouts**).
2. **Verifier-to-Teacher Projection:** Standardize verifier rewards $V_i \in \{0,1\}$ and $D_i$ within group: $A_i^V = (V_i - \bar{V})/\sigma_V$, $A_i^D = (D_i - \bar{D})/\sigma_D$. Projecting $A^V$ onto $\mathrm{span}(A^D)$ gives the empirical Pearson agreement coefficient:
   $$c_x = \arg\min_b \frac{1}{n}\sum_{i=1}^n (A_i^V - b A_i^D)^2 = \frac{1}{n}\sum_{i=1}^n A_i^V A_i^D = \mathrm{Corr}_{\mathcal{G}_x}(V, D) \in [-1, 1], \qquad \sigma_D \widehat{A}_i^V = c_x(D_i - \bar{D}).$$
3. **Full-Vocab Rao-Blackwellized VOPD Loss (`Eq. 17–18`):** Applying the immediate-token approximation and taking conditional expectation over $a \sim p_\theta(\cdot\mid s)$ (where $\bar{D}$ vanishes via $\mathbb{E}_{p_\theta}[\nabla\log p_\theta] = 0$) yields the exact dense objective (approximated on student top-$k=16$ tokens, $\lambda=0.25$):
   $$\ell_{\mathrm{VOPD}}(\theta; s) = D_{\mathrm{KL}}\!\bigl(p_\theta(\cdot\mid s)\,\|\,p_T(\cdot\mid s)\bigr) - \lambda c_x \sum_{a\in\mathcal{V}} p_\theta(a\mid s)\log\frac{p_T(a\mid s)}{p_{\mathrm{ref}}(a\mid s)} \;\equiv\; D_{\mathrm{KL}}\!\bigl(p_\theta(\cdot\mid s)\,\|\,q_x(\cdot\mid s)\bigr) + C,$$
   where the adaptive target is **$q_x(a\mid s) \propto p_T(a\mid s)^{1+\lambda c_x}\, p_{\mathrm{ref}}(a\mid s)^{-\lambda c_x}$**. Positive $c_x$ extrapolates past $p_T$; negative $c_x$ (teacher-verifier conflict) pulls back toward $p_{\mathrm{ref}}$. When $\sigma_V = 0$ (**`~65%` of groups at `n=4`!** `Fig. 4`), VOPD falls back to fixed ExOPD extrapolation $\lambda = 0.25$ (`c_x -> 1`).

### 3.2 Benchmark Deltas (`Tables 1–3`, `DAPO-Math-17k`, 8 Math Benchmarks, `avg@n`)
| Setting (`Teacher: Qwen3-4B-RL-Math`) | Student Base | Teacher | `OPD` | `OPD + GRPO` | `ExOPD` | **`VOPD` ($\lambda=0.25$)** | VOPD Delta vs `OPD` / `ExOPD` |
|---|---|---|---|---|---|---|---|
| **4B Same-Size (`Qwen3-4B`, `140` steps)** | `35.97` | `64.16` | `64.71` | `64.75` | `65.25` | **`66.38`** | **`+1.67` / `+1.13`** (`+2.22` > Teacher!) |
| — `AIME24` / `AIME25` (`4B`) | `20.83 / 20.21` | `72.50 / 62.29` | `69.58 / 65.83` | `71.04 / 63.12` | `70.62 / 66.04` | **`73.33 / 68.12`** | **`+3.75 / +2.29`** vs OPD |
| **Strong-to-Weak (`Qwen3-1.7B`, `160` steps)** | `31.01` | `64.16` | `50.88` | `50.97` | `52.34` | **`53.32`** | **`+2.44` / `+0.98`** |
| — `AIME24` / `AIME25` (`1.7B`) | `12.92 / 13.33` | `72.50 / 62.29` | `50.62 / 40.00` | `49.58 / 42.50` | `52.71 / 41.04` | **`57.29 / 42.71`** | **`+6.67 / +2.71`** vs OPD |

- **Direct Bridges (`SiliQuant` + `HoloSphere-V4/V5` + `aletheia` `EXP-Q42b`):**
  1. **`SiliQuant` Post-Quantization Recovery (`Track S165` `B3b` + `Track S167` `SiliQuant-ES`, `EXP-Q54a`):** On `B3b` (`2.998/3.0053 bpw` `A_16 Block-H4`), the unquantized `FP16` model is a free shared-vocabulary logit teacher $p_T$, pre-recovery quantized weights are $p_{\mathrm{ref}}$, and `SiliQuant-ES` supplies the backprop-free updater! VOPD's $c_x$ detects prompts where quantization noise breaks the unquantized teacher's reasoning path ($c_x \le 0$) instead of blindly forcing `OPD` imitation.
  2. **`HoloSphere-V4/V5` `15.11M` Distillation (`EXP-Q54a`):** Exposes an exact **shared-vocabulary obstruction**: VOPD requires $\mathcal{V}_T = \mathcal{V}_\theta$ (`§6`), which holds between two byte-level `HoloSphere` checkpoints (`FWHT_256 x bent4`) but **fails** when distilling BPE `Qwen` teachers into byte-level `HoloSphere-V4/V5` — where `2611.33102` cross-model ML rollout replay bridges the vocabulary boundary in data space!
  3. **`aletheia` `EXP-Q42b` Prior-Tilt (`Track S160` `q42b_prior_tilt`, `EXP-Q54c`):** Both `EXP-Q42b` (`p_T` additive shift yielding `77` vs `52` on imbalanced cohorts `264 vs 167`) and VOPD's $q_x \propto p_T^{1+\lambda c_x} p_{\mathrm{ref}}^{-\lambda c_x}$ operate on log-odds tilts. Crucially, VOPD's fallback to fixed `ExOPD` $\lambda=0.25$ on **`~65%` zero-variance groups (`n=4`)** blindly extrapolates along $d(s,a)$ without verifier evidence — an adversarial failure surface when $p_T$ is anti-correlated with truth, proving that R5 **must-fail anti-correlation traces ($c_x < 0$)** and variance-gated fallbacks (`c_x = 0` when $\sigma_V = 0$ under anti-correlated prior!) are required.

---

## 4. Portal 206 (`arXiv:2611.33158v2`): *OmniAct: One Policy, One Million Embodiments*

- **Authors & Affiliations:** Xiang Fan, Yuheng Wang, Jiayuan Yan, Bohan Fang, Wisdom Oluchi Ikezogwo, Ainaz Eftekhar, Zhongzheng Ren (UW/UNC), Max Argus (AI2), Jiafei Duan (NUS), Ranjay Krishna (UW); `25 Nov 2026`.
- **Live GH/HF Portfolio (`isPrivate=false`):**
  - Project: `https://omniact.github.io/`; **GH:** **`worldio/omniact`** (`master @ 52f73b0c85`, `3` stars), **`worldio/omniact-molmospaces`** (`master @ 8503ffe82c`), **`worldio/wods`** (`master @ b71e055735`), **`worldio/droid_deploy`** (`master @ 8eac202d96`), **`worldio/openyam_deploy`** (`master @ d34239ff6d`), upstream **`allenai/molmospaces`** (`main @ 1718261980`, `533` stars, `4` open PRs).
  - **HF (`private=False`):** **`xiangfan00/omniact`** (`a4b46b33e0`, `omniact_520k.pt`).

### 4.1 Morphology Representation, $10^6$-Robot Scaling Law, & Zero-Shot Transfer (`§2–3`, `worldio/omniact` Source)
- **Scene-Grounded Kinematic Graph (`§2.1`, `model.py`, `joint_types.py`, `dataset.py`):**
  - Right-aligned `MAX_NODES = 12` slots ($N \in \{10,11,12\}$), types $\tau_n \in \{\mathrm{terminal}=0, \mathrm{revolute}=1, \mathrm{prismatic}=2, \mathrm{TCP}=3\}$.
  - Camera-frame metric 3D grounding $G_{n,v} = (g^{\mathrm{center}}_{n,v}\in\mathbb{R}^3, g^{\mathrm{axis}}_{n,v}\in\mathbb{R}^3, g^{\mathrm{pose}}_{n,v}\in\mathbb{R}^9)$ via `se3_to_pose9` (`rot6d` columns via Zhou et al. Gram-Schmidt $\oplus\ t\in\mathbb{R}^3$), encoded by `fourier_encode(XYZ * 256.0)` + shared view embedding `e_view`, centered proprioception $p_n = \kappa_n(q_n - c_n)$ (radians / decimeters `METERS_TO_DECIMETERS=10.0`), plus **Graphormer shortest-path distance (`max_spd=8`) additive attention bias** across `node<->node`, `action->node`, `action<->action`.
  - **Variable-DoF Flow-Matching Policy (`§2.2`, `0.4B` total: `SigLIP2` + `Qwen2.5-VL` + `300M` DiT):** Predicts `31`-step chunks (executing `8` steps) of node-aligned relative joint motions + TCP `pose9` updates under valid-dimension mask $M$.
- **Procedural $10^6$-Embodiment Generation & Scaling Law (`§2.3`, `§3.5`, `Table 1, 6`):**
  - Sampled `1,000,000` deterministic seed URDF/MuJoCo manipulators; `84.4%` fail self-collision and `97.5%` of survivors fail IK grasp checks (`0.016%/0.299%/0.653%` net pass rates for `6/7/8-DoF`), yielding **`800,196` feasible embodiments** and **`1,029,605` trajectories** (`150.4M` frames, `2,740 h`) in `MolmoSpaces`.
  - Scaling (`Table 6`, `500`-step `OmniAct-Bench`): `100%` (`800K`) = **`63.0%`** $\to$ `1/2` (`400K`) = `-6.5 pp` (`56.5%`) $\to$ `1/8` (`100K`) = `-26.8 pp` (`36.2%`); removing scene-grounded kinematic graph drops `-5.1 pp` overall (and collapses out-of-distribution `OpenYAM`); removing exocentric views drops `-41.9 pp` total.
- **Zero-Shot Transfer Metrics (`Tables 2–5`):**
  - `OmniAct-Bench` (`2,000` unseen-embodiment & unseen-scene episodes, `500` steps): **`63.0%`** vs `UMI (all views) 57.9%`, `UMI-on-Air 21.4%`, `π_0.5-DROID 17.8%`, `MolmoAct2-DROID 14.7%`, `DreamZero 10.0%`, `MolmoAct2-YAM 4.4%`; vs `GPT-6 Astra`: **`64.7%`** vs `41.1%` (`500` steps) / `54.8%` (`1,000` steps).
  - `MolmoSpaces` Franka (`2,622` full-scene episodes): **`69.1%`** vs `MolmoBot 63.0%`, `π_0.5 28.2%`, `MolmoAct2 22.5%`.
  - Real Physical Arms (`Table 5`, `20` setups each): Franka **`14/20`** (`MolmoAct2 14/20`, `DreamZero 15/20`); unseen **OpenYAM + unseen fine-tip flange gripper** (`98.9th` percentile distance to nearest training arm): **`13/20`** vs `MolmoAct2-BimanualYAM` `7/20` (**`1.86x`**, and `0/20` or `N/S` for all other baselines; **`27/40 = 68%`** overall).

### 4.2 Strict Law-5 Bridges (`OptiFab`, `MaleCNS S102/S162`, & `continuum`/`HoloSphere` -> `EXP-Q54d`)
| Internal System | Exact Structural Mapping (Stage A/B) | Exact Obstruction / Failure Mode (Law 5 Honesty) |
|---|---|---|
| **`aska-physical/optifab`** (v0.3.3 `12`-margin Weft gate) | Map `OmniAct` morphology parameters (reach, link mass, stiffness, damping, actuator limits) into `OptiFab`'s certified limit-state vector $m_i \le L_i$ (`0.1989` reserve) + `bartz` UQ surrogate (`EXP-Q54b`) to replace `99.4–99.98%` blind Monte Carlo URDF rejection with certified morphology co-design. | `OmniAct` hardcodes `MAX_NODES = 12` right-aligned slots with learned `id_embed` over acyclic open kinematic chains; cannot represent cyclic closed trusses (`funi-frame`) or $>12$-DoF bodies without replacing `e_slot` with pure topological invariants. |
| **`Track S102` / `Track S162` MaleCNS** (`6×6` CX `gamma*=0.8726`, `B_NB`) | Compare MaleCNS's signed directed `L_sigma` + cavity-excluded Hashimoto `B_NB` (`tr(B_NB^2)=0`, `98.60%` negative-feedback 3-cycles stabilizing loopy sensorimotor rings) against `OmniAct`'s kinematic graph attention bias. | `OmniAct`'s Graphormer bias uses **unsigned symmetric undirected `SPD`** on an **acyclic tree** (`0` loops, `0` Dale signs, open-loop `8`-step action chunking); transfer requires introducing signed antagonist/limit constraints and non-backtracking feedback across closed kinematic loops / contact cycles. |
| **`continuum` & `HoloSphere`** (`SU(2) ≅ S^3` `float4` covariant transport) | Replace `OmniAct`'s camera-frame `rot6d` (`se3_to_pose9`) + `V`-duplicated non-equivariant `fourier_encode(XYZ)` tokens (`N*V`) with `HoloSphere`'s $SU(2)$ quaternion spinors (`float4`) and covariant parallel transport $L(\Pi_i^{-1}\Pi_j)$, making attention **exact $SO(3)$ gauge-equivariant** across views without `V`-fold token duplication. | Pure relative $SO(3)$ invariance drops global gravity-vertical alignment (`z`-axis up), so `continuum`/`HoloSphere` fiber-bundle lifting must preserve a vertical $S^2$ base direction (Hopf fiber $S^1 \hookrightarrow S^3 \to S^2$) while gauging out camera azimuth/view extrinsics. |

---

## 5. `CS-28` Interpose Verification & Registered `EXP-Q54a..d` Queue (`SOP-12`)

- **Live `tools/portal_ingest_interpose.py` (`8c505ba483f9...`) Verification (`3x -I` bit-identical + `aletheia audit-check --safety-scan --strict-unseeded PASS`):**
  - `2611.33102`: `4/7` (`architecture_silicon`, `bio_connectome`, `optimization_quantization`, `verification_swarm`), `3x-I = e7fab9a6cd46a932`
  - `2410.23244`: `0/7 -> 2/7` (`optimization_quantization` [`bayesian_surrogate_tree_mcmc`], `architecture_silicon` [`gpu_tree_mcmc_swar_kernel`]), `3x-I = 58343c9994a4089e`
  - `2611.30325`: `3/7 -> 4/7` (`verification_swarm`, `architecture_silicon` [`student_distillation_transfer`], `bio_connectome`, `optimization_quantization`), `3x-I = ea6f2a99cc4f0ae3`
  - `2611.33158`: `0/7 -> 2/7` (`physical_engineering` [`kinematic_morphology_control`], `bio_connectome` [`sensorimotor_embodied_topology`]), `3x-I = deb9f5774cea5d0d`
  - Regression (`2509.24372`): `5/7` unchanged (`3x-I = 4725a30d8dcf4f48`).

- **Queued Experiments (`cartography/EXPERIMENTATION_QUEUE.md` & `verification/AUDIT_LOG.md`):**
  1. **`EXP-Q54a` (`SiliQuant` + `HoloSphere-V4/V5`):** Head-to-head post-quantization recovery on `3.0 bpw` `A_16 Block-H4` `B3b` (`Qwen2.5-0.5B/1.5B`) & `HoloSphere-V4` `15.11M` distillation comparing `SiliQuant-ES` (`Track S167`), chronological ML rollout replay (`2611.33102` on `max-rl` / ES rollouts, testing byte-level cross-vocab transfer vs shared-vocab), and clean-room `VOPD` ($\lambda=0.25$) against `OPD` & `ExOPD` under strict `CS-08` FLOP/VRAM accounting.
  2. **`EXP-Q54b` (`SiliKernels` + `OptiFab`):** Pure-$\mathbb{Q}$ & Ampere `sm_86` PTX audit of `bartz`'s `PopcountReduction` (`SWAR` `uint32`-packed `leaf_indices` counting via `1 LOP3 + 5 POPC` + warp shuffle vs JAX `AutoOneHotReduction`) + dyadic `leaf_quantization` residual-drift theorem + `bartz` UQ surrogate benchmark on `OptiFab`/`SiliQuant` sweep regimes ($n \in [10^2, 10^6]$ with explicit $n < 10^4$ CPU/GP crossover guard).
  3. **`EXP-Q54c` (`Foundation-0/aletheia`):** Exact pure-$\mathbb{Q}$ & `Lean 4.36.0` (`0` Mathlib/`sorry`/`Classical.choice`) theorem unifying VOPD's adaptive log-odds tilt $p_T^{1+\lambda c_x} p_{\mathrm{ref}}^{-\lambda c_x}$ with `EXP-Q42b` (`s160_q42b_prior_tilt`), isolating the `~65%` zero-variance fallback ($\sigma_V = 0 \implies \lambda=0.25$) anti-correlation hazard and proving necessity of R5 **must-fail $c_x < 0$ traces**.
  4. **`EXP-Q54d` (`OptiFab` + `Track S102/S162` + `continuum`/`HoloSphere`):** Law-5 pure-$\mathbb{Q}$/`Lean` co-design & topology bridge uniting `OmniAct`'s kinematic graph (`SPD`, `rot6d`, `SE(3)` grounding) with `OptiFab`'s Weft margin gate, MaleCNS's signed `L_sigma`/`B_NB` stability (`gamma < 0.8726`), and `HoloSphere`'s $SU(2)$ Hopf-fiber gauge-equivariant attention (with explicit `MAX_NODES=12` acyclic & gravity-vertical obstructions).
