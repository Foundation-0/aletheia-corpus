# Portal 199 Dossier (`arXiv:2509.24372v3`): Evolution Strategies at Scale — Full-Text Excavation, Adversarial `CS-08` Tomography, & `EXP-Q51a..c` Operator Specs

- **Portal ID:** `Portal 199` (`arXiv:2509.24372v3`, ICML 2026, `14 Jul 2026`)
- **Title:** *Evolution Strategies at Scale: LLM Fine-Tuning Beyond Reinforcement Learning*
- **Authors:** Xin Qiu (`VsonicV`), Yulu Gan (`sunrainyg`), Conor F. Hayes (`conorfhayes`), Qiyao Liang (`qiyaoliang`), Yinggan Xu (`dibbla`), Roberto Dailey, Elliot Meyerson, Babak Hodjat, Risto Miikkulainen (Cognizant AI Lab, MIT, UCLA, UT Austin)
- **Primary Sources Audited:** `https://arxiv.org/html/2509.24372v3`, LaTeX source (`2509.24372v3.tar.gz`: `example_paper.tex` + vector PDF figures), official repo `https://github.com/VsonicV/es-at-scale` (`isPrivate=false`, `409` stars, `56` forks), and recursive `SOP-18` link graph `nested_link_graph.json` (`25` nodes, `24` edges, `111` raw paper links, `0` cycles).
- **Scope & Telemetry Policy:** `CPU_ONLY_EXCAVATION_NO_NEW_GPU_RUNS`; zero uncontrolled energy claims; all empirical figures reported verbatim from audited sources and verified with `aletheia audit-check --safety-scan`.

---

## 1. Exact Algorithm & Codebase Extraction (`es-at-scale`)

### 1.1 Mathematical Formulation (`§3.1–3.2`, Algorithms 1–2)
The paper implements a stripped-down variant of fixed-covariance OpenAI-ES / NES (`Salimans et al., 2017`; `Wierstra et al., 2014`) with the factor $1/\sigma$ absorbed into the learning rate $\alpha$:

1. **Perturbation (`WorkerExtension.perturb_self_weights`):** At iteration $t \in \{1,\dots,T\}$, sample $N$ integer seeds $s_1,\dots,s_N$. For each member $n$, reset GPU PRNG to $s_n$, generate layer-wise $\varepsilon_{n,l} \sim \mathcal{N}(0, I)$, and perturb in-place: $\theta_{t-1,l} \leftarrow \theta_{t-1,l} + \sigma \varepsilon_{n,l}$.
2. **Deterministic Rollout (`es_trainer.py:105-108`):** Evaluate $R_n = R(\theta_{t-1} + \sigma \varepsilon_n)$ across a shared batch of $B$ prompts (`batch_size`) split into `mini_batch_size` chunks, using strictly greedy decoding (`temperature = 0.0`, `top_p = 1.0`, `n_samples = 1`).
3. **In-Place Restoration (`WorkerExtension.restore_self_weights`):** Re-seed RNG to $s_n$ and subtract $\sigma \varepsilon_{n,l}$ in-place layer by layer (peak extra VRAM = single largest layer tensor).
4. **$z$-Score Normalization (`es_at_scale/utils/reward_shaping.py`):** $Z_n = \frac{R_n - R_{\mathrm{mean}}}{R_{\mathrm{std}} + 10^{-8}}$.
5. **Decomposed Seed-Reconstructed Update (`WorkerExtension.update_weights_from_seeds`):** On engine `0` only, accumulate per-parameter updates in `torch.float32` over all $N$ seeds, scale by $\alpha / N$, add to `p.data` (cast back to `p.dtype`), and broadcast via stateless `PyNcclCommunicator` (`broadcast_all_weights`).
6. **Canonical Hyperparameters:** $N = 30$ (Countdown, Conciseness, Math; $32$ in Sudoku; $50$ in ARC-AGI), $\sigma = 10^{-3}$, $\alpha = \sigma / 2 = 5 \times 10^{-4}$ ($3 \times 10^{-4}$ in ARC-AGI). Intentionally omits mirrored/antithetic sampling, fitness rank shaping, Adam, weight decay, and virtual batch normalization.

### 1.2 Code-Level & TeX Source Forensic Findings (Beyond Abstract)
Direct inspection of `VsonicV/es-at-scale` (`main`, non-`main` branches, open PRs) and `example_paper.tex` uncovered **five concrete technical findings**:

1. **Cross-Layer Seed Correlation Bug (`WorkerExtension.py:151-155` vs `archive/*_iid.py:136-141`):** In `main` (`es_at_scale/utils/worker_extension.py`) and `accl-feb-12-2026` (`utils/worker_extn.py`), `gen.manual_seed(int(seed))` is called identically for every parameter tensor without incrementing a layer offset (`seed_shift`), producing partially correlated noise across layers (acknowledged in App. A.1 and explicitly flagged via `_layer_seed` in open `PR #57`).
2. **BF16/FP16 Restoration Drift & Update ULP Stall:** Subtracting $-\sigma \varepsilon_{n,l}$ in `bfloat16` ($u = 2^{-8}$) or `float16` ($u = 2^{-11}$) does not exactly invert $+\sigma \varepsilon_{n,l}$ when $|\sigma \varepsilon| \sim \mathrm{ULP}(w)$. While `WorkerExtension.py:118-130` fixed FP16 product truncation inside the update accumulator by casting to `float32`, the final `p.data.add_(update_accumulator.to(p.dtype))` still suffers ULP truncation stall whenever $|\frac{\alpha}{N} \sum Z_n \varepsilon_n| < \frac{1}{2}\mathrm{ULP}(p)$ — the exact pathology co-author Yinggan Xu later solved in `QES` (`arXiv:2602.03120`).
3. **Zero-Variance Degenerate Step:** When all $N = 30$ perturbed models receive identical batch reward (e.g., `0.0` on hard binary tasks), `std_reward = 0` sets $Z_n = 0$ across the population, producing zero parameter update.
4. **TeX Author Comments on Sample Efficiency (`example_paper.tex:L357-363`):** The TeX source preserves commented-out rebuttal notes from co-author Conor F. Hayes explicitly instructing removal of the claim *"ES is more sample efficient than RL"*, noting: *"It does not appear that ES is more sample efficient... In Math reasoning ES learns far slower and need much more data to be competitive"*, and removing claims about eliciting chain-of-thought reasoning on small `0.5B` models.
5. **Internal Sudoku Number Discrepancy (`Table 3` vs `App. A.10`):** Table 3 (`§4.4`) reports Sudoku `Qwen-2.5-3B` `2.5% -> 69.5%`, whereas Appendix A.10 reports `2% -> 66.5%` (`800` train / `200` test, $N=32$, $2500$ iterations).

---

## 2. Extracted Empirical Numbers (`Tables 1–3, 7–11` & `Figure 2`)

### 2.1 Countdown Symbolic Reasoning (`Table 1` & `Table 11`, `200` train / `2,000` test, `500` iters)
| Model | Orig | `PPO-z` | `GRPO-z (8)` | `GRPO-z (30)` | `GRPO-v` | `Dr.GRPO-v` | **ES (`N=30`)** | 3-Seed Mean±Std (`Table 11`: ES / GRPO-v / Dr.GRPO-v) |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `Qwen2.5-0.5B-Inst` | `0.1` | `0.3` | `0.3` | `0.5` | `13.0` | `13.5` | **`14.4`** | — |
| `Qwen2.5-1.5B-Inst` | `0.7` | `14.2` | `13.9` | `14.8` | `27.8` | `31.0` | **`37.3`** | **`37.73±1.14`** / `26.77±1.98` / `32.97±2.05` |
| `Qwen2.5-3B-Inst` | `10.0` | `20.1` | `30.9` | `32.5` | `37.8` | `43.8` | **`60.5`** | **`58.67±1.47`** / `35.07±2.33` / `44.43±1.89` |
| `Qwen2.5-7B-Inst` | `31.2` | `55.1` | `54.2` | `52.8` | `57.0` | `57.5` | **`66.8`** | — |
| `Llama-3.2-1B-Inst` | `0.4` | `11.2` | `14.5` | `13.0` | `14.9` | `13.9` | **`16.8`** | — |
| `Llama-3.2-3B-Inst` | `3.2` | `35.3` | `39.4` | `38.8` | `42.5` | `47.8` | **`51.6`** | — |
| `Llama-3.1-8B-Inst` | `8.1` | `42.8` | `49.9` | `51.3` | `46.9` | `50.2` | **`61.2`** | — |

### 2.2 Conciseness & Anti-Reward-Hacking (`Table 2`, `Qwen2.5-7B-Inst`, `4` seeds, `1,000` iters, $N=30$)
| Method & Hyperparameters | Mean Reward $\uparrow$ | Mean `KL[FT \|\| Base]` $\downarrow$ | Reward Hacking (`*`)? |
|---|---:|---:|---|
| `GRPO` ($\beta=0.0, \alpha=5\times 10^{-6}$) | `0.867 ± 0.054*` | `0.861 ± 0.614*` | **Yes** (KL explosion + nonsensical symbol output) |
| `GRPO` ($\beta=0.01, \alpha=5\times 10^{-6}$) | `0.871 ± 0.060*` | `1.354 ± 0.873*` | **Yes** |
| `GRPO` ($\beta=0.0167, \alpha=5\times 10^{-6}$) | `0.911 ± 0.038` | `1.591 ± 0.811` | Filtered clean |
| `GRPO` ($\beta=0.0464, \alpha=5\times 10^{-6}$) | `0.881 ± 0.062` | `1.384 ± 1.187` | Filtered clean |
| **`ES`** ($\sigma=0.001, \alpha=0.0005$, no $\beta$) | **`0.889 ± 0.004`** | **`0.274 ± 0.096`** | **No** (`15.5x` lower reward std vs `0.062`) |
| **`ES`** ($\sigma=0.0015, \alpha=0.00075$, no $\beta$) | **`0.919 ± 0.008`** | **`0.813 ± 0.212`** | **No** (`1.95x` lower KL vs `GRPO β=0.0167`) |

### 2.3 Math Reasoning (`Figure 2`, `Qwen2.5-Math-7B`, MATH L3–5, `pass@1 %`, `max_tokens=3000`)
| Benchmark | Base | `SimpleRL-Zero` (GRPO) | `OpenReasoner-Zero` (PPO*) | `Oat-Zero` (Dr.GRPO) | `ES_CHKPT-1` (`336` steps) | `ES_CHKPT-2` (`160+10` steps) | `ES_CHKPT-3` (`192` steps, `MATH500` sel.) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `AIME 2024` | `10.0` | `26.7` | `6.7` | **`33.3`** | `20.0` | **`33.3`** | `20.0` |
| `Minerva Math` | `8.8` | `27.6` | `30.1` | `30.5` | `32.4` | **`33.1`** | `32.0` |
| `OlympiadBench` | `17.5` | `40.0` | **`44.4`** | `41.9` | `40.0` | `39.7` | `41.2` |
| `AMC` | `43.4` | `53.0` | `42.2` | **`62.7`** | **`62.7`** | `59.0` | `54.2` |
| `MATH500` | `53.0` | `78.0` | **`80.6`** | `79.8` | `78.0` | `76.6` | **`80.6`** |

*\*Note: `OpenReasoner-Zero` trained on a custom dataset rather than MATH L3–5 (`§4.3`); `ES_CHKPT-3` used `MATH500` as pseudo-validation (`App. A.7`).*

### 2.4 Puzzles (`Table 3`) & GSM8K Hyperparameter Sensitivity (`Tables 7–10`)
- **ARC-AGI (`Qwen2.5-14B`, $N=50$, $1500$ iters, 200/200 split):** `0.2% -> 29.5%`.
- **4×4 Mini Sudoku (`Qwen2.5-3B-Inst`, $N=32$, $2500$ iters, 800/200 split):** `2.5% -> 69.5%` (`Table 3`) / `2% -> 66.5%` (`App. A.10`).
- **GSM8K Ablations (`300` iters, `512` prompts):** Population size $N \in \{16, 30, 64, 128\}$ yields `{0.697, 0.714, 0.725, 0.727}` (`1.5B`) and `{0.807, 0.823, 0.804, 0.831}` (`3B`). Across the $(\sigma,\alpha)$ grid, `1.5B` spans `0.654–0.726` and `3B` spans `0.782–0.826`.

---

## 3. Recursive `SOP-18` Nested-Link & GH/HF Portfolio Map

Full cycle-safe depth `0 -> 2` traversal is saved in `nested_link_graph.json` (`25` nodes, `24` edges, `111` outbound HTML/TeX links; all GitHub/HF targets live-verified `isPrivate == false`):

- **Non-`main` Branches & Open PRs in `VsonicV/es-at-scale` (`SOP-9`):**
  - Branches: `accl-feb-12-2026` (`es_accl_static.py`, `utils/worker_extn.py`), `auxilary-options` (`es_fine-tuning_countdown_accl.py` with precision/eval flags).
  - Open PRs (`8`): `#57` (`deepsaia:mps-es-apple-silicon`, flags cross-layer `_layer_seed`), `#51` (`dibbla:es-backends-sglang`, vLLM+SGLang abstraction), `#43`, `#33`, `#32` (`sunrainyg:rl-baseline`), `#54`, `#27`, `#2`.
- **Public Co-Author & Org Portfolios (`SOP-10`/`SOP-18`):**
  - **`dibbla/Quantized-Evolution-Strategies`** (`arXiv:2602.03120`, Yinggan Xu, Kajetan Schweighofer, Risto Miikkulainen, Xin Qiu): **QES** — integer-lattice stochastic perturbation + accumulated error feedback + stateless seed replay (`K=50`, `INT4`/`INT8`/`W8A8`).
  - **`conorfhayes/beyond-the-best-guess`** + HF models **`conorfhayes/Qwen2.5-Math-7B-ES-MATH`**, **`Qwen2.5-14B-ES-MATH`**, **`Qwen2.5-32B-ES-MATH`** (`private=false`): shows ES preserves `pass@k` (`k=1..256`) solution coverage while RL narrows output entropy.
  - **`sunrainyg/RandOpt`** (`arXiv:2603.12228`, `660` stars, branch `iterative-randopt`, Yulu Gan & Phillip Isola): **Neural Thickets** — task experts are dense in neighborhoods around pretrained weights; plus `sunrainyg/lora_noiseES`, `sunrainyg/RLCR`.
  - **Cognizant AI Lab (`cognizant-ai-labs`):** `autoinit`, `semantic-density-paper`, `agentic-web`; plus **`arXiv:2605.30148`** (*Overcoming Forgetting in LLM Fine-Tuning with ES*, Schweighofer, Hayes, Dailey, Miikkulainen, Qiu).
  - **Cited Baselines:** `Jiayi-Pan/TinyZero`, `policy-gradient/GRPO-Zero`, `priyankaranke/arc_rl`, `princeton-nlp/MeZO`.

---

## 4. Adversarial `CS-08` & Law-4/Law-5 Tomography

### 4.1 Equal Forward-Pass / Rollout Compute Parity Audit (`CS-08`)
- **Countdown & Conciseness (`PASS` at equal rollouts, `0.25x–0.33x` FLOPs):** Both ES and RL baselines are matched on total prompt evaluations (`3,000,000` on Countdown; `60,000` on Conciseness). Using Appendix A.8's FLOP accounting ($2PL$ fwd, $4PL$ bwd), ES uses **$2PL$ FLOPs/sample**, vs GRPO **$8PL$** (policy fwd + ref fwd + policy bwd) and Dr.GRPO **$6PL$** (without KL ref). Thus ES wins Countdown (`60.5%` vs `43.8%` on `3B`) and Conciseness at **$0.25\times\text{--}0.33\times$ total FLOPs**.
- **Math Reasoning (`FAIL` on strict `CS-08` parity):** Section 4.3 compares ES (`336`/`192`/`170` steps, greedy rollouts up to `3,000` tokens; at default `B=1024, N=30`, `336` steps = `10.32M` rollouts) against **pre-trained external RL checkpoints** (`SimpleRL-Zero`, `Oat-Zero`, `OpenReasoner-Zero`) with **unmatched token/FLOP/rollout budgets**, unmatched training set (`OpenReasoner-Zero`), and `MATH500` pseudo-validation checkpoint picking (`ES_CHKPT-3`), while `Oat-Zero` (`Dr.GRPO`) still leads/ties on `AIME 2024` (`33.3%`), `AMC` (`62.7%`), and `OlympiadBench` (`41.9%` vs `41.2%`).
- **Single-GPU Arithmetic-Intensity / Wall-Clock Obstruction (`CS-08` Hardware Caveat):** On a single GPU or tight cluster, GRPO shares identical weights $\theta$ across all $G \in \{8,30\}$ group rollouts, enabling **KV-cache prefix sharing** and batched GEMMs. ES perturbations $\theta + \sigma\varepsilon_n$ modify weights per member, disabling prefix caching (`enable_prefix_caching=False`), adding $2P$ RNG+addition HBM bandwidth traffic per rollout, and imposing `ray.get` synchronization barriers (`es_trainer.py:474-490`). Thus $4\times$ lower FLOPs does **not** yield $4\times$ wall-clock speedup on a single GPU without low-rank (`EGGROLL`) or structured block-Hadamard perturbation kernels.

### 4.2 Variance Scaling ($O(D/N)$ vs $r_{\mathrm{eff}}$) & Anti-Reward-Hacking (Heat Kernel)
- **Why $N=30$ Optimizes $D \sim 10^9\text{--}10^{10}$:** Standard isotropic finite-difference / SPSA variance scales as $\frac{D+N-1}{N}\|\nabla \mathcal{L}\|^2$ (`MeZO` Lemma 2). Three mechanisms prevent dimension collapse at $N=30$:
  1. **Local Hessian Effective Rank (`MeZO` Assumption 1 & Thm 1):** When $r_{\mathrm{eff}} = \mathrm{tr}(H(\theta))/\|H(\theta)\|_{\mathrm{op}} \ll D$, per-step convergence depends on $\Theta(r_{\mathrm{eff}}/N)$ rather than $D$.
  2. **Neural Thicket Density (`arXiv:2603.12228`):** Around well-pretrained weights, specialist solutions occupy dense neighborhoods rather than isolated razor-thin optima.
  3. **Zero-Action-Noise Batching:** Fixing greedy decoding (`temperature=0.0`) eliminates per-token policy-gradient variance $O(H^4)$ (`Vemula et al., 2019`), leaving only parameter-space variance across $B=200\text{--}1024$ prompts.
  - *Remaining Gap:* Omitting antithetic sampling ($\pm \varepsilon_n$) and orthogonal/Hadamard perturbations (`Choromanski et al., 2018` Thm 3.2, which reduces MSE by $\frac{N-1}{N}\|\nabla F_\sigma(\theta)\|_2^2$ for $N \le D$) leaves substantial avoidable variance.
- **Anti-Reward-Hacking via Heat-Kernel Smoothing:** ES maximizes the Gaussian-convolved objective $F_\sigma(\theta) = \mathbb{E}_{\varepsilon \sim \mathcal{N}(0,I)}[R(\theta + \sigma\varepsilon)] = (e^{\frac{\sigma^2}{2}\Delta} R)(\theta)$. Narrow Goodhart spikes of width $w \ll \sigma$ along $r$ active directions (e.g., fragile token-level degenerate output hacks) are attenuated by $(1 + \sigma^2/w^2)^{-r/2}$, whereas flat high-reward basins survive (`Table 2`: `0` reward-hacks at $\beta=0$, `15.5×` tighter multi-seed reward variance).

### 4.3 Full-Text Prior-Art Comparison (`N0` Quarantine vs `N1`/`N2` Target)
| Prior Work | Mechanism | Relation / Gap Exposed |
|---|---|---|
| **Salimans et al. (2017)** (`arXiv:1703.03864`) | Seed-only NES + mirrored sampling + fitness rank shaping on MuJoCo/Atari ($N \ge 10^4$) | Origin of seed-reconstruction ES; `2509.24372` strips enhancements & drops $N$ to $30$ at $D \sim 10^9\text{--}10^{10}$. |
| **Choromanski et al. (2018)** (`arXiv:1804.02395`) | Antithetic Orthogonal / Randomized Hadamard ES (`Thm 3.2` MSE gap $\frac{N-1}{N}\|\nabla F_\sigma\|^2$) | Proves orthogonal Hadamard directions strictly beat i.i.d. ES; omitted by `2509.24372`, directly motivates `EXP-Q51a`/`EXP-Q51c`. |
| **Malladi et al. (2023) `MeZO`** (`arXiv:2305.17333`) | In-place SPSA ($n=1$ antithetic pair) for supervised LLM fine-tuning; proves $\Theta(r_{\mathrm{eff}})$ rate | Requires differentiable batch loss or scalar objective; single pair ($n=1$) underperforms population ES ($N=30$) on sparse long-horizon RL tasks. |
| **`LoRA-ES` / `Jin et al. (2024)` / `ESSA` (`2507.04453`)** | CMA-ES on LoRA / SVD singular values ($d \le 1600$ or rank-$r$ adapter) | Restricted to low-rank subspaces; `2509.24372` performs full-parameter search without LoRA bottleneck. |
| **`NCES` (`Wierstra et al. 2014`; `arXiv:2208.07156`)** | Natural / Co-Evolutionary Strategies (Fisher-natural / elitist rescaled updates) | Fisher covariance impractical at full $10^9$ scale; `2509.24372` uses isotropic $z$-scored NES. |
| **Post-`2509` Follow-Ups (`EGGROLL` `2511.16652`, `QES` `2602.03120`, `RandOpt` `2603.12228`, `Hyper-ES` `2608.05541`)** | Rank-$r$ perturbations (`91%` pure batch inference throughput), integer-lattice error-feedback, top-$K$ neighborhood ensembling, descent-subspace merging | Confirm `2509.24372`'s arithmetic-intensity and BF16 ULP-stall bottlenecks; leave structured `A_16 Block-H4` ECC and `SU(2)` Cayley manifolds open (`EXP-Q51a..c`). |

---

## 5. Steelman Transformational Applications (`EXP-Q51a..c` Operator Specs)

### 5.1 `EXP-Q51a` (`SiliQuant-ES`): Forward-Only Orthogonal/`Block-H4` & Folded-Scale ES on `3.0/4.5 bpw` `A_16` Weights
- **Target Problem & Obstruction Cured:** Standard `es-at-scale` perturbs `BF16` weights (`3.0–15 GB` VRAM) and suffers ULP truncation stall; `QES` (`arXiv:2602.03120`) uses unblocked GPTQ-Marlin `INT4` without Hadamard alignment, ECC, or $+0\text{ B}$ norm folding. We couple `SiliQuant`'s verified `A_16 Block-H4` (`[16,11,4]` Extended Hamming SECDED, `3.0`/`4.5 bpw`, `Track S163/S165`) directly to forward-only orthogonal ES on a single `RTX 3080` (`8–10 GiB` VRAM, `Qwen2.5-0.5B` & `Qwen2.5-1.5B`).
- **Exact Operator Specification:**
  1. **Dual-Subspace Perturbation:** Partition parameter update into **(a) `+0 B` Folded-Scale vector** $c \in \mathbb{R}^{d_{\mathrm{norm}}}$ folded into `input_layernorm`, `post_attention_layernorm`, `up_proj`, and GQA-shared `v_proj` (`Track S165` Thm 12–14, zero extra runtime bytes) and **(b) Integer `A_16 Block-H4` lattice update** on `16`-weight blocks using structured randomized Hadamard directions $d_n = \frac{1}{\sqrt{4}}(I_4 \otimes H_4)\,\mathrm{diag}(s_n)$ (`Choromanski 2018` §3.2, matching `Block-H4` native tensor-core layout with zero Gram–Schmidt cost and exact Parseval norm conservation `Track S164` Thm 13).
  2. **Antithetic Pairs + Stateless Error Feedback (`K=32`):** Evaluate $N=16$ antithetic pairs ($32$ forward passes, $2PL$ FLOPs each, `0` activation checkpointing, `0` Adam VRAM) with seed-replayed `int8` residual buffer $e_t \in [-127,127]^d$ (`QES` + `Track S117` `int8` EF) quantized into nearest `A_16` codeword with `[16,11,4]` parity verification (`0` uncorrectable syndromes).
- **Falsifiable `CS-08` Controls & Kill Gates:** Compare at equal forward-pass token budget against `(C1)` `QES`-style unblocked `INT4` stochastic rounding (`arXiv:2602.03120`), `(C2)` vanilla `BF16` `es-at-scale` (at `0.5B` where `BF16` fits), and `(C3)` zero-perturbation / random-sign baseline. **CONFIRMED** iff `SiliQuant-ES` (i) achieves `0 / N_blocks` SECDED syndrome errors post-step, (ii) runs `Qwen2.5-1.5B` strictly `< 6.5 GiB` VRAM on RTX 3080 (`0` STE bias, `0` backprop), and (iii) outperforms unblocked `INT4` ES (`C1`) by $\ge 2.0\text{ pp}$ on Countdown/GSM8K holdout at matched rollout FLOPs (`p_Holm < 0.05` across $\ge 3$ seeds), or **`FALSIFIED`** otherwise.

### 5.2 `EXP-Q51b` (`HoloSphere-Cayley-ES`): `O(1)`-Memory Cayley-$SU(2)$ Tangent-Space ES on `HoloSphere-V4/V5`
- **Target Problem & Obstruction Cured:** Looped `HoloSphere-V4/V5` (`15.11M` params, `0 B` HBM vocab, `FWHT_256 x bent4` + `V5B_Monarch3`, `Track S159/S164`) suffers BPTT activation/gradient growth $O(B \cdot T \cdot L \cdot R)$ over long sequences ($T=8192$) and arbitrary loop depth $R \in \{4,6,8\}$, while naive additive parameter perturbation $\theta + \sigma\varepsilon$ breaks unit-quaternion manifold invariants $\|U\|^2 = 1$ (`Track S132b` `Arm A` `0.247` shell error, `77.7x` worse KL).
- **Exact Operator Specification:**
  1. **Lie-Algebraic Tangent Perturbation:** Perturb $SU(2)$ generator coordinates $w \in \mathbb{R}^3$ (`cayley_t` spinor axes) in $\mathfrak{su}(2)$ tangent space ($w_n = w + \sigma \varepsilon_n$) and retract strictly onto $S^3 \cong SU(2)$ via SFU-free rational Cayley map $U(w_n) = \frac{1 - \|w_n\|^2 + 2 w_n}{1 + \|w_n\|^2}$ (`Track S164` Thm 17: exact unit norm `(d^2 + ||w||^2)^2` denominator cancellation, `<= 1e-6` FP32 shell drift).
  2. **Spectral Head & `V_ring` Perturbations:** Perturb `V5B_Monarch3` CTA-SMEM head weights (`16,644` FP16 params = `33.29 KiB`) and `S_fast` decay scalar $\gamma \in [1/5, 3/2]$ (`Floodgates` clamped invariant) using antithetic orthogonal Hadamard perturbations; evaluate directly against non-differentiable exact verifiers (`S_3`/`A_5` non-Abelian group-word evaluation, exact regex/arith verifier, `8x` OOD loop length $R_{\mathrm{test}}=8$) using $O(1)$ `S_fast` inference state (`14 KiB` vs `96 MiB` KV cache).
- **Falsifiable `CS-08` Controls & Kill Gates:** Pit `(Arm A)` naive Euclidean additive ES, `(Arm B)` `Chunk32` BPTT RL/GRPO at matched wall-clock/VRAM cap, and `(Arm C)` `HoloSphere-Cayley-ES` (`Antithetic + Cayley retraction`). **CONFIRMED** iff `HoloSphere-Cayley-ES` (i) maintains `max_su2_shell_err < 1e-5` across all steps (`<= 0.0` drift vs `Arm A` off-manifold blowup), (ii) trains at constant `O(1)` memory independent of $T \in \{512, 2048, 8192\}$ and $R \in \{1, 4, 8\}$ (`< 512 MiB` VRAM), and (iii) improves `S_3`/`A_5` $8\times$ OOD loop accuracy by $\ge +10\text{ pp}$ over base while keeping `WikiText-2`/UTF-8 BPB regression $\le 0.02\text{ BPB}$ (`p_Holm < 0.05`), or **`FALSIFIED`** otherwise.

### 5.3 `EXP-Q51c` (`Aletheia-ES-Theory`): Pure-$\mathbb{Q}$ + `Lean 4.36.0` Exact Operator Proofs
- **Target Specification:** Standalone pure-$\mathbb{Q}$ (`fractions.Fraction`) oracle + R5 verifier + zero-Mathlib, zero-`sorry`, zero-`Classical.choice` pure-`Init` `Lean 4.36.0` module (`ESScaleOperators.lean`) proving three exact universal theorem families:
  1. **Antithetic + Orthogonal-Hadamard Variance Reduction:** Exact cleared-denominator identity showing orthogonal unit/Hadamard perturbations ($u_i^\top u_j = d\,\delta_{ij}$, $N \le d$) eliminate positive cross-covariance terms, strictly reducing estimator MSE by $\frac{N-1}{N}\|g\|_2^2$ relative to i.i.d. antithetic ES (`Choromanski 2018` Thm 3.2), plus exact `Block-H4` Parseval invariance $\|H_4 \varepsilon\|_2^2 = 4\|\varepsilon\|_2^2$.
  2. **Heat-Kernel Goodhart Spike Attenuation:** Exact rational convolution inequality proving discrete/mollified Gaussian smoothing $F_\sigma(\theta)$ attenuates narrow rank-$r$ spikes of support width $w < \sigma$ by $(w^2/(w^2+\sigma^2))^{r/2}$ relative to broad plateaus of width $W \gg \sigma$, establishing the exact mathematical separation between `Table 2` ES stability and single-point RL Goodhart hacking.
  3. **`CS-08` Compute Parity & ULP-Stall Boundary:** Exact integer arithmetic certifying FLOP ratio $2PL : 6PL : 8PL$, the `G`-group KV-prefix-sharing crossover threshold where batched GRPO wall-clock overtakes unbatched ES, and the exact BF16/INT4 ULP-stall inequality $|\Delta w| < \frac{1}{2}\mathrm{ULP}(w)$ cured by bounded error-feedback accumulation (`|e_t| < \Delta_{\mathrm{step}}`).
- **Verification Gate:** `3× -I` bit-identical JSON (`-I -B`, `-I -O -B`, `-I -B -W error`), RO `chmod -R a-w --live-lean` (`100%` theorems, `0` `.lake/` residue), `100.0%` dual `aletheia mutate`, and `aletheia audit-check --lean-audit --strict-ancestors --safety-scan --strict-unseeded PASS`.
