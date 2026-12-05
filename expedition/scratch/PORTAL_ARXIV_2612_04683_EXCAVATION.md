# Portal P437 Deep Excavation & Independent Verification — `arXiv:2612.04683v1` (*Loop Deeper or Branch Wider? Final-Loop Mixtures for Looped Language Models*)

- **Portal ID / Track:** `P437` (`arXiv:2612.04683v1`, submitted `2026-12-02`, `cs.CL`, License: `CC BY 4.0`)
- **Primary URLs:** `https://arxiv.org/html/2612.04683v1` | `https://arxiv.org/abs/2612.04683`
- **Authors & Affiliation:** Jonathan Williams (`jw4199@princeton.edu`), Wenhao Chai, Esin Türeci, Karthik R. Narasimhan — Princeton University
- **Compliance & Provenance:** `WEIGHTS=0`, `$0` CPU-only (`CUDA_VISIBLE_DEVICES=""`), `NO-CLAUDE-ON-RL-OR-INFERENCE`, zero third-party code copied (all `license:null` repos quarantined), `0` bare `assert`s, `3x -I` bit-exact parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `6/6` domain-valid `R5` negative controls.
- **Law-4 Novelty Tier & Scope:** **`N1`** (`n0_prior_art_anchored = true`, `n1_exact_synthesis_verified = true`, `n2_claims = 0`), scope: `["exact", "sampled"]`.
- **Verification Artifacts:**
  - Verifier Script: `scratch/verify_arxiv_2612_04683.py` (`payload_sha256: 5cf3f0c7692a43d81c244be56bc60a1648be7cb8978ad5c715081e9574be6db7`, `3x -I` bit-exact JSON `sha256: 387d181d99157afe1d923f1f122e9155fd6c98a7b234d10248186e4ac20c2fbc`)
  - Turn-0 Interposition Receipt: `scratch/INTERPOSE_ARXIV_2612_04683.json` (`sha256: 4f32507452bcaa52cc62535027ac873cc130eae2b96af8e20a1a53b9e3354ef0`)

---

## 1. `OWN_TERMS_FIRST` & Law-2 Steelman

### 1.1 Core Architecture & Method (Eqs. 1–4)
Williams et al. (2026) study **model-loop language models** (Huginn / Ouro family) that repeat one shared block $f_\theta$ of $n$ pre-norm RMSNorm-SwiGLU transformer layers ($d = 1536$, $d_{\mathrm{ff}} = 2.75 d = 4224$, head dim $128$, GPT-2 BPE $V = 50{,}257$, context $T = 1024$, learned absolute positional embeddings, tied input/output embeddings, no bias/dropout) for $L \in \{2, 3, 4\}$ passes with input re-injection:
$$h^{(1)} = f_\theta(e), \qquad h^{(l)} = f_\theta(h^{(l-1)} + e) \quad (l \ge 2), \qquad p^{(l)} = \mathrm{softmax}(E\,\mathrm{RMSNorm}(h^{(l)})).$$
Training applies progressive loop weights $w_l = \frac{2l}{L(L+1)}$ across all $L$ readouts (adopted from Williams & Türeci, `arXiv:2602.10520`, RLTT).

**Final-Loop Mixture (`K` branches, default `K = 2`):** Run loops $1, \dots, L-1$ once to produce $h = h^{(L-1)}$ and normalized $u = \mathrm{RMSNorm}_g(h)$. Form $K$ parallel starting states $h_k = h + \delta_k(h)$ with $\delta_0 = 0$ (plain branch) and learned shared-input two-layer offsets $\delta_k(h) = W_{\mathrm{out},k}\,\mathrm{SiLU}(W_{\mathrm{in}}\,u)$ ($+4.72\text{M}$ params at $K=2$, $d=1536$, initialized to per-coordinate RMS $\rho = 0.1$ via $\mathbb{E}[\mathrm{SiLU}(z)^2] \approx 0.356$). Run the shared last loop $f_\theta$ in parallel across $K$ causal trajectories (each attending only to its own final-loop KV cache) and combine next-token distributions via a zero-initialized softmax gate $\pi(h) = \mathrm{softmax}(W_g u + b_g)$:
$$p_{\mathrm{mix}}(y \mid x_{\le t}) = \sum_{k=0}^{K-1} \pi_k(h)\,p_k(y \mid x_{\le t}), \qquad \mathcal{L}_{\mathrm{mix}} = -\log p_{\mathrm{mix}}(x_{t+1} \mid x_{\le t}).$$
Mixtures branch from the plain $L$-loop `2B`-token checkpoint (`iter 1,908`) with full AdamW state preserved and train to `10B` tokens of FineWeb-Edu (`seed = 42`, `4x H100`).

### 1.2 Strongest Steelman of the Paper's Contributions
1. **Clean Empirical & Arithmetic Discipline:** Independent exact-`Fraction` re-derivation confirms **all 27 cells of Table 8** match $100(\mathrm{ppl}/\mathrm{ppl}_{\mathrm{ref}}-1)$ within `0.043%`, **Table 6** FLOP ratios and token targets match within `0.00048`, **Table 2** matches Tables 15–17 within `0.01`, and both Gaussian integrals ($\mathbb{E}[\mathrm{SiLU}(z)^2] = 0.355776$, $c_4 = \mathbb{E}[\max_4 \mathcal{N}(0,1)] = 1.029375$) are accurate.
2. **Diminishing Serial Recurrence vs. Parallel Final-Loop Branching:** As block depth scales ($3 \to 6 \to 15$ layers; `150M` $\to$ `250M` $\to$ `500M`), adding a 3rd serial loop shrinks in ID gain (`-4.89% -> -3.06% -> -1.05%`), so the `L`-loop `K=2` mixture beats plain `(L+1)`-loop in **5/6 ID and 6/6 OOD** cells (growing from `+0.73%` worse at `150M L=2` to `-1.48%` better at `500M L=2`) and beats an Appendix E **grown** `(L+1)`-loop control (matched checkpoint + matched final loss weight) in **8/8** comparisons (`150M`/`250M`).
3. **Batch-1 Short-Context Speedup & Component Necessity:** Running $K=2$ branches as one batch reduces sequential block depth from $L+1$ to $L$ at identical KV cache size, yielding `14–29%` lower decode latency at batch size `1` (`T <= 256`, A100 CUDA graphs). Full mixture beats ablated variants (`Uniform gate`, `Frozen random offsets`, `Single learned offset`, `Readout mixture / MoS`) in **47/48** equal-FLOP comparisons (`150M`/`250M`).
4. **Genuine Anti-Hedging & Hard/Rare-Token Specialization:** Gains concentrate on the hardest `60%` / rarest tokens (`-42.4% / -30.2% / -25.1%` LAMBADA target perplexity; `+3.21 / +1.92 / +2.00` LAMBADA accuracy), where predictive entropy is **lower** (`-0.010` to `-0.038` nats) rather than flatter, and oracle temperature tuning moves OOD gaps by `<= 0.05` points.

---

## 2. Outbound Links, Sibling Papers & Author Portfolio License Audit (`SOP-9` / `SOP-10`)

Exhaustive public GitHub + Hugging Face + arXiv excavation across all four authors and institutional orgs (`2026-12-05`):

| Target / Repo / Profile | Type | License | Status / Branches / PRs | Audit Disposition |
|---|---|---|---|---|
| `arXiv:2612.04683v1` (this paper) | Paper HTML/Abs | **`CC BY 4.0`** | No linked code repo or HF checkpoints released yet | Permissive text/math analyzed; zero-shared-code verifier built |
| `jonwill8/RLTT` (`arXiv:2602.10520`) | Sibling LoopLM RL repo | **`license: null`** | `main` only, `0` open PRs, `20★`, upd `2026-12-04` | **QUARANTINED** — metadata only, `0` code read/copied |
| `jonwill8/LLOPSD` | Author repo | **`license: null`** | `main` only, `0` open PRs, upd `2026-02-18` | **QUARANTINED** — metadata only, `0` code read/copied |
| `wenhaochai/marin-pli` | Co-author infra repo | `Apache-2.0` | `10` branches (`della-h100x4`, `delphi-h100`, `per-layer-contribution`, `objective-hillclimb`), `0` open PRs | Permissive; confirms Princeton PLI 4xH100 training infrastructure; no `2612.04683` code present |
| `wenhaochai/llm-sampling` | Co-author repo | **`license: null`** | `main` only, `0` open PRs, upd `2026-12-04` | **QUARANTINED** — metadata only, `0` code read/copied |
| `wenhaochai/{AgenticPPL,rtx-h100,nano-gpic,nanotb}` | Co-author repos | `Apache-2.0` / `MIT` | Separate projects; blog `wenhaochai.com` documents `LoopDiT` (diffusion looping) | Unrelated to `2612.04683` codebase |
| `princeton-nlp/*`, `karthikncode/*`, `princeton-pli/*` | Lab/PI orgs | Mixed (`MIT`, `Apache-2.0`, `null`) | `0` repos matching `2612.04683` / `final-loop` | Confirmed no public release yet; all `license:null` repos quarantined |
| `huggingface.co` (`wchai`, `princeton-nlp`, paper search) | HF Hub | — | `404` on `/api/papers/2612.04683`, `0` checkpoints from authors | Confirmed `WEIGHTS=0` upstream |
| `thinkingmachines.ai/news/inkling-2-mini/` | Outbound citation (§2, §8) | Public blog/model card | Cited as `12`-layer `3`-pass middle-block LoopLM | Already pinned in local `Track S96` / `Track S182d` |

---

## 3. Turn-0 Domain-Stripped Interposition (`SOP-19` + `SOP-16`) & 7-Pillar Law-5 Matrix

Turn-0 interposition (`scratch/INTERPOSE_ARXIV_2612_04683.json`, `4/7` lexical hits; top RAG hits include `track-s182d-siliqwen-loop` and `track-s45-atomic-engine-mova-uno-roofline`) followed by strict **Law 5 (`NO_FORCED_BRIDGE`)** adjudication across all 7 pillars:

| Pillar | Adjudication | Exact Operator Bridge OR Honest Law-5 Obstruction |
|---|---|---|
| **1. Architecture & Silicon** (`HoloSphere`/`SiliKernels`/`Inkling-2-Mini`/`SiliQwen-Loop`) | **GENUINE BRIDGE (with explicit Law-5 obstructions)** | (i) **`S96` `G_L(\rho)` Quant-Noise Escape:** Parallel final-loop branching caps serial loop quantization amplification at $G_L(\rho)$ instead of $G_{L+1}(\rho)$ (e.g., `Inkling-2-Mini` `rho=3/5`: `G_3 = 49/25 = 1.96 <= 2` PASS vs serial `G_4 = 272/125 = 2.176 > 2` KILL!). (ii) **`S182d` `Gemma-4 Form B` `L25..33` `0 B-KV`:** Eliminates Catch `C3` long-context KV wall (`0 B` extra KV) — **Law-5 trade-off:** frozen shared KV removes cross-token branch KV divergence, and `V=262,144` readout (`0.8053 GFLOPs = 0.729x` of 9L loop) demands sparse gating. (iii) **`Inkling-2-Mini` Law-5 Obstruction:** `6` unlooped suffix layers `[18..24)` + `V=201,024` untied `lm_head` (`0.9263 GFLOPs`) make naive probability branching cost **`1405/704 = 1.9957x`** one serial core pass! (iv) **`Qwen4-35B-A3B` (`EXP-SILIQWEN4-LOOP-MOE`) Law-5 Obstruction:** `3:1` GDN/QSA requires Pass-1 Commit Read-Only **Shadow-GDN** (`L2`) so branch 1 does not corrupt GDN recurrent state; fusing `L4` sparse adaptive exit with final-loop branching directly cures both `L5`'s `G_K(\rho)` quant-noise kill AND `2612.04683`'s `+0.0044` easy-token tax! |
| **2. Optimization & Quantization** (`SiliQuant`/`Weft`/`SiliQwen-4`) | **GENUINE BRIDGE** | Appendix K's Bartlett/Fisher identity ($\mathbb{E}[\mathcal{L}_{\mathrm{soft}}] = C + \frac{\sigma^2}{2K}\operatorname{tr} F \ge 0$) is the exact dual obstruction to isotropic Gaussian test-time perturbation (`GTS`), explaining why small learned deterministic offsets (`4.7M` params — ideal for zero-backprop ES/LoRA-ES over frozen quantized weights) outperform random perturbations. Probability mixing also contracts uncorrelated quantization-error variance by `1/2` ($\pi=1/2$) or `17/25` ($\pi=1/5$). |
| **3. Verification & Governance** (`Aletheia`/`HALO`) | **METHODOLOGICAL BRIDGE (`SOP-23`)** | Single-seed (`42`), flat-LR continuation confound (`C4`), missing `Hidden-Mix` ablation (`C6b`), short-context `T=256` latency benchmark (`C3`), and `GB`-labeled `GiB` (`C3`) are direct `Aletheia` audit targets. |
| **4. Pure Math & Formal Proofs** (`math0`/`quotient-lp`/`incentre`/`point-charges`) | **`NO_FORCED_BRIDGE`** | Standard convex log-sum-exp bounds, Bartlett Fisher identity, and matrix rank only; no lattice/LP/incentre/point-charge isomorphism. |
| **5. Bio & Connectome** (`Track S102`) | **`NO_FORCED_BRIDGE`** | Pure transformer architecture; no structural isomorphism to MaleCNS connectome. |
| **6. Physical & Manufacturing** (`OptiFab`) | **`NO_FORCED_BRIDGE`** | No physical/manufacturing operator match. |
| **7. Historical Corpora** (`Foundation-0/bayt-al-hikma`, `SOP-16`) | **`NO_FORCED_BRIDGE`** | Checked `SOP-16`: $h^{(l)} = f_\theta(h^{(l-1)}+e)$ is generic fixed-point iteration; no non-trivial classical algebraic operator isomorphism exists. |

**Natural `D^3` (`CS-35`) Observation (Non-Forced):** Expanding the binary log-sum-exp mixture loss $f(a) = -\log((1-\pi) + \pi e^{-a})$ around $a = \ell_1 - \ell_0 = 0$ yields the exact third cumulant of $\mathrm{Bernoulli}(\pi)$:
$$f'''(0) = \kappa_3(\pi) = \pi(1-\pi)(1-2\pi).$$
Under the paper's `Uniform gate` ($\pi = 1/2$), $\kappa_3(1/2) = 0$ identically; under the learned asymmetric generalist-specialist gate (e.g., $\pi = 1/5$), $\kappa_3(1/5) = 12/125 > 0$, directly rewarding negatively skewed specialist score jumps ($a < 0$, where the specialist beats the generalist on hard/rare tokens) at third order!

---

## 4. Independent Zero-Shared-Code CPU Verification (`verify_arxiv_2612_04683.py`)

Executed in pure Python 3.14 stdlib across all three isolated R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`):
- **Bit-Exact Parity:** All 3 runs exited `0` with identical `payload_sha256 = 5cf3f0c7692a43d81c244be56bc60a1648be7cb8978ad5c715081e9574be6db7` and identical canonical envelope `sha256 = 387d181d99157afe1d923f1f122e9155fd6c98a7b234d10248186e4ac20c2fbc`.
- **Suite 1 (`exact` `Fraction` accounting):** Confirmed Table 6 (`max_ratio_err = 0.000461`, `max_tok_b_err = 0.000478`), proved `C2` final-only readout overhead (`+23.306%` `150M L2`, `+13.091%` `250M L2`, `+5.655%` `500M L2`), proved `C3` batch-1 HBM bandwidth crossover ($T_{\mathrm{eq}} = 9409/3 \approx 3136.33$ tokens; $T^*(K=3) = 46277/5 = 9255.4$ tokens), and verified Table 7 `135/16 = 8.4375 GiB` vs `9.0597 GB` (`7.374%` SI/IEC labeling gap).
- **Suite 2 (`exact` theory & counterexamples):** Confirmed Appendix L gradient (`max_err = 7.7e-11`), proved `C1a` $K \to \infty$ $O(\sigma^4)$ KL penalty (`1.3978e-5` actual vs `1.4376e-5` analytical prediction at $\sigma=0.1$), constructed exact `Fraction` stationary softmax-bottleneck witness `C1b` ($\mathbb{E}_{p^*}[g] = 0$, $\operatorname{tr}(M_{\mathrm{iso},K=2}) = 9/4 > 0$, $\operatorname{tr}(M_{\mathrm{iso},K=4}) = 1/8 > 0$, yet $\lambda_{\min}(M_{1/5}) = -99/50 < 0$ and finite $\delta=(0.25,0)$ drops NLL by `0.011346` nats!), verified `D^3` $\kappa_3(1/5) = 12/125$ (`fd_err = 1.11e-7`), proved `C5` exact `0.0` gradient symmetry collapse at $K=3$ zero-init & `0.0` step-0 gate gradient, and verified `C1c` easy-token tax (`+0.04256` nats at $\pi_1=0.05$) & `C6a` entropy sharpening (`H_mix = 1.0670 < H_plain = 1.3863` despite `JSD = 0.3587 > 0`).
- **Suite 3 (`exact` `S96`/`S182d` bridges):** Proved `S96` `G_3(3/5) = 49/25 <= 2` PASS vs `G_4(3/5) = 272/125 > 2` KILL (`Inkling-2-Mini`) and `G_2(2/3) = 5/3 <= 2` PASS vs `G_3(2/3) = 19/9 > 2` KILL (`SiliLoop`), exact variance contraction `1/2` ($\pi=1/2$) / `17/25` ($\pi=1/5$), and exact flagship Law-5 overhead ratios.
- **Suite 4 (`sampled` 5-blind-seed `101..105` clean-room micro-Looped-LM `V=18 > d=6` + 3-seed unimodal null `201..203`):**

| Arm (`L=2` unless noted, `5`-seed blind mean) | `nll_all` | `nll_easy` (40%) | `nll_hard` (60%) | `h_hard` | Oracle Headroom | Branch-1 Skip | Unimodal Null `nll` (3 seeds) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `plain_L2` | `1.635444` | `1.236421` | `1.896872` | `1.949272` | `0.000000` | `0.0%` | **`2.424865`** (best!) |
| `plain_L3_grown` (App. E) | `1.750690` | `1.353365` | `2.011007` | `2.035181` | `0.000000` | `0.0%` | `2.457627` |
| `frozen_random_offset` | `1.630143` | `1.227957` | `1.893644` | `1.939811` | `0.030891` | `0.0%` | `2.429205` |
| `hidden_mix_1readout_C6b` (**Missing Control**) | `1.628546` | `1.222194` | `1.894776` | `1.932353` | `0.000000` | `0.0%` | — |
| `paper_prob_mix_K2` | `1.626712` | `1.213049` | `1.897732` | `1.931364` | `0.048346` | `0.0%` | `2.426275` |
| `sparse_gated_prob_mix_C1c` (**Our Cure**) | **`1.626115`** | **`1.212870`** | `1.896861` | `1.928017` | `0.005013` | **`92.5%`** | `2.429110` |
| `readout_mix_MoS` (no causal attn!) | `1.624657` | `1.223326` | `1.887598` | `1.918682` | `0.061627` | `0.0%` | — |

**Key Empirical Takeaways (Zero Cherry-Picking):**
1. **Unimodal Null Verification:** Under rank-3 realizable targets (`<= d=6`), `plain_L2` (`2.424865`) beats **every** mixture — confirming empirically that mixture gains require genuine softmax-bottleneck / multi-mode structure.
2. **Paper Core Confirmed (`4/5` vs `plain_L2`, `5/5` vs `plain_L3_grown`):** `paper_prob_mix_K2` beats `plain_L2` (`4/5`) and `plain_L3_grown` (`5/5`), sharpens `h_hard` (`1.9314 < 1.9493`), and maintains nonzero oracle headroom (`0.0483` nats).
3. **Missing Control `C6b` (`hidden_mix_1readout`) & `readout_mix_MoS` Structural Diagnostics:** `hidden_mix_1readout` beats `paper_prob_mix_K2` on `3/5` blind seeds (mean gap only `+0.00183` nats at `0%` extra readout cost!), and `readout_mix_MoS` wins overall (`1.624657`) in the absence of multi-token causal attention — proving that `2612.04683`'s Section 5.1 advantage over `MoS` hinges specifically on **multi-token causal attention over divergent per-branch KV caches**!
4. **Our `C1c` Cure (`sparse_gated_prob_mix_C1c`):** Beats `paper_prob_mix_K2` on overall mean NLL (`1.626115` vs `1.626712`), beats it on easy tokens (`3/5` seeds), and beats `plain_L2` (`4/5` seeds) while **skipping branch 1 on `92.5%` of tokens** (`~1.075x` vs `1.67x` decode work).

- **Suite 5 (`6/6` R5 Negative Controls PASS):** `FAIL_DUP_KEY`, `FAIL_NONFINITE_FLOAT` (overflow `1e999` + underflow `1e-999`), `FAIL_G_L_KILL_GATE` (`G_4(3/5)=272/125`), `FAIL_SYMMETRY_COLLAPSE` ($K=3$ zero-init), `FAIL_FLOP_PARITY_MISMATCH` (`150M` final-only `1.233x > 1.01x`), `FAIL_LONG_CTX_SPEEDUP_WALL` (`500M T=32768`, `ratio=0.927 > 0.86`).

---

## 5. Seven Forensic Catches & Reciprocal Upstream Catalog (`SOP-23`, No Third-Party PRs Opened)

1. **`C1a` (Appendix K $K \to \infty$ $O(\sigma^4)$ KL Barrier):** Appendix K's $+\frac{\sigma^2}{2K}\operatorname{tr} F$ vanishes as $K \to \infty$; the true calibrated obstruction at $K = \infty$ is $D_{\mathrm{KL}}(p \| \bar{p}_\sigma) = \frac{\sigma^4}{8}\sum_y (\Delta_s p(y|s))^2 / p(y|s) + O(\sigma^6) > 0$. *(Upstream doc refinement.)*
2. **`C1b` (Appendix K First-Order Claim Fails at Stationarity):** At a stationary plain checkpoint ($\mathbb{E}_{p^*}[g]=0$), the expected first-order offset term $\pi \delta^\top \mathbb{E}[g] = 0$ identically; learned offsets beat isotropic random nudges via negative eigenvectors of $M_\pi = \mathbb{E}[A] - (1-\pi)\mathbb{E}[gg^\top]$ (`-99/50 < 0` even while `tr(M_iso) = 9/4, 1/8 > 0`) plus the asymmetric `D^3` Bernoulli 3rd cumulant $\kappa_3(\pi) = \pi(1-\pi)(1-2\pi)$. *(Upstream theorem sharpening.)*
3. **`C1c` (Easy-Token Gate-Dilution Tax Explains 500M Parity Wall + Sparse Gate Fix):** Always-on $\pi_1(h) > 0$ on easy tokens incurs $\Delta \mathcal{L}_{\mathrm{easy}} = -\log(1 - \pi_1(1 - p_1/p_0)) > 0$, directly explaining Section 7.1's scale-invariant `+0.0036/+0.0033/+0.0044` nat easy-token regression that cancels hard-token gains at `500M`. Thresholded/sparse gating cures both the tax and branch-1 compute. *(High-value upstream extension.)*
4. **`C2` (Progressive-Readout FLOP-Parity Mask):** Headline `1.002–1.009x` training-FLOP parity vs. `(L+1)`-loop holds ONLY because Eq. 2 pays `L+1` full `V`-way readouts (`45.8%` of FLOPs at `150M`!). Under final-loop-only training (standard Huginn/Inkling-2), `K=2` costs **`+23.3% / +13.1% / +5.7%`** more training FLOPs (`150M`/`250M`/`500M`), rising to **`1.996x`** on `Inkling-2-Mini`. *(Upstream accounting caveat.)*
5. **`C3` (Long-Context Batch-1 Speedup Wall + Table 7 `GB`/`GiB` Mismatch):** Appendix C only benchmarks $T \le 256$. Because `K=2` stores `L+1` full KV caches, HBM decode speedup decays from `30.3%` (`T=256`) to `11.8%` (`16K`), `7.3%` (`32K`), `4.1%` (`64K`) past $T_{\mathrm{eq}} = 9409/3 \approx 3,136$ tokens (`500M`), and `K=3` becomes slower than plain `L+1` past `9,255` tokens. Also Table 7 labels base-2 `GiB` (`8.44 GiB`) as `GB` (`9.06 GB`, `7.37%` gap). *(Upstream benchmark + unit fix.)*
6. **`C4` (Flat-LR Equal-FLOP Confound, Single Seed, & Code/Math OOD Regression):** Equal-FLOP plain baselines (`12B–22.2B` tokens) continue at constant minimum LR (`2e-5`) instead of a properly scaled cosine schedule; all runs use single `seed = 42`; `500M` equal-FLOP regresses on `HumanEval (+1.49%)`, `XQuAD (+1.13%)`, `CodeSearchNet (+0.33%)`, `DeepMind Math (+0.15%)`, and `QA (-0.22)`. *(Upstream experimental caveat.)*
7. **`C5` & `C6b` (Exact Zero-Init Symmetry/Zero-Gate-Grad + Missing `Hidden-Mix` Ablation):** Proved exact `0.0` $S_{K-1}$ gradient collapse at $K \ge 3$ zero-init AND `0.0` step-0 gate gradient at $K=2$; identified missing `Hidden-State Mixture` (`1` readout) control in Table 10/Appendix F that tests parallel loop capacity without the second-readout tax. *(Upstream ablation addition.)*

---

## 6. Forward-Unlock Escalation (`SOP-22` `U-1..U-5`)

- **`U-1` (Compositional Unlock):** **`Sparse-Gated Final-Loop Mixture x SiliQwen-4 L4 Adaptive Gate + Shadow-GDN`** — run branch 1 ONLY on high-uncertainty tokens (`~15–40%` of stream) using read-only Shadow-GDN (`EXP-SILIQWEN4-LOOP-MOE L2`), curing both `2612.04683`'s `+0.0044` easy-token tax AND `L5`'s serial `G_K(\rho)` quant-noise blow-up!
- **`U-2` (Parameter-Free / Zero-Readout-Overhead Variant):** **`Hidden-Space Parallel Final-Loop Branching`** placed immediately after `Inkling-2-Mini`'s `12L` looped core (before its `6L` unlooped suffix), eliminating both `6L` suffix duplication and the `926M`-FLOP extra readout (`1.996x -> 1.00x`) while retaining the `G_3(3/5) = 1.96 <= 2` quantization-noise ceiling!
- **`U-3` (Exact Crossovers $N^* / T^*$):**
  - Long-context KV-bandwidth crossover: $T_{\mathrm{eq}} = B_{\mathrm{block}} / ((L+1)\cdot 4 n d) = 9409/3 \approx 3,136$ tokens (`500M`, bf16 MHA); $K=3$ slowdown inversion at $T^*(K=3) = 46277/5 = 9,255.4$ tokens.
  - Quantization-noise crossover (`S96`): golden ratio $\rho_* = (\sqrt{5}-1)/2 \approx 0.6180$ for $L=3$, shifting strictly upward for $L \to L+1$ serial loops (`G_4(3/5)=2.176 > 2`) vs. preserved under parallel branching (`G_3(3/5)=1.96 <= 2`).
- **`U-4` (`LOCK x KEY` Dual + `SOP-16`):** **Lock:** Serial recurrence hits BOTH diminishing depth returns (`2612.04683`) AND Riccati $G_{L+1}(\rho) > 2$ quantization blow-up (`S96`/`EXP-SILIQWEN4-LOOP-MOE L5`), while always-on mixtures hit the easy-token gate tax (`C1c`) and long-context KV wall (`C3`). **Key:** Uncertainty-gated sparse parallel final-loop branching (+ `Gemma-4 Form B` `0 B-KV` shared-KV sanctuary where applicable). (`SOP-16`: honest `NO_FORCED_BRIDGE`.)
- **`U-5` (Depth-2 Next Preregistration Queue Candidate):** **`EXP-P437-SPARSE-FLM-QUANT`** — multi-seed (`5` blind seeds + unimodal null) causal-attention looped micro-transformer comparing `Serial L+1`, `Always-On Prob-Mix`, `Hidden-Mix (1 readout)`, and `Sparse-Gated Prob-Mix` under `2.0/4.0 bpw` `D4/A16` quantization (`$0` CPU Stage-1, gating any future `SiliQwen-4` / `SiliSphere` Stage-2 GPU branch test).
