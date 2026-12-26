# LPI-260A Zero-Skim Full Portal Excavation Report
## NeurIPS 1989 (Optimal Brain Damage) x `facebookresearch/MemoryMosaics` x AlphaXiv `2611.sample-efficient-in-context-adaptation-sleep` (arXiv:2611.32802)

Date: 2026-12-21. Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi260_portals/`.
Privacy air-gap honored: `[REDACTED_SECRET:private_org_ref]/` and `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]/` were never accessed. All work stayed in the public workspace.
Zero-skim honored: every primary text below was fetched in full and read end to end (PDFs converted with `pdftotext`, repo code fetched raw from `main`). No title-memory substitution anywhere.

---

## 1. Portal 1: NeurIPS 1989

**URL:** `https://proceedings.neurips.cc/paper/1989/hash/6c9882bbac1c7093bd25041881277658-Abstract.html`
**Resolved title:** "Optimal Brain Damage"
**Authors:** Yann Le Cun, John S. Denker, Sara A. Solla (AT&T Bell Laboratories, Holmdel NJ)
**Venue:** Advances in Neural Information Processing Systems 2 (NIPS 1989), pages 598-605
**PDF:** `https://proceedings.neurips.cc/paper_files/paper/1989/file/6c9882bbac1c7093bd25041881277658-Paper.pdf` (8 pages, sha256 `98f70e2a...1201e`, full text extracted to `p1_obd.txt`, 478 lines, read in full)

**Abstract (verbatim sense):** information-theoretic derivation of practical, nearly optimal schemes for adapting network size; removing unimportant weights improves generalization, reduces required training examples, and improves speed; the basic idea uses second-derivative information to trade off network complexity against training set error.

**Exact equations and mechanism (extracted from the full text):**

- Eq. (1), Taylor model of the objective E around the parameter vector u, perturbation du:
  `dE = sum_i g_i du_i + (1/2) sum_i sum_j h_ij du_i du_j + O(du^3)`, with `g_i = dE/du_i` (Eq. 2a) and `h_ij = d2E/du_i du_j` (Eq. 2b).
- Three approximations: **diagonal** (cross terms discarded), **extremal** (deletion after convergence, so `g_i = 0` at a local minimum and all `h_ii >= 0`), **quadratic** (higher-order terms discarded). Eq. (3): `dE = (1/2) sum_i h_ii du_i^2`.
- **Saliency** of parameter k (recipe step 4): `s_k = h_kk * u_k^2 / 2`. Delete lowest-saliency parameters, set them to 0 and freeze, retrain, iterate (Section 2.2 recipe, 6 steps).
- Network equations: Eq. (4) `a_i = sum_j W_ij z_j`, `z_i = f(a_i)`; shared weights `W_ij = u_k` for `(i,j) in V_k`.
- Eq. (5): `h_uu = sum_{(i,j) in V_k} d2E/dW_ij^2`. Eq. (6): chain-rule expansion of the summand. Eq. (7): second derivatives back-propagated layer to layer. Eq. (8), output boundary for MSE: `d2E/da_i^2 = 2 f'(a_i)^2 - 2 (d_i - z_i) f''(a_i)`.
- **Complexity bound:** computing the diagonal Hessian is the same order of complexity as computing the gradient. **Levenberg-Marquardt approximation:** dropping the `f''` term gives guaranteed positive second-derivative estimates.
- Complexity measure: number of non-zero free parameters; contact with MDL (Rissanen 1989) and VC dimension.

**Experiments (exact numbers):** zip-code digit network, 10^5 connections controlled by 2578 free parameters, ~9300 training / 3350 test examples. Saliency-ordered deletion increases the objective far less than magnitude-ordered deletion (Fig. 1a); random deletion is off-scale bad. Predicted vs actual objective agree up to ~800 deleted parameters (~30%, Fig. 1b); beyond that off-diagonal and higher-order terms dominate. With retraining, up to 1500 parameters (60%) deleted with train/test performance almost unchanged (Fig. 2). Interactive use: excising the second-to-last layer halved the parameter count, training MSE rose 10x, generalization MSE rose only 50%, and 10-category test classification error actually decreased. Net result: factor 4 reduction interactively plus a further factor > 2 automatically, with improved speed and slightly increased accuracy.

---

## 2. Portal 2: Meta FAIR `MemoryMosaics`

**URL:** `https://github.com/facebookresearch/MemoryMosaics` (HTTP 200, title confirmed: "Memory Mosaics are networks of associative memories working in concert to achieve a prediction task").

### SOP-9: branches and PRs (exact)
- Branches: exactly one, `main` at sha `c2ca0e88c5c89fc18a0a9465d6f7a1c3c8ea8faf`. No non-main branches exist.
- Pull requests: exactly one in history, PR #1 "adding nanoMosaic", state **closed**. Zero open PRs.
- Tree: 205 entries, not truncated. Top level: `configs/` (18), `model/` (36), `training/` (11), `dataloader/` (8), `cluster_corpus/` (8), `inference/` (4), `tokenizer/` (4, Mistral-7B tokenizer), `launchers/` (3), `tools/` (2), `figure/` (2), `vanilla_memory_mosaics/` (103, the separate ICLR 2025 code), plus README/LICENSE/requirements.

### README (read in full) and linked papers (all fetched and read in full)
- News: 2026.10 release of Memory Mosaics+ and Two-stage Memory Mosaics+ code per **arXiv:2610.20782 "Open-world AI: a tale of three requirements"** (Jianyu Zhang, Leon Bottou); NeurIPS 2025 **"Memory Mosaics at scale"** (10B parameters, 1T training tokens, Oral top 0.36%); ICLR 2025 **"Memory Mosaics"**.
- Architecture table maps each variant to a paper and a config: `vanilla_memory_mosaics/` (ICLR 2025), `memory_mosaics_v2.yaml` (NeurIPS 2025), `memory_mosaics.yaml`, `memory_mosaics+.yaml`, `two-stage_memory_mosaics+.yaml` (arXiv 2610.20782).
- Data loaders: `pretrain` (packed documents) and `cluster` (k-means over document embeddings, each sequence packed from one semantic cluster = related tasks; FAISS required, numpy 2 pin).
- Baselines trained with identical code and data: Transformer (softmax + RoPE), Hybrid SWA, Hybrid DeltaNet, DeltaNet, Transformer+, two-stage Transformer+.

### Core code (fetched raw from `main`, read in full: `model/mosaics/{memory,leaky_average,model,block,config}.py`)

**`memory.py` (`MosaicsMemory`)** docstring verbatim mechanism: "Gaussian kernel regression over key/value pairs of the past. For each head, a query q_T reads the memory as sum_i softmax_i(q_T . k_i) v_i where k_T = phi(x_T, x_{T-1}, ...) a unit-norm leaky average of projected inputs (or phi(x_T) alone, plain); q_T = beta(n) * k_T, the query is the key scaled by a bandwidth beta(n) = b1 * n^a + b0 that sharpens as the memory size n grows; v_T = psi(x_{T+1}, x_T), unit-norm interpolation of the next and current projected input: the value looks one token ahead. Because v_T carries x_{T+1}, a query never reads its own position."
- Scopes: `short` (n = position in document, capped at window), `long` (n = tokens behind the skip), `cluster` (n = tokens in earlier documents). One class serves all three; the scope decides the mask (`model.common.mask.memory_mask`) and n.
- `lookahead_values`: `v_t = normalize((1 - interp) * xv_{t+1} + interp * xv_t)` per head.
- `_bandwidth`: `beta(n) = b1 * n^a + b0` per head, computed in fp32 regardless of parameter dtype; `b0 = exp(clamp(bandwidth_bias, max=10))`, `b1 = exp(clamp(bandwidth_scale, max=10))`, `a = clamp(|bandwidth_exponent|, max=1)`. Init: bias 1.5, scale 1.5, exponent 0.33333, value_interp ~ U(0,1), value_scale 0.
- Keys: with `leaky_key`, `proj_kf = Linear(dim, H*(d+2))` emits [key features | per-head decay logits | per-head input-gate logits]; keys computed by `chunked_leaky_average` with `recurrence_chunk_size=1024`, `recurrence_padding=256` (each chunk restarts from zero after `padding` warm-up tokens; decay -inf on pad resets state; the recurrence is causal so right-padding leaves outputs unchanged). Plain mode: `normalize(proj_kf(x))`.
- Values: `proj_v = Linear(dim, H*d + H)`; optional read gate `sigmoid(gate_logits)`; at decode time the previous token's value is completed one step later (`off=1` in the cache write).
- Query: `q = xk * beta(n)`; read via FlexAttention (`scale=1`) or SDPA with a key mask; rows that may read nothing contribute exact zero (NaN guard).
- Output: per-head gain `exp(clamp(value_scale, max=15))`, optional gate multiply, then `proj_out = Linear(H*d, dim)`. `see_self = False`, `uses_mask = True`.

**`leaky_average.py` (`LeakyAverage`)** docstring verbatim: "Recurrence: y_t = omega_t * y_{t-1} + u_t. Pre-processing: omega = exp(-|decay_logits|) in (0,1]; gate = exp(clamp(gate_logits, max=15)) > 0 bounded; u = gate * x. Post-processing: F.normalize(y, dim=-1) / sqrt(n_decays_per_head)." A custom bf16 CUDA kernel (`cuda/gatesum_slim`, JIT-built, fp32 accumulation, `--use_fast_math -O3`, `maxrregcount 60`) is tested against `leaky_avg_reference`, a plain exact differentiable PyTorch loop that is the specification. `forward_cache` mutates the prior state in place; `forward_state_pad` handles prefill.

**`config.py` / `block.py` / `model.py`:** memory types per scope (short: mosaics/attention/deltanet; long, cluster: mosaics/attention); key features (leaky_average, plain); layouts (flat, short_flat, short_long_cluster) attaching memories to the residual stream before `x += ffn(norm(x))`. Defaults: `short_mem_window_size=128`, `long_mem_skip_size=128`, `cluster_mem_skip=True`, layout `short_long_cluster`. Hard constraint: a mosaics long memory needs `long_mem_skip_size >= 1` because its value holds x_{t+1} (skip 0 would let a query read its own target). Cluster memory requires `attn_bias_type: doc_causal`. Training augmentation: `random_long_mem_skip_size` drawn per (seed, step, rank).

### Linked paper A: ICLR 2025 "Memory Mosaics" (Zhang, Nolte, Sadhukhan, Chen, Bottou)
PDF `https://proceedings.iclr.cc/paper_files/paper/2025/file/59c3ac496e6fe7be0c2c2b95014e2210-Paper-Conference.pdf` (sha256 `3f3508b8...a2a8f1`, 2216 lines, read in full). Exact equations:
- Eq. (1): retrieval as conditional expectation `f(k; {(k_i,v_i)}) = E(V | K = k)`; permutation invariance (exchangeability) of stored pairs.
- Eq. (2): **Nadaraya-Watson Gaussian kernel regression** `f = (1/Z) sum_i exp(-beta ||k - k_i||^2) v_i`, `Z = sum_i exp(-beta ||k - k_i||^2)`; footnote: converges to the true conditional expectation as n grows with bandwidth shrinking like sqrt(n) (Nadaraya 1964, Watson 1964).
- Eq. (3): when all keys share the same squared norm, Eq. (2) becomes softmax attention: `f = sum_i exp(beta k^T k_i) v_i / sum_j exp(beta k^T k_j)`.
- Eq. (4)-(5): keys from the past `k_T = phi(x_T, x_{T-1}, ...; w)`; values may peek into the future `v_T = psi(x_{T+1}, x_T, ...; w)`; no future leak because the output y_T never reads v_T itself.
- Eq. (6): language feature extractors: `k_T = Norm(k_bar_T)` with `k_bar_T = k_tilde_T + lambda_phi k_bar_{T-1}`, `k_tilde_T = W_phi x_T` (leaky average); `v_T = Norm(v_bar_T)` with `v_bar_T = v_tilde_T + lambda_psi v_tilde_{T+1}` (convolution over t and t+1). Unit-norm keys mean the trainable beta sets the effective bandwidth.
- Eq. (7): unrolled retrieval `y_T = sum_{i=1}^{T-1} exp(beta k_T^T k_i) v_i / sum_{j=1}^{T-1} exp(beta k_T^T k_j)`; the main diagonal is excluded (T-1 bound) because values look one step ahead; no position encoding; no query/key distinction; a single memory layer suffices for induction heads (transformers need at least two).
- **Predictive disentanglement** (Section 4): training is a meta-learning process that splits the prediction task into disentangled sub-tasks assigned to memory units; because the NW estimator converges to stationary conditional expectations, each unit is driven to produce a good conditional expectation as early as possible (minimize required context length).
- Three-moons toy (Section 5): 54 parameters, Nh=1 vs Nh=3 units, fixed beta=50, complex 3x3 matrices W_phi, W_psi, W_z; identity matrices are the optimal solution; single head needs lcm(p1,p2,p3) observations, three heads need only max(p1,p2,p3).
- Persistent memory units (Section 6, Sukhbaatar et al. 2019): fixed key/value arrays learned at training time, FFN reinterpreted as memory, routing between layers.
- Section 7: BABI Stories corpus (Mixtral-8x7B-generated tiny stories, 2.2M train stories, 474,704,907 tokens), GPT2-small-matched architecture (d=768, 12 heads, seq 512, no positional encoding). Results: parity with transformer on iid loss; Memory Mosaics outperform after ~50 tokens on out-of-distribution Simple English Wikipedia (Fig. 8); dominate REG BENCH in-context learning across three orders of magnitude of training set size (Fig. 9), while baselines memorize training environments but fail OOD (Table 3). Attention patterns are flat with recency emphasis, unlike transformer attention sinks (Figs. 14-16); leaky coefficient lambda_phi widens the recency pick.

### Linked paper B: arXiv:2610.20782 "Open-world AI: a tale of three requirements" (Zhang, Bottou, 14 Oct 2026)
PDF `https://arxiv.org/pdf/2610.20782` (sha256 `f88f20f6...7a29`, 2138 lines, read in full). Key exact content:
- Four-part decomposition: shared input extractor phi, shared output extractor psi, affine decoder A, and the only task-specific part, an **inner learner f** fitted at inference time on the support set.
- Eq. (3) objective decomposition: total error = irreducible sigma_tau^2 + representation loss `E_tau[l_theta(l) - sigma_tau^2]` + inner-learner loss `E_tau[l_f(theta, l)]`; cross term vanishes (holds for any Bregman divergence, hence cross-entropy).
- **Consistency requirement:** an inner learner is consistent if `l_f -> 0` as l grows; fixed-size states (RNNs, SSMs), sliding windows, and strongly decaying positional encodings are explicitly excluded (footnote 7). RoPE attention is inconsistent: positional decay bounds effective memory and its kernel has no bandwidth schedule that narrows as context grows.
- **Predictive disentanglement** (Eq. 4): group-wise factorization `E[gamma | z, tau] = (eta_tau_1(z_1), ..., eta_tau_G(z_G))`; sample complexity governed by sub-problem dimension m/G (Stone 1985).
- **Optimal mixing of target and related tasks** (Section 2.3.2, with proof): `eta_hat = alpha eta_hat_t + (1 - alpha) eta_hat_r`; minimizing `E[(eta_hat - eta_t)^2] = alpha^2 Var_t + (1 - alpha)^2 (Var_r + delta^2)` gives **`alpha* = (Var_r + delta^2) / (Var_t + Var_r + delta^2)`**, where delta is the mechanism discrepancy.
- Architecture groups: (a) basic {Mosaics, attention, DeltaNet}; (b) modern hybrids (DeltaNet/SWA interleaved with full nope attention); (c) "+" models with a separate short memory (window w=256) and a long memory skipping the s most recent pairs (s ~ U[64,256] in training, 64 at inference); (d) **two-stage** models splitting the long memory into target-task and related-task parts, each normalized separately.
- Mosaics inner learner (verbatim): Gaussian kernel regression with query equal to key; keys `k_bar_t = g_t W_k x_t + lambda_t k_bar_{t-1}`, `k_t = k_bar_t / ||k_bar_t||`, input-dependent `lambda_t in (0,1)`, `g_t > 0`; values are weighted averages of projections at t and t+1 with unit norm; prediction `y_t = (1/Z_t) sum_{i=1}^{t-1} exp(beta k_t^T k_i) v_i` with **`beta = beta_1 t^beta_2 + beta_0`** (bandwidth 1/beta scales with position t); output scaled by a sigmoid gate. The learning module has 25% fewer parameters than attention (3d^2 vs 4d^2, shared key/query projection).
- Experiments (1.5B and 8B, identical data mixture: Cosmopedia, NemotronCC-high, open-web-math, arXiv, Gutenberg, ShareGPT; 1200 k-means clusters, 1150 train / 50 held out): Table 1, Memory Mosaics improve monotonically with training length l (64k best at every eval length, and GSM8K after math SFT rises with l); Table 2, Transformer/DeltaNet/Hybrid SWA/Hybrid DeltaNet all degrade or flatten with l (sign flips); Table 3, raising the number of groups G (heads) helps Memory Mosaics and hurts Transformer and Hybrid SWA; Fig. 6, two-stage models keep improving as related tasks accumulate while one-stage models peak and decline, at both 1.5B and 8B. Appendix A (linear Gaussian case): with OLS inner learner, discarded signal `E_tau[l_theta(inf) - sigma_tau^2] = tr(M (I - P_V))` (Prop. 1), minimized by any V whose whitened row space spans the top-m eigenvectors of M (Prop. 2), minimum = sum of tail eigenvalues. Appendix I: the two-stage model never computes alpha*; each part is a normalized average of unit-norm values whose magnitude approaches 1 when retrieved values agree and falls toward 0 when they disagree, so the balance shifts implicitly with concordance.

### SOP-10: author graph (public repos, `isPrivate == false` checked via GitHub API)
- `leonbottou` (Leon Bottou): 9 public repos. Adjacent: `pymanopt` (optimization on manifolds), `torch7-custom`. Remainder are retro-computing (crasm, CParser, bzz, kegs-universal, gigatron-rom, PS2KeyAdvanced, homebrew-core). No memory or continual-learning repos.
- `niklasnolte` (Niklas Nolte): 25 public repos. Adjacent: `MonotonicNetworks`, `monotonic_tests`, `ZipIt` (merging models solving different tasks), `ForestDiffusion`, `easy_grokking`, `qpth` (differentiable QP solver), `grok`. No direct associative-memory repo.
- `beidichen` (Beidi Chen): 1 public repo (profile configuration only).
- `Jianyu-Zhang`: 0 public repos. `sangyunlee`: 0 public repos. `giuliafanti`: login not found. `XiaoDongLiu`: login belongs to an unrelated developer, not the Microsoft Research author.
- The MemoryMosaics code lives under the `facebookresearch` org, not personal accounts; no adjacent public memory/continual-learning repos were found in the author graph.

---

## 3. Portal 3: AlphaXiv `2611.sample-efficient-in-context-adaptation-sleep`

**URL:** `https://www.alphaxiv.org/pdf/2611.sample-efficient-in-context-adaptation-sleep` (returns an HTML viewer page; followed to the primary source per SOP-18).
**Underlying arXiv:** `https://arxiv.org/abs/2611.32802` and PDF `https://arxiv.org/pdf/2611.32802` (sha256 `b46ff308...0491`, 4013 lines extracted, read in full).
**Exact title:** "Sample-Efficient In-Context Adaptation via Sleep"
**Authors:** Sangyun Lee (CMU), Zhang Enyan (Yale), Michael Xu, Hao Tang, Zinan Lin, Weijia Xu, Chris Quirk, Jianfeng Gao, Giulia Fanti (CMU), Xiaodong Liu (Microsoft Research). arXiv:2611.32802v1 [cs.LG], 24 Nov 2026.

**Mechanism (exact):** sleep = N recurrent forward passes over a chunk of context to refine representations; prior work (Lee et al. 2026, arXiv:2605.26099) showed benefits for long-context reasoning in SSM-attention hybrids with context eviction; this paper adapts sleep to attention-only transformers, refines the **KV cache** instead of fast weights, and retains the full context without eviction.
- Wake phase: normal autoregressive decoding, one forward pass per token. After every W tokens (sleep window), the model sleeps: N-1 additional depth-recurrent passes over the completed window refine its KV cache; each token receives N forward passes in total. Done in both training and inference.
- Eq. (1)-(3): standard attention `q_t = W_Q h_t`, `k_t = W_K h_t`, `v_t = W_V h_t`; `o_t = V_{1:t} softmax(K_{1:t} q_t / sqrt(d))`; batched form with causal mask M.
- **Eq. (4), retention gate:** `alpha_K = sigmoid([K_new, K] theta_{alpha,K}^T + b_{alpha,K})`, elementwise, with learned `theta in R^{d_KV x 2 d_KV}`; separate gate parameters for values.
- **Eq. (5), gated update:** `K <- (1 - alpha_K) * K_new + alpha_K * K` (same for V). The gate controls what is retained in the cache independently of forward-pass dynamics (which are controlled by AttnRes); it adds < 2% parameters.
- Training: loss applied only to the first-loop output; refinement passes (l >= 2) use **bidirectional attention** within the window (no causal mask needed since they do not predict current-window tokens); backpropagation runs through the entire computation including all N recursions; gradients are not truncated across windows.
- AttnRes (Attention Residuals, Kimi Team 2026b) with block size 4; 1/16 of hidden dimension allocated to routing (Su 2026 low-rank attention residuals).
- Setup: DCLM pretraining, 4096 context, SmolLM-2 architecture and tokenizer, Marin scaling ladder (d512 to d2048, 6 to 18 layers, up to 1.2B non-embedding params), Muon optimizer, W = 256 default, YaRN extension to 16k for d2048/TP30.

**Benchmarks (exact):** on held-out 2025 code (Repo2025, 13 repositories, 41,238,528 tokens) and arXiv2025 (42,860,544 tokens), models with N=2 and N=4 match the no-sleep baseline's final-256-token loss using **2.10x and 2.39x fewer in-context prefix tokens** (d2048/TP30 after 16k extension). Few-shot gains on CoQA, five algorithmic word tasks (reversal, cyclic rotation, selective recall, symbol removal, latest assignment), HELMET-ICL (TREC-coarse/fine, NLU), and SST-2 with nonsemantic labels {foo, bar}. Loss difference drops sharply at sleep boundaries. Inference cost: no wake-time decoding overhead; cumulative decoding latency +2.6% (N=2) and +7.6% (N=4) at 128k prefix; peak memory +~1%; time to first token scales ~N. Beats block-recurrent and full-context looped baselines on the loss-vs-latency Pareto frontier (Fig. 8) despite those baselines costing ~3.7x decoding latency and 4x KV cache.

**Failure modes and limitations (exact):** sleep models have HIGHER loss than the no-sleep baseline in the first window (before the first sleep boundary), when predictions rely on weight-stored knowledge; experiments are not iso-FLOPs (sleep costs ~N x training compute per token, matched on training tokens instead); prefill is ~N x slower, so benefits are greatest in decoding-heavy scenarios; too-small W hurts GPU utilization (MFU), hence W=256; few-shot word-task accuracy is highly sensitive to demonstration formatting (Fig. 18); N=2 sometimes ties or beats N=4 on individual tasks (CoQA, SST-2); the d2048/TP90 N=2 run could not be completed because compute access was terminated; short-context tasks (< W) show no sleep benefit, confirming the gain comes from in-context adaptation, not extra memorized knowledge; test-time W changes are tolerated (W=192 best for a W=256-trained model).

---

## 4. Nested link DAG

```
Portal 1: NeurIPS 1989 "Optimal Brain Damage" (Le Cun, Denker, Solla)
  - PDF: proceedings.neurips.cc/paper_files/paper/1989/file/6c9882bbac1c7093bd25041881277658-Paper.pdf
  - cited within Portal 2 open-world paper: LeCun 2022 (JEPA path towards autonomous machine intelligence)
  - local braid target: sleep-paper track Layer 1/2 (Hessian eigenbasis H = X^T X, Woodbury-Tikhonov filter)
  - local braid target: Tidepool LPI-239 Engram pruning / G2 BPB gradient retention

Portal 2: github.com/facebookresearch/MemoryMosaics (main @ c2ca0e8, PR #1 closed "adding nanoMosaic")
  - README -> ICLR 2025 "Memory Mosaics" (openreview IiagjrJNwF; PDF 59c3ac49...; code vanilla_memory_mosaics/)
  - README -> NeurIPS 2025 "Memory Mosaics at scale" (PDF 3767842e...; config memory_mosaics_v2.yaml)
  - README -> arXiv:2610.20782 "Open-world AI: a tale of three requirements" (code configs/mosaics/*.yaml)
  - ICLR paper -> BABI Stories dataset + this repo (self-loop); cites Bietti et al. 2023 "Birth of a transformer" (Bottou co-author)
  - open-world paper -> repo code link; cites Györfi et al. 2002 (NW consistency), Stone 1985, Zhang & Bottou 2023/2026
  - code: model/mosaics/{memory,leaky_average,block,config,model}.py + cuda/gatesum_slim kernel

Portal 3: alphaxiv.org/pdf/2611.sample-efficient-in-context-adaptation-sleep
  - viewer page -> arXiv:2611.32802 (abs + PDF), v1 24 Nov 2026
  - cites Lee et al. 2026 arXiv:2605.26099 "Do language models need sleep?" (prior sleep work; ALREADY excavated in local track FINDINGS_LPI59_PORTAL_SYNTHESIS_DEC13.md)
  - cites Vendrell et al. 2026 (memory-efficient looped transformer), Kimi Team 2026b arXiv:2603.15031 (AttnRes), Su 2026 arXiv:2607.09694, Oomerjee et al. 2026 (bottlenecked transformers), Tandon et al. 2025 arXiv:2512.23675 (TTT-E2E), Hinton et al. 1995 (wake-sleep algorithm), Crick & Mitchison 1983
  - local braid target: sleep-paper weaver track (BRIEF_sleep_paper.md) and interp tracks
```

---

## 5. Stage A -> Stage B bare-operator extraction (Law 5)

Domain vocabulary stripped; raw mathematical primitives only:

1. **Second-order deletion saliency (P1):** quadratic Taylor model of a scalar objective around a converged parameter vector; diagonal Hessian approximation; per-coordinate deletion cost `s_k = h_kk u_k^2 / 2`; additive prediction of multi-coordinate deletion; delete-freeze-retrain iteration; second-derivative backprop at gradient cost; positive curvature estimate from dropping the activation second-derivative term (Levenberg-Marquardt).
2. **Normalized kernel regression lookup (P2):** Nadaraya-Watson estimator with Gaussian kernel `exp(-beta ||k - k_i||^2)`; unit-norm keys reduce it to softmax over inner products `exp(2 beta k.k_i)`; query equals key times a bandwidth `beta(n) = b1 n^a + b0` growing with stored-pair count n (consistency: bias vanishes as context grows); values interpolate current and next input (one-step lookahead) so the diagonal is excluded; scopes partition the readable past (window / skip / earlier documents).
3. **Leaky time-scale filtering (P2):** causal first-order recurrence `y_t = omega_t y_{t-1} + u_t` with `omega = exp(-|decay|)` in (0,1] and bounded input gate; L2 normalization of the state; chunkable scan with warm-up padding; exact reference loop as kernel specification.
4. **Gated periodic consolidation (P3):** every W steps, N-1 extra recurrent passes refine a stored key-value cache; elementwise retention gate `alpha = sigmoid([K_new, K] theta + b)`; convex update `K <- (1 - alpha) K_new + alpha K`; loss only on the first pass; bidirectional attention during refinement; without the gate, sharp loss spikes at consolidation boundaries.
5. **Optimal static mixing of two estimators (P2 open-world):** independent zero-mean errors plus mechanism discrepancy delta; `alpha* = (Var_r + delta^2)/(Var_t + Var_r + delta^2)`; implicit realization via concordance magnitude of normalized averages of unit-norm values.
6. **Rank-m bottleneck retention (P2 open-world App. A):** discarded signal `tr(M (I - P_V))` with `P_V` the orthogonal projection onto the row space; minimized by the top-m eigenspace.
7. **Online vs offline separation (all three):** P1 separates deletion (offline, curvature-ranked) from retraining; P2 separates inference-time pair memorization from training-time feature learning (meta-learning reading); P3 separates wake decoding (online, latency-critical) from sleep refinement (offline, FLOPs-concentrated).

---

## 6. Turn-0 domain-stripped interposition (SOP-19)

Command: `python3 -I -B tools/portal_ingest_interpose.py --title "LPI-260A: NeurIPS1989 x MemoryMosaics x Sleep In-Context Adaptation" --text "<Stage-B summary of operators 1-7 above>" --json --top-k 8`
Full output saved: `turn0_interpose.json` (sha256 `dce805dd...5380`). Schema `aletheia.turn0_interpose.v1`, guard `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`.

**Pillar matrix: 5 of 7 pillars hit.**

| Pillar | Score | Matched primitives | Top archive nodes |
|---|---|---|---|
| architecture_silicon | 6 | recurrent_loop_state_transport (3: loop, recurrence, recurrent), hardware_memory_sparsity (2: bandwidth, cache), fast_transform_fourier_hadamard (1: kernel) | track-s164-fourier-mux-holosphere-v5, track-s156b-bias-monarch2-fwht-head, track-s126-holoemit-lean436-ptx-avx512, track-s189-silisphere-v5 |
| optimization_quantization | 3 | ellipsoid_affine_whitening (whitened), discrete_sign_pruning_mask (pruning), asymptotic_crossover_finite_regime (bf16) | track-s77-mellin-glu-wsp-quantization-tomography, track-s31, track-s67-blockh4, track-s175d-1p5b-lora-es |
| bio_connectome | 1 | physiological_biosignal_dynamics (spikes) | track-s162-malecns-wave22, track-s102-drosophila |
| historical_heritage | 1 | classical_exact_operators (recurrence) | track-s164, track-s138, repo:Foundation-0/bayt-al-hikma |
| verification_swarm | 1 | eval_governance_efficiency (cache) | track-s160-wave21-exact-operators, track-s168, track-s201 |
| physical_engineering | 0 | none | none |
| pure_math_formal | 0 | none | none |

**Top RAG hits (all gate_status EXACT_OPERATOR_VERIFIED):** track-s24-chandrasekhar-exact-operator-quintet (ppr 211/31250), track-s26-counterfactual-world-models-holonomy (arXiv:2611.24778v1), track-s23a-ck-helicity-knotted-flux-fft, track-s46-von-neumann-closure-energy-obstructions, track-s119-barrington-su2-dag-compiler, repo:Moissanite-Labs/silikernels, track-s259-wall-breaker-continuum, track-s97-recursive-weight-space-hill-climb.

Interpretation: the strongest collision is with the architecture/silicon pillar (recurrent state transport, cache/bandwidth hardware primitives), which is exactly where Tidepool and the HoloSphere/SiliKernels tracks live; the quantization pillar collision (pruning, whitening, bf16 finite-regime) is where OBD saliency and the sleep-paper Woodbury-Tikhonov work live.

---

## 7. Concrete cross-pollination and braiding (SOP-22/22b)

### 7.1 Tidepool (LPI-239, pure C++20 AVX-512 spherical diffusion, onona TwinHead, Engram hashed n-gram memory, chorus-grad Sigsoftmax, G2 BPB, Eq. 10 R_ret gradient retention)

Operator-level transfers, each certified by an exact verifier check (no vocabulary smuggling: only the mathematical operator crosses):

1. **OBD saliency as an exact deletion order for Engram entries.** Operator: `s_k = h_kk u_k^2 / 2` with delete-freeze-retrain. In pure integer/SIMD C++20, the diagonal curvature `h_kk` can be estimated by a second difference of the scalar loss along coordinate k (the Levenberg-Marquardt-style positive estimate `2 f'(a)^2` analog, verifier checks `p1_lm_*`), giving a magnitude-independent pruning order for the hashed n-gram table. The matched null `p1_offdiagonal_null_*` certifies exactly what is lost when cross terms are ignored (gap = `h12 m1 m2`), which bounds the error of any diagonal approximation in Engram.
2. **Bandwidth schedule for Engram lookup sharpness.** Operator: `beta(n) = b1 n^a + b0` growing with stored-pair count n (checks `p2_bandwidth_*`). Engram's associative read can sharpen as the table fills, in fixed-point integer arithmetic with the same monotone schedule; the code computes beta in fp32 precisely because bf16 rounding would shift every score, an equally relevant warning for fixed-point Tidepool lanes.
3. **Leaky-average causal scan as Engram feature extractor.** Operator: `y_t = omega_t y_{t-1} + u_t` (checks `p2_leaky_*`). The closed form, causality, and the conservation bound `0 <= y_t <= sum_{s<=t} u_s` (for `0 < omega <= 1`, `u >= 0`) give an exact overflow-free fixed-point bound for AVX-512 lanes; the chunked-restart equivalence (`p2_chunked_*`) certifies that chunked SIMD scans with warm-up padding produce exactly the restarted-scan values, so tiling does not change semantics.
4. **NW = softmax reduction for chorus-grad Sigsoftmax.** Operator: with unit-norm keys, `||k - k_i||^2 = 2 - 2 k.k_i` and softmax shift invariance make Gaussian kernel regression identical to normalized inner-product softmax (checks `p2_nw_unit_norm_identity_*`, `p2_nw_equals_softmax_weights_exact`, `p2_softmax_shift_invariance_exact`). Engram lookups quantized to unit-norm fixed-point keys can reuse the existing Sigsoftmax normalization hardware unchanged; the diagonal exclusion (`p2_diagonal_exclusion_changes_recall`) is the exact causality guard for G2 BPB next-token prediction (a query must never read its own position when values look one step ahead).
5. **Gated consolidation for Engram retention between diffusion steps.** Operator: `K <- (1 - alpha) K_new + alpha K` (checks `p3_gate_*`). The geometric convergence law `K_m - K_new = alpha^m (K_0 - K_new)` gives an exact iteration-count bound for consolidation loops; the no-gate null (`p3_nogate_final_equals_last_candidate`) certifies the overwrite failure mode (boundary spikes in Portal 3 Fig. 9) that the retention gate prevents, directly relevant to Eq. 10 R_ret gradient retention.
6. **Braid with the local sleep-paper track.** The sleep-paper weaver already derives the Woodbury-Tikhonov filter `W_WT(a, gamma) = W(I - (1 - gamma) a (H + aI)^{-1})` as the unique minimizer of `tr((W'-W) H (W'-W)^T) + a ||W' - gamma W||_F^2`. Portal 1's OBD is the diagonal-Hessian special case of that curvature term, and Portal 3's gate alpha plays the role of the retention coefficient gamma. Concrete braid: a diagonal-Hessian WT-NREM step, computable in pure integer arithmetic per coordinate, unifies pruning (P1), consolidation (P3), and quantization-aware retention (sleep-paper Layer 2) into one operator family.

### 7.2 Local sleep-paper / continual-learning / interpretability tracks
- The prior sleep paper (arXiv:2605.26099, Lee et al. 2026) that Portal 3 builds on is already excavated in `FINDINGS_LPI59_PORTAL_SYNTHESIS_DEC13.md`; Portal 3's new contributions relative to it: attention-only transformers (not SSM hybrids), KV-cache refinement (not fast weights), no context eviction, general non-synthetic tasks, and the Eq. 4-5 retention gate whose ablation (Fig. 9) shows boundary-spike suppression.
- Direct fold-in candidates for the sleep-paper manuscript: the Eq. 5 convex update as an exact fixed-point consolidation operator (verifier `p3_*`), the alpha* mixing law (verifier `p2_alpha_star_*`) as the statistical justification for two-stage target/related separation, and the concordance-magnitude mechanism (verifier `p2_concordance_*`) as an implicit, computation-free mixing weight.
- Interpretability (interp) tracks: MemoryMosaics' predictive disentanglement (each memory unit's value extractor precisely states what it memorizes) is an interpretability-by-construction property; the flat attention patterns without position encoding (ICLR Figs. 14-16) and the single-layer induction-head sufficiency (Eq. 7 discussion) are concrete interp targets.

### 7.3 Nemotron-Labs-Cascade-3-30B-A3B (LPI-258, hybrid Mamba-2 SSM + MoE + attention) and the quantization/architecture roadmap (Glimmer 1.5, Inkling 2 Mini, Qwen 4, Gemma 4)
- The open-world paper's consistency analysis maps directly onto the hybrid: DeltaNet/SSM layers have fixed-size states (explicitly inconsistent inner learners, footnote 7), RoPE attention has positionally bounded memory (inconsistent), and full nope attention lacks a narrowing bandwidth schedule (inconsistent). Table 2 shows all such hybrids degrade with longer training length. Proposal: add a Mosaics-style kernel-regression memory scope (consistent inner learner, bandwidth `beta = beta_1 t^beta_2 + beta_0`) to the attention layers of Cascade-3, or apply two-stage target/related separation at evaluation time (Fig. 6 gains).
- Portal 3's sleep mechanism applies to any transformer stack: periodic KV-cache refinement every W tokens with N-1 extra passes and the Eq. 5 retention gate. For a hybrid Mamba-2 + attention model, sleep passes can refine both the SSM state and the KV cache. Latency profile (no wake-time overhead, prefill ~N x slower, +2.6%/+7.6% cumulative decode at 128k) is directly relevant to the RTX 3080 and Apple Silicon M1 Max quantization roadmap: the 2.10x/2.39x fewer-context-tokens sample-efficiency gains at N=2/N=4 compound with quantization, since fewer required context tokens means a smaller effective KV-cache footprint at fixed quality.
- Roadmap braid: OBD saliency (P1) gives a curvature-ranked, magnitude-independent pruning order for the quantization tracks (Glimmer 1.5, Inkling 2 Mini, Qwen 4, Gemma 4), and the sleep-paper Woodbury-Tikhonov filter already unifies Hessian-basis retention with quantization noise floors (`a(b) ~ 4^{-b}`); Portal 2's `tr(M (I - P_V))` discarded-signal law (verifier `p2_prop2_*`) gives the exact criterion for which directions a low-rank or quantized representation must keep.

---

## 8. Stage-1 exact toy-operator verification

File: `verify_lpi260a_memory_sleep.py` (sha256 `8a4b5367...e331b`).
Rules honored: exact `int`/`Fraction` arithmetic only; zero float literals, zero complex literals, zero bare asserts (all failures raise `ValueError`); softmax identities verified as exact cross-multiplied Laurent-polynomial identities in a formal variable E (exp of a nonzero rational is irrational).

**Result: 76 checks PASS (19 Portal-1, 42 Portal-2, 15 Portal-3), runtime ~27 ms per mode.**

| R4 mode | rc | stderr | stdout SHA-256 |
|---|---|---|---|
| `python3 -I -B` | 0 | 0 bytes | `c3906da6e5f3b8cca781f1034444b2153efdc186f409314cfa5d2964843c2015` |
| `python3 -I -O -B` | 0 | 0 bytes | `c3906da6e5f3b8cca781f1034444b2153efdc186f409314cfa5d2964843c2015` |
| `python3 -I -B -W error` | 0 | 0 bytes | `c3906da6e5f3b8cca781f1034444b2153efdc186f409314cfa5d2964843c2015` |

Outputs byte-identical across all three modes (`cmp` clean). Check groups:
- **P1 (19):** Eq. 3 exactness on a diagonal quadratic; per-parameter saliency = exact deletion increase (x4); saliency-sum multi-delete prediction; off-diagonal matched null (gap exactly `h12 m1 m2`); saliency vs magnitude ordering divergence; Eq. 8 output boundary `2 f'^2 - 2(d-z) f''` vs direct expansion `30a^4 - 12ad` (x4 points); Levenberg-Marquardt nonnegativity and exact gap (x6).
- **P2 (42):** unit-norm key identity `||k-k_i||^2 = 2 - 2k.k_i` (x3); integer-logit NW vs softmax weight equality as exact polynomial identities; logit shift constant `-2 beta`; softmax shift-invariance lemma; equal-logit weights sum to 1 and recall = exact mean; diagonal-exclusion changes recall (exact rational-function inequality); bandwidth schedule at n=0, monotone in n for a in {1,2}, constant for a=0, exponent clamp; memory-size scope semantics (short clamp, long skip); leaky closed form, causality, conservation bound; chunked restarted-scan equivalence, locality under old-input perturbation, padding-0 equals reference; concordance norm formula `(1/n^2) sum v_i.v_j`, all-equal = 1, opposite pair = 0; alpha* value 5/6, derivative zero, closed-form minimum, grid optimality, matched nulls (delta=0 gives alpha*=1/2; pooling at 1/2 strictly suboptimal for delta>0; monotone in delta); projection idempotency and symmetry; discarded signal = tail sum for top-2; enumeration of all six coordinate 2-subspaces with unique top-2 minimizer; rotated subspace strictly worse with exact value 132/25.
- **P3 (15):** sigmoid(0) = 1/2 exactly; convex weights sum to 1, betweenness, exact value; alpha=0 overwrite and alpha=1 retention extremes; iterated geometric convergence `K_m - K_new = alpha^m (K_0 - K_new)` for m=1..6; two-window no-gate null (final cache = last candidate exactly) vs gated closed form with exact retained fraction `a(1-a)`; wake-sleep pass-count invariants (events, partition, total passes, per-token N).

---

## 9. SOP-27 recursive why-peel (T1-T4 sieve)

- **T1, why these three portals converge:** all three are instances of one primitive pair: a **normalized weighted average over stored pairs under a causality mask** (retrieval), plus a **retention rule deciding what persists** (consolidation). 1989 decides retention by curvature (delete low-saliency weights); MemoryMosaics decides retrieval by similarity (NW kernel over leaky-average keys) and retention by decay (leaky average) plus scope masks; 2026 sleep decides retention by a learned gate (Eq. 5) applied offline every W tokens.
- **T2, why each works:** OBD works because at a converged minimum the first-order term vanishes and the diagonal quadratic model makes deletion cost additive and computable at gradient cost (Eq. 3, Section 2.1). NW retrieval works because unit-norm keys collapse the Gaussian kernel to softmax over inner products, and the bandwidth schedule growing with n makes the estimator consistent (bias vanishes as context grows), unlike RoPE attention whose positional decay bounds effective memory (open-world Section 3.2, footnote 7). Sleep works because extra depth-recurrent passes refine the cache offline, the loss on loop 1 only keeps wake predictions causal, and the retention gate separates what is computed from what is kept (Fig. 9 ablation).
- **T3, certified mathematical bedrock (all verified exactly in the verifier):** (i) saliency additivity under a diagonal Hessian and its exact failure gap `h12 m1 m2` off-diagonal; (ii) the NW-to-softmax reduction via `||k-k_i||^2 = 2 - 2 k.k_i` plus softmax shift invariance; (iii) leaky-scan closed form, causality, conservation bound `0 <= y_t <= cumsum(u)`, and chunked-restart equivalence; (iv) convex gate update with geometric convergence `alpha^m` and the no-gate overwrite null; (v) alpha* mixing optimality with matched nulls; (vi) projection idempotency and top-m eigenspace optimality of the discarded signal `tr(M(I-P_V))`.
- **T4, sharp obstruction:** the convergence is NOT a single unified operator. The three retention rules draw on different information sources: second-order curvature (OBD), first-order similarity plus decay (Mosaics), and a learned first-order gate (sleep). The shared bedrock is only the normalized-weighted-average-plus-retention skeleton. For Tidepool specifically, exact OBD saliency requires per-parameter `h_kk`, which in pure integer SIMD needs either a second-order backprop pass (roughly doubling memory traffic) or a finite-difference proxy that breaks exactness; the verifier certifies the algebra, and the off-diagonal null quantifies exactly what any diagonal approximation loses, but the hardware realization must consciously choose its approximation point. That choice, not the algebra, is the real engineering decision.

---

## 10. Artifacts in this workspace

| File | SHA-256 (prefix) | Note |
|---|---|---|
| `p1_abstract.html`, `p1_obd.pdf`, `p1_obd.txt` | `98f70e2a...` (PDF) | Portal 1 primary text, 8 pages |
| `p2_repo.html`, `p2_readme.md`, `p2_tree.json`, `p2_code/*.py` | - | Portal 2 repo, README, tree, core code |
| `p2_mm_iclr2025.pdf/.txt` | `3f3508b8...` | ICLR 2025 Memory Mosaics paper |
| `p2_openworld.pdf/.txt` | `f88f20f6...` | arXiv:2610.20782 open-world paper |
| `p3_alphaxiv.bin`, `p3_abs.html`, `p3_sleep.pdf`, `p3_sleep.txt` | `b46ff308...` (PDF) | Portal 3 viewer page, abs page, arXiv PDF, full text |
| `turn0_interpose.json` | `dce805dd...` | SOP-19 Turn-0 output |
| `verify_lpi260a_memory_sleep.py` | `8a4b5367...` | Stage-1 exact verifier, 76 checks |
| `out_1.txt`, `out_2.txt`, `out_3.txt` | `c3906da6...` (all three) | 3-mode R4 stdout, byte-identical |
| `REPORT_LPI260A_MEMORY_SLEEP_ML.md` | this file | zero-skim report |
| `RECEIPT_LPI260A_MEMORY_SLEEP_ML.md` | companion | <= 25 lines |
