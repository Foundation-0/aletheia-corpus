# Dory 2.0 4B · KV repair and fine-tuning blueprint

**KG-336A/B · 24 Dec 2026 · Design audit, $0 spent.** Start with paired BF16 replay and fit A locally. Use B only for a reproducible residual gap. Test C against A at equal total bytes. Keep `per_loop` as the reference and fallback. The proposed full laptop pack is **2,738,378,240 B (2.5503 GiB)**. Its runtime, accuracy and actual GPU peak remain unmeasured.

**Evidence boundary.** The audit reconciled the local config, index, both tensor headers and source snapshots. There are no Dory activation traces, paired GDPval logs or laptop allocator traces in those inputs. Counts below are exact for the specified layouts. Thresholds, quotas, memory reserves and loss weights are proposed engineering decisions. In particular, **13/29/52 are Koi-4B failures and +17–19% counts agent turns**. Neither is a measured Dory 2.0 token-length effect.

## 1. The cache contract and three repairs

### Physical layers and the implementation boundary

All local paths are relative to this file. `H/` denotes `dory2_raw/hf/files/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/` and `G/` denotes `dory2_raw/github/`. Base `nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16` has revision `d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be` in `dory2_raw/hf/nvidia__NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16_meta.json`. Use zero-based physical layer IDs and one-based passes \(i=1,\dots,k\).

| Block | `H/config.json`, `layer_types` in order | GDP indices | NoPE GQA indices | Squared ReLU |
|---|---|---|---|---|
| Prelude I, 0–13 | `GMGMGAMGMGMGAM` | 0,2,4,7,9,11 | **5,12** | 6 |
| Shared R, 14–37 | `GMGMGAMGMGMGAMGMGMGAMGMG` | 14,16,18,21,23,25,28,30,32,35,37 | **19,26,33** | 10 |
| Coda O, 38–51 | `MGMGAMGMGMGMGM` | 39,41,44,46,48,50 | **42** | 7 |

Here G/A/M mean `linear_attention`/`full_attention`/`mlp`. The source shorthand in `G/automodel_config.py` uses `M/*/-` for these three. Executions number \(28+24k\), including \(12+11k\) GDP, \(3+3k\) GQA and \(13+10k\) MLP. In `model.layers.{19,26,33}.mixer.{q_proj,k_proj,v_proj,o_proj}.weight` the shapes are respectively \([3072,3072],[1024,3072],[1024,3072],[3072,3072]\). No bias, positional rotation or extra QK norm. Query head \(a\) reads KV head \(\lfloor a/3\rfloor\), \(a=0,\ldots,23\), \(d=128\). GDP also has `k_proj` and `v_proj`, with different shapes and semantics. Never select by suffix alone.

* **Automodel #5448** (`G/automodel_prs.json`, merge `460a256ed6ff`) explicitly restricts `recurrent_kv_cache_mode` to `Literal["per_loop"]` in `G/automodel_config.py` lines 73–76. `G/automodel_model.py` lines 128–208, 236–250 and `G/automodel_streams.py` lines 111–130 use slot \(\ell+52(i-1)\) in R, plain \(\ell\) elsewhere. For L26 the four slots are 26,78,130,182. `G/automodel_layers.py` lines 92–157, 196–240 fill on prefill, append on incremental calls and use a bottom-right causal mask with GQA. Lines 362–445 keep convolution and GDP state per slot. Packed or context-parallel inputs reject cache use (`G/automodel_model.py` lines 551–564).
* **The saved overwrite implementation is vLLM #69214** (`G/vllm_pr_69214.json`, head `46aa641c55ba`). In `G/vllm_pr_69214_files.json`, entry `vllm/model_executor/models/dory2.py`, patch lines 301–347, `cache_prefixes[:1]` and `self.attn[loop_idx if self.per_loop_kv else 0]` select one attention store. `stash` preserves the last active pass for inactive rows in mixed batches. See also `tests/models/test_dory2.py::test_loop_cache_modes`. The snapshot does not supply a training switch or a proof of speculative equivalence. In a port, write the current positions by index, advance length **once** after all loops and keep GDP slots distinct. Aliasing Automodel's appending `update` would insert duplicate tokens.

Let \(h=I(x), s_0=h, u_i=s_{i-1}+h\), \(c_i=\mathrm{MLP}([\phi(i/k),\phi(k/4)])\) for \(k\le4\). The first R input is \(2h\). Later inputs are \((1+\gamma_e(c_i))\odot\mathrm{RMS}(u_i)+\beta_e(c_i)+m_e(c_i)\odot h\). For R output \(r_i\),

\[
s_i=s_{i-1}+(\mathbf1_{i=1}+g_e(c_i))\odot\sigma(Wu_i+b)
\odot\mathrm{softplus}(\alpha_{\rm raw})\odot(r_i-s_{i-1}).
\]

The coda uses progress 1 and the same budget. At each conditioned layer put \(v=(1+\gamma_i)\odot\mathrm{RMS}(x)+\beta_i\), \(z_i=v+U(g_i\odot Dv)\), then add \((1+g_{\rm out,i})\odot\mathrm{mixer}(z_i)\) to \(x\). See `G/automodel_layers.py` lines 448–595, 644–653. Shared projection weights therefore see different inputs even at fixed position. There is no guarantee that \(z_i\) is an invertible linear transform of \(z_k\).

### What the overwrite changes and what Appendix C.2 establishes

For one head use row vectors. In single-token decode \(q=q_t^{(i)},\ L_s=q(K_s^{(i)})^\top/\sqrt d,\ p=\mathrm{softmax}(L),\ o=pV\). Freeze the query and upstream trajectory to isolate the local intervention. Set \(\Delta K_s=\mathbf1_{s<t}(K_s^{(k)}-K_s^{(i)})\) and similarly for V. The current token keeps its own pass. Exactly,

\[
\delta_s=q\Delta K_s^\top/\sqrt d,\qquad
p'_s=\frac{p_s e^{\delta_s}}{\sum_r p_r e^{\delta_r}},\qquad
o'-o=(p'-p)V+p'\Delta V .
\]

The log odds of retrieving \(s\) over \(r\) shift by \(\delta_s-\delta_r\). An original lead \(L_s-L_r>0\) flips if \(\delta_r-\delta_s>L_s-L_r\). Attention is invariant iff the perturbation is constant on valid keys, hence zero when self is included. Even then V may be wrong. A true basis change \(K\mapsto KR,\ q\mapsto qR^{-\top}\) would preserve dots. Overwrite supplies no compensating query or value transform. In a live rollout even final-pass queries can drift through earlier reads. For small perturbations across downstream operations \(F_j\), \(\Delta h_n\approx\sum_j J_n\cdots J_{j+1}e_j\) with \(J_j=DF_j\). The products can attenuate or amplify.

**Chunk boundary matters.** With a step starting at \(b\), the patch overwrites the whole new slice. Replace \(s<t\) above by \(s<b\). Tokens \(b\ldots t\) use pass \(i\) under the causal mask. A single full prefill sees no cross-pass past. Freeze the prompt chunk schedule, including prefix reuse, in every comparison. Define the primary target as one causal prompt prefill followed by singleton decode. For bounded tiled prefill, finish each logical pass across the prompt before discarding its temporary K/V, or declare a separate chunked target. Never use future final-pass KV for an earlier token.

| \(k\) | Koi `per_loop` failures / 220 | Koi `last_loop` failures / 220 | Excess | Changed R reads per decoded token |
|---|---:|---:|---:|---:|
| 2 | 1 | 13 | 12 (5.45 pp) | 3 |
| 3 | 6 | 29 | 23 (10.45 pp) | 6 |
| 4 | 12 | 52 | 40 (18.18 pp) | 9 |

`dory2_raw/arxiv/2610.12582.txt` lines 336–342, 805–813, 2124–2134, 2244–2257 identify **Koi-4B**, one run per setting, mostly timeouts, 17–19% more **turns per task**, unequal Elo subsets and changing judges. Token counts generally fell on the other tasks. Dory's own `dory2_raw/index_text.txt` lines 155–159 report about −1.4 points over ten benchmarks at four loops and lengths within 4% on eight. `H/README.md` lines 151–153, 197–207 describe the inference options. The excavation's output-token interpretation overstates the source.

A plausible path is wrong retrieval → repeated or ineffective tools → more turns → deadline. For \(N\) turns, \(W=\sum_{j=1}^{N}(t_{\rm prefill,j}+n_j t_{\rm decode,j}+t_{\rm tool,j}+t_{\rm queue,j})\), timeout \(=\mathbf1[W>D]\). Even a known change in \(E[N]\) does not determine \(P(W>D)\) or \(\sum n_j\). The table cannot be derived from the architecture.

**Falsify the mechanism.** At \(k=1,2,3,4\) replay identical prompts and forced continuations, then free-run seeded replicas with fixed tool fixtures, token caps and deadlines. Toggle K only, V only, both, and restore each of L19/26/33 individually. Include identity maps, shuffled token pairs and \(k=1\) as controls. Log per-head retrieval margin flips, output relative MSE, teacher KL, duplicate tool arguments, turns, generated tokens, censored times and all failure reasons separately. Repeat with equalized per-token time and a generous deadline. A timing-only effect or failure of same-pass restoration to reverse drift defeats the gauge explanation. Count failures on the entire denominator. Require the original 220 tasks and comparable judges before making a GDPval-specific claim.

### A · Analytic read-side alignment, no model training

For each \((\ell,k,i,h_{\rm KV})\), \(\ell\in\{19,26,33\}, i<k\), separately pair final-pass \(X\) and same-token pass-\(i\) \(Y\) for K and V, after projection and before GQA broadcast. Start with per-loop trajectories. Use 64 disjoint 512-token calibration windows across the four domains in section 3, split by document 48 fit / 16 validation. Keep independent test tasks. Accumulate FP64 sufficient statistics, equal weight per window. Check drift again on the actual student cache and after packing.

For normalized observation weights \(W\) and weighted means, put \(X_c=X-\bar X,\ Y_c=Y-\bar Y,\ C=X_c^\top W Y_c,\ G=X_c^\top W X_c\). Fit \(Y\simeq XM+b,\ b=\bar Y-\bar X M\).

* **Orthogonal** \(C=U\Sigma V^\top,\ R_{\ell,i}=UV^\top\) minimizes weighted squared error over \(O(d)\) by maximizing \(\mathrm{tr}(R^\top C)\). Allow reflections. Use a shared map by pooling aligned head rows, or fit each KV head.
* **Ridge toward identity** \(M=(G+\lambda I)^{-1}(C+\lambda I)\) minimizes the same error plus \(\lambda\|M-I\|_F^2\). Solve by Cholesky. Choose \(\lambda/\max(\mathrm{tr}(G)/d,10^{-12})\in\{10^{-4},10^{-3},10^{-2},10^{-1},1\}\) by held-out logit KL. Fall back to identity for a constant source with no validated benefit.

**Kernel.** For past keys use \(qM_K^\top\) and add \(qb_K^\top/\sqrt d\) to the past log-sum-exp. Score current keys unmodified. Merge both log-sum-exp values to get past mass \(\rho\). For separately normalized past and current means return \(\rho(\bar V_{\rm past}M_V+b_V)+(1-\rho)\bar V_{\rm current}\) before `o_proj`. Empty past gives \(\rho=0\). A past-only bias cannot be dropped. No \(T\times d\) mapped cache.

| Scope | Shared across KV heads | Per KV head bank | BF16 bank MiB |
|---|---:|---:|---:|
| \(k=4\), 9 layer/pass pairs, K and V, affine | 297,216 | 2,377,728 | 4.53515625 |
| \(k=2,3,4\), 18 pairs, distinct budgets | 594,432 | 4,755,456 | 9.0703125 |

Counts are \(2\cdot3\sum_k(k-1)H(128^2+128)\), \(H=1\) or 8. Dropping biases gives 2,359,296 per-head-bank entries at \(k=4\). Each nonfinal read adds two \(128^2\) matvecs and one 128-dot per Q head. At four loops this is **7,077,888 matrix MACs + 27,648 bias-dot MACs** per token, plus 216 softmax merges and 27,648 value-bias adds. An implementation using \(y=y_c+\rho(y_p+b-y_c)\) costs another 27,648 subtracts and FMAs. Read 4,755,456 map bytes for one cold sweep with three-way reuse. Latency depends on fusion and locality.

**Failure test.** Exact affine recovery requires \((I-AA^+)Y=0,\ A=[X,\mathbf1]\). A centered rank increase or identical sources with different targets rules it out. Orthogonal recovery additionally needs equal centered row Gram matrices. The irreducible population squared loss for any deterministic map is \(E\,\mathrm{tr}\,\mathrm{Cov}(Y\mid X)\). Compare linear vs a held-out nonlinear diagnostic, and measure error in query-visible directions. Promote A if mean KL to matched per-loop falls ≥40% against raw last, retrieval passes section 3 and median decode penalty ≤5%. Reject A as sufficient if KL falls <20%, a domain worsens >5% or cost exceeds 10%. Otherwise retune sharing/regularization once on validation. A complete cheap fix removes the rationale for a repair-only training run.

### B · Train the native controls and repeated QKV on one H200

| Allowlist, matched once per physical tensor | Tensors | Parameters |
|---|---:|---:|
| `model.layers.14..51.loop_conditioning.*` | 380 | 152,272,384 |
| `model.loop_conditioner.mlp.{0,2}.{weight,bias}` | 4 | 197,120 |
| `model.loop_seam.{entry_norm,entry_gamma,entry_beta,input_mix,exit_gate}.*` | 9 | 3,161,088 |
| `model.state_update.{proj.weight,proj.bias,base_alpha_raw}` | 3 | 9,443,328 |
| **Native subtotal** | **396** | **165,073,920** |
| `model.layers.{19,26,33}.mixer.{q_proj,k_proj,v_proj}.weight` | 9 | 47,185,920 |
| **Default B** | **405** | **212,259,840** |

Each conditioned layer has \(3(256+1)3072+(256+1)256+2(3072)(256)=4,007,168\) parameters. QKV adds \(3(3072)(3072+2\cdot1024)\). Including `o_proj` instead of freezing it raises B to 240,571,392. Keep all GDP mixers, ordinary norms, MLPs, embeddings, head, I and O attention projections frozen. No new backbone tensors. One auxiliary binary probe adds 3,076 scalars, making **212,262,916** trainable. A4 is a separate optional draft experiment.

**Training forward.** Use a functional cache. Prefill a causal prefix through I, all R passes, O, retaining only final R KV for the last student, plus **every** GDP and conv slot. Teacher and retention branches keep per-pass KV. Score a forced continuation one position at a time, attending to committed past plus same-pass self, committing only at pass \(k\). Use the output at position \(t\) for label \(x_{t+1}\). Include at least one continuation input before evaluating a repaired read. A plain packed teacher-forcing pass gives zero exposure. Vectorize independent examples across batch. Save immutable prefix tensors for backward, checkpoint pure layer groups and preserve gradients through final K/V writes. Test gradients against a tiny unroll. If truncating BPTT, detach at declared boundaries and report it. No in-place mutation under checkpoint replay.

Let \(P_k\) be frozen BF16 base `per_loop`, \(S^L_k,S^P_k\) the tied student with last and per-pass history. All distributions see identical valid prefix IDs, template and tool results. Use full-vocabulary logits, \(\tau=2\), \(D(P,S)=\tau^2\mathrm{KL}(\mathrm{softmax}(z_P/\tau)\Vert\mathrm{softmax}(z_S/\tau))\), \(C(S)=-\log S(y)\) at temperature one. Stop teacher gradients. For assistant positions including real EOS, excluding padding, user and tool-result spans, minimize

\[
\begin{aligned}
\mathcal L={}&E_{d,k,t}\big[
0.45D(P_k,S^L_k)+0.15D(P_4,S^L_k)+0.25C(S^L_k)\\
&\qquad+0.10D(P_k,S^P_k)+0.05C(S^P_k)\big]+0.02\mathcal L_{\rm exit}.
\end{aligned}
\]

Average by valid supervised token within domain. Draw budgets in proportions \(1:2:2:5\) for \(k=1,2,3,4\). Reuse \(P_4=P_k\) when \(k=4\). The first KL isolates cache repair, the second teaches depth. This is offline distillation on verified traces. For on-policy refresh, score the student's own sampled prefixes with \(P\), use KL only on unverified tokens and keep CE on checked answers. Never import another model's token probabilities across tokenizers.

**Retention.** Use 30% original, machine-checkable IF-style constraints and general instructions, 25% stateful tool/JSON tasks, 25% math, 20% executable code, measured in supervised tokens. Split by source, generator family and template before synthesis. Exclude actual benchmark prompts, solutions, near duplicates and all test tool fixtures. Hold out IFBench at each \(k\). `dory2_raw/index_text.txt` lines 133–149 report a 0.9–3.6% **relative** IFBench decline after math/code-only depth training. If validation IF drops >0.5 pp, restore best checkpoint and test 40/25/20/15 once on development data. A mixture alone cannot guarantee retention.

**KG-335G-1, Waiting & Beating.** At fixed budget 4 use a diagnostic logit lens \(z_i=W_{\rm lm}\,\mathrm{norm_f}(s_i)\), before the coda. Define \(m_i=z_{i,(1)}-z_{i,(2)}\) for sorted logits, \(b_i=\mathbf1[m_i-m_{i-1}\ge0]\) and \(f_i\) the R-mask XOR rate from section 2. For \(i=2,3\), fit a shared binary output

\[
a_i=\sigma(w^\top\mathrm{norm_f}(s_i)+u m_i+v b_i+r f_i+c),\quad
y_i=\mathbf1[\arg\max z_i=\arg\max P_4],\quad
\mathcal L_{\rm exit}=E_{t,i}\,\mathrm{BCE}(a_i,\mathrm{sg}(y_i)).
\]

Here \(3072+4=3076\). Treat discrete indicators as detached. Gate proposals with \(b_i=1,\ m_i\ge m_*, a_i\ge a_*\). Fit thresholds on validation, compare direct margin, absolute delta and margin plus sign at matched mean depth ≤2.75. `EIM1_DUAL_SET_WHYPEEL_AND_CONVERGENCE.md` section 3.1 and `kg335g_probe/probe_kg335g_dual_whypeel.py` lines 296–375 used **4,000 simulated paths** (95.30% vs 87.67%, +7.63 pp). Test ≥1 pp additional held-out top-1 agreement and positive net throughput including lens reads, else drop the probe. The lens costs a 402,653,184-MAC head projection per inspected state. It is a proxy for a draft exit. Never substitute it for the target coda or silently leave deeper GDP slots stale. Keep target depth fixed. Rebuild skipped state before resuming a deeper draft or limit exit to a disposable proposal branch.

### C · Six-head residual sidecar with a strict-cap variant

Select **six physical (layer, KV-head) pairs out of 24**, fixed per budget. No IDs can be inferred from the headers. As a proposed adaptation of `uniq_top6`, compute \(e_{hj}\) as mean squared per-channel residual over calibration tokens and \(i<k\), summing K and V after normalizing each by its mean per-coordinate target energy plus \(10^{-12}\). Rank heads by \(u_h=e_{h,(1)}/\max(e_{h,(2)},10^{-12})\), break ties by peak then layer/head ID. Compare with peak times \(\ln(1+u_h)\), random six and six ranked by actual single-head KL recovery. Commit selection before test. An outlier in a weak head may be irrelevant.

For each selected vector \(Y_i\), take \(r=Y_i-B_i(\tilde Y_k)\), using the *decoded* final vector and \(B_i\) equal to identity or A's map. Buffer early vectors only through the current step. With normalized Sylvester \(H_{128}\), partition Walsh indices into the four cosets of a fixed 32-element subgroup of \(\mathbb F_2^7\) (top two bits fixed). Choose the highest calibration-energy coset \(J\) per stream. Write \(z=H_{128}r\) in column convention and reconstruct

\[
\hat Y_i=B_i(\tilde Y_k)+H_{128}^\top P_J^\top s\,q,\qquad
\|r-\hat r\|^2=\|z_{J^c}\|^2+\|P_Jz-sq\|^2 .
\]

Use signs for one bit, \(\{-3,-1,1,3\}\) for two. Initialize \(s=\max|z_J|/\max|q|\), alternate nearest code and \(s=\langle z_J,q\rangle/\langle q,q\rangle\) twice, round gain to FP16. A zero mask bit means no update if it beats the coded error, including ties. Store base separately. Orthogonality prevents mixing disjoint modes, it cannot restore the discarded 96 coefficients. `KG-335G-5` tested a synthetic 96/32 split and zero holes in ternary weights. Dense KV and W4 have no guaranteed free holes. This codec has no ECC claim.

**TBR-8 layout.** One temporal byte per stream per eight positions, one fixed slot per position holding a 2 B scale and \(32b/8\) B of packed codes. Skip inactive reads, count every slot for admission. Stream IDs and cosets live in the pack directory. At \(k=4\), \(6\cdot3\cdot2=36\) streams, hence \(36(1+8(2+4b))=1,764/2,916\) B per eight-token tile. Zero-fill the last partial tile. Reconstruct in attention tiles, never expand full history. For identity baseline score residuals with transformed queries and accumulate transformed V before one inverse per output head. A full FWHT costs \(128\log_2 128=896\) adds/subtracts plus normalization per vector. Count history bandwidth and bit unpacking in timing.

| Extra MiB over last, \(k=4\) | 8 Ki | 32 Ki | 64 Ki |
|---|---:|---:|---:|
| 32 modes, 1 bit | 1.72265625 | 6.890625 | 13.78125 |
| 32 modes, 2 bits | 2.84765625 | 11.390625 | 22.78125 |
| All 128 modes, 2 bits, diagnostic | 9.59765625 | 38.390625 | 76.78125 |

An additive sidecar **cannot** preserve exactly 4× R savings with the same full BF16 base. For a strict budget, encode only the six selected final K and V vectors as symmetric INT8 + one FP16 scale per vector, freeing \(12(256-130)=1,512\) B/token. The 32-mode 2-bit variant then uses \(24,576-1,512+364.5=23,428.5\) B/token averaged over a full tile, including I/O (1,464.28125 MiB at 64 Ki). Pad to the original tile cap if needed. Test INT8-only as a control because pass \(k\) now changes. Ensure current-pass self still uses fresh BF16. For \(k=1\) disable C.

Keep C only for ≥10% lower held-out KL than the best equally budgeted no-sidecar arm, ≤5% median decode penalty, and section 3 task gates. Reject if the 32-mode projection alone loses >90% residual energy and has no KL benefit. Compare storing exact per-pass L26 alone as a diagnostic (36 KiB/token total at four loops). It exceeds the strict cap.

## 2. Laptop deployment on an 8 GiB RTX 3080

### CrystalSpec weight format and calibration

**Source audit.** `H/model.safetensors.index.json` and `dory2_raw/header_model-00001-of-00002.safetensors.json` plus `dory2_raw/header_model-00002-of-00002.safetensors.json` agree on 774 BF16 tensors. For each key check shard assignment and \(\mathrm{end}-\mathrm{start}=2\prod\mathrm{shape}\). Total **4,116,202,816 parameters, 8,232,405,632 B** excluding headers. The proposed runtime layout below counts each source once. No full BF16 shadow on GPU. MiB means \(2^{20}\) B and GiB means \(2^{30}\) B.

**Pack.** Group contiguous input columns in 128s per output row. W4 uses eight signed codes per `uint32`, W8 uses signed bytes. Each group adds one FP16 scale, no zero point, hence 66 or 130 B. Use 16-bit activations, FP32 reductions and dequantize in registers. No native NVFP4 path assumed. Matrix dimensions divide 128 on the grouped axis. For embeddings use row lookup with weight-MSE scaling. Keep the full untied LM head. Use separate format banks and a fixed offset directory, no dense W4 duplicate underneath W8 pins.

| Disjoint source group | Tensors | Scalars | Resident policy | Bytes | MiB |
|---|---:|---:|---|---:|---:|
| `model.embed_tokens.weight` and `lm_head.weight` | 2 | 805,306,368 | W8 | 817,889,280 | 780 |
| GDP `mixer.{a_proj,b_proj}.weight` | 46 | 27,131,904 | W8 | 27,555,840 | 26.279297 |
| GDP `mixer.{A_log,dt_bias}` | 46 | 4,416 | FP32 | 17,664 | 0.016846 |
| 52 layer norms, 23 GDP mixer norms, 23 conv weights, `model.norm_f.weight` | 99 | 1,269,760 | BF16 | 2,539,520 | 2.421875 |
| GDP `{z,v,k,q,out}_proj`, I/O GQA projections and 23 MLP `up_proj` | 150 | 2,173,698,048 | W4 | 1,120,813,056 | 1,068.890625 |
| 23 MLP `mixer.down_proj.weight` | 23 | 868,220,928 | W4/W8 below | 592,379,904 | 564.9375 |
| R GQA projections except L26 V | 11 | 72,351,744 | W8 | 73,482,240 | 70.078125 |
| `model.layers.26.mixer.v_proj.weight` | 1 | 3,145,728 | BF16 | 6,291,456 | 6 |
| `loop_conditioning.{down_proj,up_proj}.weight` | 76 | 59,768,832 | W8 | 60,702,720 | 57.890625 |
| `state_update.*` and `loop_seam.entry_norm.weight` | 4 | 9,446,400 | BF16 | 18,892,800 | 18.017578 |
| 304 conditioning head tensors, 4 conditioner tensors and 8 seam projection tensors | 316 | 95,858,688 | compiled BF16 table | 7,444,480 | 7.099609 |
| **Base pack payload** | **774** | **4,116,202,816** | | **2,728,008,960** | **2,601.632080** |

Compile only after training. Store all ten \((i,k)\) tuples for all 38 conditioned layers, including unused coda rows for simple indexing. Each tuple has \(38(3\cdot3072+256)+4\cdot3072\) scalars for gamma, beta, output gate, adapter gate and four seam vectors. Thus 3,722,240 BF16 entries replace 95,858,688 source scalars. Use the actual BF16 evaluation order and coda row \((k,k)\). Keep the token-dependent rank-256 maps and state projection. Folding a different dense projection per pass duplicates shared weights. Reject unsupported \(k>4\) in this pack.

**Directory and optional tensors.** Reserve 65,536 B, including 774 × 32 B tensor descriptors, 2,208 × 4 B down-projection bank indices and 31,936 B for versioning, offsets, masks, cosets and checksums. Pack small vectors contiguously by dtype, align banks to 256 B. Add 9,510,912 B for all A maps, 786,432 B for BF16 A4 and 6,152 B for the BF16 probe. Final padding 248 B gives **2,738,378,240 B**, leaving 482,847,232 B under 3 GiB. B alone can omit A. These are binary layout sizes, excluding CPU tokenizer, code and container headers. Keep the same slab size when optional modules are disabled for paired timings.

**Calibration algorithm.**

1. On separate calibration material run \(k=1\ldots4\) in the intended cache modes. Estimate \(h_j=\sum_{k,m}\pi_{km}\sum_{\text{visits }i}E[x_{ij}^2]\), using the B depth mix and equal per/last weight initially. For MLP down, \(x=\mathrm{ReLU}(W_{\rm up}z)^2\). Sum repeated visits to the **same** group. This is a diagonal local error proxy, with no cross-pass Jacobian terms.
2. Match `phase1_modal_crystalspec/w4_manifold_drafter.py::quantize_w4_g128`. With \(Q=7\) (extend to 127 for W8), \(s=\alpha\max(\|w\|_\infty,10^{-7})/Q\), sweep \(\alpha=1-0.4j/12,\ j=0,\dots,12\). Round scales to FP16 with floor \(2^{-24}\), \(q=\mathrm{clip}(\mathrm{round}(w/s),-Q,Q)\). Minimize \(\sum h_j(w_j-sq_j)^2\), floor \(h_j\) at \(10^{-12}\). Refine the winner twice with \(s\leftarrow|\sum h_jw_jq_j|/\max(\sum h_jq_j^2,10^{-12})\), reround, recode, accept only improvement. This `h_diag_clip_ls` uses 13 candidates. The separate KG-335G CPU probe used nine.
3. For each down-projection column group shared over all 3,072 rows let \(e_j=h_j\|W_{:j}\|^2,\ p=e_{(1)},\ u=p/\max(e_{(2)},10^{-12})\). `uniq_top6` pins the six **down matrices** with largest \(\max_g u_g\) to W8. Pin another 160 groups from the other 17 by \(p\ln(1+u)\), ties lexicographic. Of \(23\cdot96=2,208\) groups, 736 are W8 and 1,472 W4, each \(3072\times128\). Cost \(3072(736\cdot130+1472\cdot66)\). Freeze IDs before testing. Compare uniform W4, H-diag alone, H-diag MSE pins, random equal-byte pins and uniqueness. KG-335G-2 used Qwen2.5-1.5B and FP32 pins. Its layer IDs and gains do not transfer.
4. `dory2_raw/hf/files/NVIDIA-Nemotron-Labs-Dory2.0-4B-NVFP4/quantization_allocation.json` gives useful controls. L26 V and `model.loop_seam.exit_gate.weight` are BF16, L15/L27 down and `model.state_update.proj.weight` are MXFP8. Test these priors at equal bytes. Refit A or C **after** B and quantization, keyed to the packed model hash. The source allocation's KL is not a W4 result.

**KG-335G-5 and TWCR-v1.** The H128 residual and TBR-8 mask in C consume KV bytes. If testing a weight residual, use a separate bank on the same 160 groups, never overwrite live codes. One 32-mode 2-bit correction per row-group and a byte per eight rows adds \(160\cdot3072(8+2+1/8)=4,976,640\) B. This optional experiment is outside the base table. Disable unless relative excess NLL falls ≥10% and decode slows ≤3%. Zero-hole overlay needs proven zero support and metadata. An orthogonal rotation across a squared ReLU changes the function. Apply any paired rotation only on a linear interface, e.g. \(Wx=(WH^\top)(Hx)\).

For `G/automodel_layers.py` lines 243–268, form \(B_{\ell i}=\mathbf1[W_{\rm up}z>0]\) and \(f_i=\sum_{\ell\in R_{\rm MLP}}\mathrm{popcount}(B_{\ell i}\oplus B_{\ell,i-1})/(10\cdot12288)\) at the **same token and budget**. One 23-MLP bitmap costs 35,328 B. Only ten MLPs repeat, so two rolling R masks cost 30,720 B/token. Pack temporal bits over eight tokens for profiling. Skip `down_proj` columns only when the current activation is exactly zero, and a tile only when its OR across active rows is zero. Equal masks do not imply equal amplitudes. Require dense parity with identical reduction order, log actual zero-tile fraction and retain sparse dispatch only for ≥5% end-to-end gain. Never infer Dory sparsity from Daughter.

### KV and allocator ledger, batch one

One logical GQA layer costs \(2\cdot8\cdot128\cdot2=4096\) B/position for K and V in BF16. Thus \(B_P=4096T(3+3k),\ B_L=4096T\cdot6\). **4×** at \(k=4\) applies to R alone (12→3 stores). The full cache falls 15→6 stores, **2.5×**. A and B preserve this capacity. All \(T\) include prompt, generation and reserved speculative positions.

| Cache only, MiB | KiB/token | 8,192 | 32,768 | 65,536 |
|---|---:|---:|---:|---:|
| Per \(k=1\), or last A/B any \(k\) | 24 | 192 | 768 | 1,536 |
| Per \(k=2\) | 36 | 288 | 1,152 | 2,304 |
| Per \(k=3\) | 48 | 384 | 1,536 | 3,072 |
| Per \(k=4\) | 60 | 480 | 1,920 | 3,840 |
| Last \(k=4\) + independent last draft \(d=1\) or 2, shared I | 40 | 320 | 1,280 | 2,560 |
| Per 4 + per 1, shared I | 76 | 608 | 2,432 | 4,864 |
| Per 4 + per 2, shared I | 88 | 704 | 2,816 | 5,632 |

**Persistent GDP.** `G/automodel_gdp.py` lines 156–184, 283–309, 355–373, 506–511 and `G/automodel_layers.py` lines 300–356, 373–391 give \(S\in\mathbb R^{64\times32}\) per value head. For each token first apply \(\alpha=\exp[-\exp(A_{\log})\mathrm{softplus}(a+dt_{\rm bias})]\), then three left-side updates \(S\leftarrow S+\hat k_j[\sigma(b_j)(v_j-S^\top\hat k_j)]^\top\). Here \(\hat k=k/\sqrt{k^\top k+\epsilon}\). State storage per execution is \(96\cdot64\cdot32\cdot4=786,432\) B plus three BF16 convolution inputs over \(9216+1536+512=11264\) channels, 67,584 B. Total **854,016 B** times \(12+11k\), or **18.732422 / 27.691406 / 36.650391 / 45.609375 MiB**. One fixed-input temporal transition is contractive in exact arithmetic. This does not bound the depth Jacobian of the residual model.

**Admission plan.** Round weights up to 2,612 MiB. Cap the shared CUDA graph pool at **384 MiB (402,653,184 B)**, reserve 512 MiB external work space and 768 MiB for context, display, allocator slack and libraries. Fixed sum 4,276 MiB. These are budgets. Capture mutually exclusive graphs into a shared pool, measure synchronized reserved/allocated deltas and device free memory on cold and warm paths. Never count the same arena twice. Stream from CPU, use tiled attention without a full \(T^2\) mask, last-position logits and ≤256-token activation tiles. For single logical prefill, spill intermediate hidden rows to host and tile within each layer, reserving up to 256 MiB for one transient 64 Ki layer's KV. Allocate final stores directly. Include any draft/target shared prelude taps in scratch.

For speculation keep one rollback image of **all** mutable GDP and conv state, \(2(56+6+11d)\) slots including the live copy. Append KV into preallocated tails, retain committed lengths and restore by truncation. Include \(128T\) B A4 keys (1/4/8 MiB) and put the 64 B raw carry in scratch. The 512 MiB includes speculative work buffers, e.g. nine FP32 vocabulary rows at 4.5 MiB, ID arrays, masks, active-block KV and CUDA workspace. No extra copy of the weights.

| Total modeled occupancy, MiB, including reserves | 8 Ki | 32 Ki | 64 Ki |
|---|---:|---:|---:|
| Per 4, ordinary AR | 4,801.61 | 6,241.61 | 8,161.61 |
| Last 4 A/B, ordinary AR | 4,513.61 | 5,089.61 | 5,857.61 |
| Last 1 → last 4, A4 | 4,715.91 | 5,678.91 | 6,962.91 |
| Last 2 → last 4, A4 | 4,733.83 | 5,696.83 | 6,980.83 |
| Per 1 → per 4, A4 | 5,003.91 | 6,830.91 | 9,266.91 |
| Per 2 → per 4, A4 | 5,117.83 | 7,232.83 | 10,052.83 |

Require ≥512 MiB unused after reserves and actual peak free ≥512 MiB. Decline per-4 64 Ki under this plan even without speculation. Add C by the tile formula per participating branch. In an implementation with paged KV round \(T\) up to a page and charge page tables. Disable extra graphs, A4 or speculation before shortening context, then remeasure. A 262,144 position config is not an 8 GiB admission guarantee.

### Exact self-speculation and the 50 µs boundary

`H/README.md` lines 175–207 show a one-loop draft with three proposals. `dory2_raw/index_text.txt` lines 161–167 describe four proposals and input-block sharing. Benchmark both. The following is a proposed implementation.

1. **Propose.** Start with CPU `SuffixAutomatonDrafter` on committed token IDs, indexed tool/schema prefix plus rolling conversation. Use a unanimous suffix match of length ≥8 for at most four copy tokens, otherwise try neural \(d=1\) or 2. A deterministic copy has proposal distribution \(q=\delta_x\). For neural drafts use the actual sampled distribution after pointer merge and all sampling transforms. Fix \(d\) per request. Only I has budget-independent activations. Share its two KV stores and six GDP slots once, passing I outputs to the verifier. Maintain separate R and O histories even for pass 1 because \(c_{1,1}\ne c_{1,4}\) in general.
2. **Optional Daughter A4.** At the draft's post-coda normalized hidden \(h_t\), compute \(q_t^p=W_q^ph_t,\ v_t^p=W_k^ph_t,\ k_t^p=[v_{t-1}^p[:32],v_t^p[32:]]\), zero initial carry. Append scores \(q_t^p\cdot k_s^p/8\) to vocab logits, softmax jointly, scatter-add position mass to the original token IDs, then apply sampling temperature and filters. Use raw parent carry, never a shifted sibling. Two \(64\times3072\) bias-free BF16 matrices cost 393,216 parameters and \(393216+64T\) dot-product MACs/step. Train only these projections on detached draft states with next-token CE, with a no-pointer control. No change to target K or GDP. See `DAUGHTER_SITE_FORENSICS.md` sections 1.2, 4–5. The CPU toy ablation is not a Dory latency result.
3. **Verify with the exact four-loop target.** Per-loop mode can use one causal pass over proposals. For singleton last, computing loop 1 at \(t+1\) needs loop 4 at \(t\). A naive joint pass reads loop 1 at \(t\), changing the target. Use serial target steps for this baseline, or define and separately qualify a **fixed** four-token block policy. Within a block retain same-pass K/V, across blocks retain final-pass only. Anchor blocks to sequence position after prefill, cap proposals at the boundary and keep partial-block history through rejection. The extra three earlier passes × three layers × four tokens × 4,096 B cost 144 KiB for the target in scratch. Compare this policy to AR using identical boundaries and independently to singleton last on tasks. A variable proposal count must never define target block boundaries.
4. **Accept and roll back.** For sampling, accept \(x_j\sim q_j\) with \(\min(1,p_j(x_j)/q_j(x_j))\) where \(p_j\) is the processed target distribution on the accepted prefix. On first rejection draw from \((p_j-q_j)_+/\sum(p_j-q_j)_+\), discard the remaining proposals, and replay the accepted prefix plus replacement from the snapshot if needed. Accepted mass \(\min(p,q)\) plus residual gives \(p\). If all pass, draw one target bonus unless EOS or cap intervenes. For greedy, take the longest exact argmax prefix then the target mismatch/bonus. Restore both branches' lengths, GDP, conv, pending block, pointer, residual masks and position counters, preserve consumed RNG draws, and update the suffix index only on commit. Feed any pending correction/bonus exactly once to both branches. Cache keys include weights, budget, policy, chunk schedule, quantizer and repair IDs.
5. **Schedule.** For a measured state bin choose \(d,m\) maximizing
\[
\frac{1+\sum_{j=1}^{m}\prod_{r=1}^{j}a_r}
{t_{\rm lookup}+t_{\rm draft}(d,m)+t_{\rm verify}(m)+E[t_{\rm repair/replay}]+t_{\rm sync}},
\]
where \(a_r\) is acceptance conditional on reaching \(r\), \(m\in\{1,2,3,4\}\), away from EOS. Include AR as a candidate. Use measured committed counts near caps. Compare to static 3 with the same policy. The serial denominator adds times. KG-335G-1's asynchronous max rule failed on serial workloads. Freeze packed weights and dispatch plans before timing. `SOP27_WHY_PEEL_V4_V5_STAGE1.md` documents the cost of per-token repacking and repeated prefill.

**Gate.** The **<50 µs** target in `NEUTRINO2_COLLIDER_EXCAVATION.md` lines 88, 175 is for CPU suffix lookup. Measure p99 over 10,000 warmed lookups, index updates and transfers separately, and p99 incremental A4 overhead by CUDA events. Test the combined routing overhead against 50 µs too. Neither proposer verifies target correctness. Reading even one 2.738 GB pack in 50 µs would require ~54.8 TB/s on a cold sweep. Claim no such target latency. On ≥200 paired prompts require zero greedy mismatches including forced rejections at every offset, numerical sampling-law error ≤\(10^{-6}\) on enumerated toy distributions, and unchanged committed states within reference tolerances. A rounded KL of 0.0000 is insufficient. Keep A4 only at ≥0.15 extra mean committed tokens/cycle and net speed gain. Keep dynamic scheduling only at ≥8% end-to-end tokens/s over static 3 and faster than AR, paired Holm-adjusted \(p<0.01\), same thermal/power settings. Otherwise ship the fastest correct baseline.

### KG-335G-3 · What the five-GDP seam permits

Deleting M yields I `GGGAGGGA`, R `GGGAGGGAGGGAGG`, O `GGAGGGG`. R has 3 GDP between L19→26, 3 between L26→33, then **35,37 | 14,16,18** across passes before L19. The cyclic gaps are \([3,3,5]\). The linear maximum is 4 at \(k=1\), 5 thereafter. Eleven G across three gaps forces \(\max g\ge\lceil11/3\rceil=4\). The balanced rotation `GGAGGGGAGGGAGG` has gaps \([4,3,4]\), cyclic count discrepancy 1 versus 2. It also fits the original I and O boundaries. `kg335g_probe/probe_kg335g_dual_whypeel.py` lines 1024–1052, 1101–1139 additionally change I to `GGAGGGAG` in the simulation. The proxy \(1-0.9^g\) gives 0.40951 versus 0.3439. The reported 0.6718→0.6330 worst loss is simulated. GQA does not reset a shared GDP state across layers.

* **On this checkpoint** retain topology and initialize from learned seam weights. Profile error at L33 output, L35/37, entry, L14/16/18 and L19 by pass. Test swapping the 160 extra W8 groups into L34/36/15/17 down projections ranked by measured error, or equal-byte GDP input columns. Compare against unrestricted selection. Try zero-initialized **increments** to entry gamma/beta, input mix and exit gate, keeping the pretrained base. Keep any seam intervention only for ≥10% lower worst-pass L19 output MSE with no held-out NLL increase.
* **Architecture experiment** moving an attention site across GDP/MLP changes the composed operators, module shapes at affected indices, conv histories and learned conditioning. A balanced schedule needs a controlled pretraining or substantial architecture-conversion and retraining study, matched compute and data. No exact checkpoint permutation follows from the gap count.

## 3. KG-336B · Spend only after the preceding gate

**Budget basis.** Use the requested independent wallets, $32.64 Modal and $87.00 Nebius Token Factory. No paid action or publication is part of this audit. `../../cartography/COMPUTE_CREDITS.md` lines 15–20 record a previous CrystalSpec Phase-1 Modal subcap with only ~$0.1443 unspent. This design assigns a new Dory ceiling of $1.80 within the stated balance. It is a proposed reallocation, not a second untouched $2.50. The combined prior $2.3557 plus the two proposed pilot maxima below is $4.426036. Reconcile the subledger before any launch. The separate $25 AI Cloud allocation is excluded.

| Order | Nebius maximum | Modal maximum | Release condition |
|---|---:|---:|---|
| 1A, port, BF16 control, A/C, W4 and harness | $0 | $0 | Reproducible actionable gap and pack parity |
| Dev pilot on 120 paired seeds | $0.270336 | $0 | Validated teacher and token accounting |
| 1B, one H200 preflight | $0 | $1.80 | Pass the decision table below |
| Stage 2, batched trace generation | $12.083200 | $0 | Only accepted examples the measured run can consume |
| Stage 2, train, compare, export | $0 | $22.00 | Stop at best validation checkpoint or cap |
| **Unallocated after all maxima** | **$74.646464** | **$8.84** | No automatic rollover |

### Local 1A and the Nebius dev test

1. Port the unmodified per-loop path first. The snapshot contains headers and API listings. Fetch pinned weight shards, `tokenizer.json` and the matching #5448 reference fixture for the future run. The fixture and weight data are absent from `dory2_raw/`. Check full key coverage, no unexpected keys, mask isolation, left padding, BOS/EOS, step vs prefill and future-token edits. On a deterministic reference backend require max absolute logit error ≤\(10^{-5}\) FP32 and ≤\(10^{-3}\) BF16 against the equivalent reference, unchanged past on future edits and a query perturbation changing logits >\(10^{-4}\). Separate tolerance parity from bit equality. A cached map/table must pass its own same-backend identity test. Test `last_loop` against a literal indexed oracle, including partial prefix hits and mode isolation.
2. Compare BF16 CPU/mmap and packed GPU on disjoint WT2 and C4 windows (≥32 × 512 tokens each), all budgets, identical masks. Require \(e^{\mathrm{NLL}_{W4}-\mathrm{NLL}_{BF16}}\le1.015\) per corpus at \(k=4\), matched policy. Kill that pack for >3 GiB, 8 Ki OOM or failed parity. Diagnose W4 error independently from cache error with a BF16/W4 × per/last grid. No paid B for a regression created solely by packing.
3. Use Token Factory only to generate examples. `DORY2_PORTAL_EXCAVATION.md` sections 5.1–5.3 recorded no Dory endpoint. Verify model availability, actual uncached rates, output-use terms, token caps and balances at execution. Public list prices used here are [Qwen3-30B-A3B-Instruct-2507](https://nebius.com/models/Qwen/Qwen3-30B-A3B-Instruct-2507) at $0.10/$0.30 and [Qwen3.8-27B](https://nebius.com/models/Qwen/Qwen3.8-27B) at $0.45/$3.00 per million input/output tokens. No cached discount. Cap each request at 1,024 billed input including schema/template and 512 billed output including any reasoning. Worst cases **$0.000256 / $0.0019968**. Reserve worst-case charge atomically before dispatch, account for in-flight calls, disable retries and stop on price/cap mismatch. Never cross $2.00 dev.
4. Pair the same 36 IF, 30 tool, 30 math and 24 code seeds across both models. Ask for a compact checkable derivation or test witness, final response and typed calls where needed. Record source ID, rights, prompt-family hash, actual usage, Dory token lengths, verifier and pass/fail. Run deterministic constraint checks, exact math verification, isolated code tests and simulated tool state transitions including JSON bool/null, failed calls, termination and recovery. Exclude truncation, duplicate answers and contamination. **Go** if ≥95% parse, ≥75% verified overall for the union of seeds and ≥60% per domain. **Modify** format locally for 50–<75% yield or a missed domain threshold. **Kill** the route below 50% overall, on unbounded billing or unresolved data rights. Never promote by teacher self-grading.

**Cost rule.** With unknown acceptance and training speed there is no identifiable global dollar optimum. Minimize expected spend to fill a fixed verified-token mix. Per model \(m\), domain \(d\), estimate verified unique Dory assistant tokens per dollar \(y_{md}\) including rejections. Fill each quota cheapest-first by \(1/y_{md}\), using conditional yield on failed seeds for escalation. Under constant yields, linear costs and independent quotas this solves the fractional allocation by exchange. Round the last batch down to the hard wallet cap. At equal output lengths the expensive route needs 7.8× the verified yield to beat the cheap one. Use it where the cheap route fails. Stage 2 ceilings are 16,000 cheap calls ($4.096) and 4,000 hard calls ($7.9872), released in 100-call batches. Tokenize locally, stop when quotas are met, and reduce the run if a domain cannot be filled. The KL teacher always runs on Dory.

### H200 limits and experiment order

**Billing envelope.** Use [Modal pricing](https://modal.com/pricing) and [hard CPU/RAM limits](https://modal.com/docs/guide/resources). The local $4.54/hour estimate is stale for this calculation. One H200 SXM, ≤4 physical cores, ≤64 GiB host RAM gives

\[
r=0.001386+4(0.0000131)+64(0.00000222)=\$0.00158048/\mathrm{s}=\$5.689728/\mathrm{h}.
\]

For example set `gpu="H200", cpu=(4,4), memory=(65536,65536), retries=0, max_containers=1, min_containers=0, startup_timeout=120, timeout=840`. Prebuild the image. Cap **all billed container-seconds** at 1,000 incl. startup, teardown and any restart (≤$1.58048), reserving $0.21952 for all other charges. Return compact metrics and changed weights only. At $0.04/GiB, two BF16 deltas under 0.8 GiB combined cost ≤$0.032 egress before any allowance. Count build, volume and other charges against the remainder. Verify a bounded rate and remaining credit before admission. A function timeout alone cannot guarantee a bill. Use an external wall watchdog, single-use run ID, cancellation on restart and a prepaid reservation ledger. [Startup and execution timeouts differ](https://modal.com/docs/guide/timeouts) and [preemption can restart GPU functions](https://modal.com/docs/guide/preemption) even with zero application retries.

**Device and stability.** [NVIDIA lists 141 GB HBM3e](https://www.nvidia.com/en-us/data-center/h200/). Log actual visible GiB. Do not assume 141 free GiB. Pin the image, Torch/CUDA, `fla-core>=0.5.2` and **Triton ≥3.7.1**, set **`FLA_TILELANG=0` before imports**, and assert the selected backend. `G/automodel_gdp.py` lines 388–429, 445–487 describe grouped keys, a virtual \(3T\) stream, and H100 TileLang hangs. Keep all 46 `A_log`/`dt_bias` tensors frozen FP32 across load, casts, optimizer and reload. Assert their dtype and finiteness after every step. Accumulate GDP states and KL in FP32. Use one rank, no TP/CP. If later distributed, follow `G/automodel_parallelization.py` lines 89–107 and keep L14–37 in the root FSDP unit.

* Conservative persistent training layout with separate teacher/student uses \(2(8,232,405,632+8,832)+2(3076)+14(212,262,916)=19,436,515,904\) B **(18.102 GiB)**. Beyond resident BF16 trainables count BF16 gradients, FP32 master and two FP32 Adam moments (2+4+8). FP32 gradients add 424,525,832 B. Activations, optimizer temporaries and kernel workspaces are additional. One FP32 vocabulary slab of 64 positions costs 32 MiB. Stream teacher log-sum-exp and KL, release the teacher graph, serialize arms and offload completed deltas. Log peak allocated, reserved and device free after synchronization.
* Start from `G/automodel_dory2_0_4b_squad.yaml` optimizer settings, Adam \((0.9,0.95),\epsilon=10^{-8}\), zero weight decay, norm clip 1, no warmup, cosine from \(10^{-5}\) to zero. Its packed full-SFT recipe needs the functional cache changes above. Seed 1111. One preflight microbatch is four independent 128-token examples, 124 prefix + four singleton inputs, with a shifted next-token label. Sample cuts inside verified assistant spans. Train on prefix CE/KL as retention and separately normalize the suffix loss so the four repaired positions get **half** the total token weight. Never label by `id != pad` since 11 is also EOS.
* Within 840 execution seconds budget 120 load/compile/parity, 600 updates, 90 checks/delta export and 30 shutdown. Run 200 B updates and 200 matched per-loop-only SFT updates from the same frozen initialization. The first 100 B backwards are the stability screen. Each arm consumes 102,400 input positions. For a causal ablation replace last with per-loop in the otherwise identical objective on saved local validation replays, or train a third matched arm only if it fits the same cap. **A replay alone does not establish a training ablation.** Use 10 timed updates/arm to forecast remaining time at observed p95. Required mean for 400 updates in 600 s is ≤1.50 s/update. Never infer feasibility from Qwen timing. Stop incomplete if the forecast fails. No automatic rerun.
* Score frozen per/last, best A/C, matched SFT and B per/last on the same held-out manifest, using the saved deltas locally if needed. Use ≥200 independent paired tasks (50 each IF, tool/agent, long retrieval at 8–32 Ki, math/code), one primary seed per task, immutable deadlines by domain. Use binary exact/verified completion, count timeouts as failures and report causes. Keep test tasks locked until method selection. Measure IFBench separately for all budgets. Run the public benchmark only when its proper harness and data are available. Proxies must be labeled.

### Numeric unlock decision, before any Stage-2 generation or training

Let \(A_{jm}\) be completion fraction on the same \(k=4\) manifest for model \(j\) (0 base, B tuned) and mode \(m=P,L\). Let \(g_j=A_{jP}-A_{jL}\), \(R=1-g_B/g_0\) only if \(g_0>0\). Require absolute last improvement too, so damaging the reference cannot masquerade as repair. Freeze the strongest cheap comparator on validation.

| Screen | Go | Modify, no Phase-2 spend | Kill this run or route |
|---|---|---|---|
| Runtime | 400 updates complete, 0 hangs/nonfinite steps, first unweighted CE ≤\(3\ln131072=35.35051\), peak reserved ≤85% visible | 85–90% or forecast misses cap, reduce microbatch and accumulate locally | Wrong dtype/backend, nonfinite, OOM, >90%, no progress for 60 s after warmup or budget trip |
| Identifiability | Base gap ≥5 pp, persists under timing control and cheap repair misses a release gate | Gap 2–<5 pp or uncertain causes, enlarge local panel | Gap <2 pp or A/C already clears gates, stop repair FT |
| Cache repair | \(R\ge0.40\), \(A_{BL}-A_{0L}\ge0.40g_0\), significant wins vs raw last, SFT-last and best cheap arm | \(0.20\le R<0.40\), underpowered comparison or missing control | \(R<0.20\) on adequate data or last gets worse |
| Retention and agent behavior | Per-loop drop ≤0.5 pp, IF drop ≤0.5 pp at every \(k\), no extra failures vs raw last, recover ≥40% of any excess agent failures, turns ≤1.05× per-loop | Drop >0.5 to 1 pp, missing IF results, or turns >1.05 to 1.10× | Drop >1 pp, more failures, or turns >1.10× |
| Laptop and verification | 1A passes again after packing B, zero greedy verification errors | Disable failed accessories and retest | Core pack fails parity or PPL/VRAM gate |

**Decision logic.** Kill dominates. Any modify or missing result holds spending. All rows must pass for B. A speculation-only speed win funds no training. Use exact one-sided McNemar tests on paired wins versus losses, Holm familywise \(\alpha=0.01\) over the three named superiority tests, and report task-cluster confidence intervals for gap closure, turns and throughput. Use prespecified one-sided noninferiority bounds for retention. For a conservative eight-endpoint family, bound the loss-only probability by the one-sided binomial upper limit at \(\alpha=0.01/8\). Even zero losses among 200 gives \(1-(0.01/8)^{1/200}=3.29\%\), insufficient to certify 0.5 pp. Use ≥1,600 independent local examples per retention endpoint (zero losses gives 0.417%), or an adequately powered paired bound. Apply the 0.5 pp observed gate on the fixed IFBench set separately. Repetitions of a prompt are not independent tasks. No claim of population-level IFBench noninferiority from a small benchmark.

**Stage 2 after Go.** Cap training, matched validation/ablation and final export at 9,000 + 2,700 + 1,800 billed seconds. Compute ≤$21.33648, other charges ≤$0.66352. Reuse the pinned image. Restart B from base with the selected recipe. Target at most 2,048 updates × 2,048 input tokens = 4,194,304 positions, microbatch 4 × 512 with last eight singleton inputs. Re-estimate at this shape before scaling. For net measured throughput \(v\) including teacher and backward, cap steps at \(\min(2048,\lfloor v(9000-t_{\rm overhead})/2048\rfloor)\), cap new data by verified assistant fraction and available examples, and fit the cosine schedule to that count. Evaluate every 128 steps, stop after two checks without improvement in last completion subject to retention. Repeat the gates on a fresh untouched panel, export deltas and reconstruct both formats locally. Reuse the 2,700 s allocation for a matched KL-only per-loop training control if feasible. With no such control report only the effect of the complete recipe.

### Release contract

* Target `ahrazzle/Dory2.0-4B-GaugeRepair-BF16` and `ahrazzle/Dory2.0-4B-GaugeRepair-W4A16-g128`. Publish only a passed result. The derivative snapshot (`dory2_raw/hf/deriv_dory2_all.json` and excavation section 1.2) is a dated search. Recheck genuine SFT/RL derivatives before publication and omit any unverifiable “world's first” claim.
* Ship merged BF16 shards/index and optional probe/maps in named sidecars. Include a pack manifest, scales, grouped layout, compiled tables, exact kernel versions, sm86 implementation and CPU reference unpacker with the W4 release. Supply standalone `configuration_dory2.py`, `modeling_dory2.py` and relative cache/GDP helpers, with a Torch fallback and optional FLA. Set `auto_map` for `AutoConfig → configuration_dory2.Dory2Config` and `AutoModelForCausalLM → modeling_dory2.Dory2ForCausalLM`. Implement the W4 loader explicitly, route by format and fail closed on unsupported kernels. Smoke-test pinned `trust_remote_code=True` reload offline without NeMo or vLLM, all budgets, both caches, sampling and tool use.
* Include tokenizer assets, `H/generation_config.json` (BOS 1, EOS [2,11], pad 11) and corrected `chat_template.jinja`. At lines 4–7 and 141 serialize mappings, non-string sequences, booleans and none with `tojson`. Preserve raw strings. Test `true`, `false`, `null`, nested objects, strings such as `"false"`, Unicode, escaped content and tool-call round trips. Keep tokenizer and file templates consistent.
* Carry `dory2_raw/LICENSE.OpenMDW-1.1` and every applicable original copyright and origin notice in **both** distributions per [OpenMDW 1.1](https://github.com/OpenMDW/OpenMDW/blob/main/1.1/LICENSE.OpenMDW-1.1). Identify base and changes. For reused Automodel/vLLM code retain source attribution, include [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0), mark changed files and carry applicable NOTICE content. Check teacher/provider/data rights separately. Record hashes, provenance, model limitations, tested hardware, gate denominators and negative results. A failed B leaves only independently validated port/pack artifacts eligible, with no tuning claim.

## 4. Portability by operator

**Evidence.** The table uses text paths of the linked model configs. Gemma revisions are the local HF snapshots `4adf15748de9`, `4ecc2ba63bca` and `4d7ae4984b7d`, in table order. Cross-check `transformers/models/gemma4/configuration_gemma4.py` lines 203–251, `modeling_gemma4.py` lines 1051–1068, 1141–1245, 1331–1405, and `transformers/models/inkling2_loop/modeling_inkling2_loop.py` lines 80–96, 241–270, 598–630, 761–771, 1354–1417. KV below is an ideal BF16 two-tensor capacity at 32,768 positions, without staging, conv or allocator overhead. For \(n\) producers of one type charge \(4nH_{\rm KV}d\min(T,W)\) bytes, \(W=\infty\) for global attention.

| Target | Physical attention, recurrence and MLP facts | Consequence for laptop deployment |
|---|---|---|
| [Gemma 4 E2B-it](https://huggingface.co/google/gemma-4-E2B-it/blob/main/config.json) | 35 layers, width 1,536, 8 Q, 1 KV, local/global head 256/512. Globals 4,9,…,34. Layers 15–34 reuse L13 local or L14 global. Gated tanh-GELU MLP 6,144→12,288 on consumers. | 12 local producers at window 512 + 3 global = **198 MiB**. Tied token head. `model.language_model.embed_tokens_per_layer.weight` has \(262144\cdot35\cdot256=2,348,810,240\) entries. Try CPU per-layer embedding lookup before lossy compression. |
| [Gemma 4 E4B-it](https://huggingface.co/google/gemma-4-E4B-it/blob/main/config.json) | 42 layers, width 2,560, 8 Q, 2 KV, 256/512. Globals 5,11,…,41. Layers 24–41 reuse L22 local or L23 global. Gated GELU width 10,240, no doubling. | 20 local at 512 + 4 global = **532 MiB**. Tied head, \(262144\cdot42\cdot256=2,818,572,288\) per-layer embedding entries. Do not allocate separate consumer KV even if source shards contain surplus tensors. |
| [Gemma 4 26B-A4B-it](https://huggingface.co/google/gemma-4-26B-A4B-it/blob/main/config.json) | 30 layers, width 2,816. 16 Q, 8 local KV × 256, 2 global KV × 512. Globals 5,11,17,23,29. No cross-layer sharing or per-layer embedding. Global K/V share the raw projection, then normalization and RoPE differ. Dense 2,112 path plus top-8 of 128 routed 704-wide experts. | 25 local at 1,024 + 5 global = **840 MiB**. Do not alias rotated K with V. Expert weights alone \(30\cdot128\cdot3\cdot2816\cdot704/2\) B = **10.635 GiB** at raw four bits. Requires offload or more aggressive compression. |
| [Inkling-2-Mini](https://huggingface.co/thinkingmachines/Inkling-2-Mini/blob/main/config.json), Apache-2.0 | 24 physical layers, width 2,304. I 0–5, R 6–17 × 3 fixed, O 18–23, 48 logical executions. Global 5,11,17,23. 24 Q / 8 KV × 128, sliding window 1,024. Rank-64 message gates for Q/K/V/MLP, block attention residuals. Top-8/128 softcapped SwiGLU, width 1,152. | 40 local + 8 global = **1,184 MiB**. Native mixed NVFP4/MXFP8 and BF16, 26,386,412,544 unpadded main parameters, **12.287 GiB** even at raw four bits. Route-aware CPU/GPU placement required. Separate optional MTP has its own cache. |

See also `../../track-s182-gemma4-siliquant-s1/GEMMA4_PREP_REPORT.md`, `../../track-s193-gemma4-e4b/STAGE1_REPORT.md` and `../../track-s183-inkling2-mini-s1/DOSSIER_INKLING2_MINI_ROOFLINE.md` sections 1.1–1.2. Effective or active parameter counts do not measure residency.

| Operator | Gemma E2B/E4B | Gemma 26B-A4B | Inkling-2-Mini |
|---|---|---|---|
| H-diag clipping, two LS updates, uniqueness formulas | Same arithmetic. Refit per tensor. Keep tied embedding/head consistent and calibrate consumers through their producer. | Same arithmetic, fresh calibration per routed expert. 704 and 2,112 leave 64-column tails. Pad with zeros or use a tail kernel. | Same arithmetic on decoded linear tensors, stratify by route and pass. Existing lossy formats need a native baseline. No presumed BF16 original. |
| A/B/C and loop exits | No recurrent passes. Late consumers lack independent live K/V projections. Cross-layer sharing is trained. No same-layer early/final pairs. | No loop, no pass gauge, no Dory exit head. | **Adapt A/C experimentally at L11 and L17 only first.** Final-pass replacement is a new policy. Preserve per-pass conv and local caches. Restart from pre-loop hidden/block states, transport previous-pass messages, preserve Q/K clipping, sinks, relative bias and log scaling. Refit maps after transforms. Reuse KL/CE with the actual recurrent gates. No Dory seam or variable-budget conditioning. |
| H128, TBR-8, TWCR | Orthogonal identities and bit packing transfer. Both attention types use RoPE. Paired Q/K rotations must act after RoPE or commute with it. No exact ReLU skip. | Same restriction. Expert ID bitmaps can describe dispatch, not neuron zeros. Never replay routes solely from XOR. | Same bit arithmetic, useful on expert dispatch and residuals. Preserve short convolutions and value normalization. No squared-ReLU sparsity guarantee. |
| Suffix proposals, A4, acceptance and rollback | Same acceptance algebra and ID matching on the new tokenizer. Refit A4. No 1→4 depth ladder. | Same, benchmark expert fan-out and paging per verification batch. | Same acceptance law. Benchmark native MTP first. `is_varloop=false` excludes assuming a trained one-pass draft. Roll back all 48 logical histories and conv state. |
| Seam schedule and runtime | No GDP gap. Retain local/global producers and both RoPE schedules. | No GDP gap. Protect routers, shared projection and tied head. | No GDP gap. R repeats via messages, with no Dory state update. The three-pass cache offsets are 0, 18, 30 for core layers, yielding slots 6–17, 24–35, 36–47. |

For Inkling's two repeated global sites a three-pass affine bank needs \(2\cdot2\cdot2\cdot8(128^2+128)=1,056,768\) scalars. Collapsing only those sites saves \(4\cdot4096T\) B (512 MiB at 32 Ki). This does not solve the weight budget. For every transfer rerun the native greedy/cache oracle, matched-token PPL, peak and end-to-end gates. Reject the transferred fast path on any cache/rollback mismatch, >1.5% relative PPL cost, or <512 MiB free. Report offload traffic and latency before calling a model laptop-runnable.
