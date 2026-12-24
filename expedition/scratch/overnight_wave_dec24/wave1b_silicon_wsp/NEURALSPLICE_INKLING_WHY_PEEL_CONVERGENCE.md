# Which state must survive a splice?

Wave 1B · 23 December 2026 US Central · CPU audit · C and D

## Layer 1 · What the two systems actually do

**NeuralSplice chooses where to run a computation.** One engine can read the prompt, another can answer, or different engines can run parts of one layer. The first can save time only if moving its work costs less than redoing it. The handoff must preserve what the next engine needs. A good match between two weight vectors cannot certify that.

**Inkling reuses one model at two depths.** A quick pass proposes words. The full model checks them together and stops at the first disagreement. On 300 paired questions the published journals show **115.55 → 60.06 seconds per answer**. Each mode got 249 right. Eight answers improved and eight regressed. Only **35 of 300** token sequences were identical. These are measurements of the published runs, independently recounted here.

**The faster skip mode takes a different risk.** An easy word can still leave a bad memory for later words. Substituting the first pass's memory throughout took 46 correct answers down to 11 out of 50. A small learned correction recovered 42. When used selectively, one version reached 46/50 at about 2× speed and another 45/50 at 2.26×. Those results came from a smaller experiment in which some words went unchecked.

Two useful tools follow. First, a handoff test should ask how much a state error could change the winning token. Second, a bound on how many guesses are made at once does not bound the number of bad rounds in a row. Keep a separate counter if that guarantee matters.

## Layer 2 · Evidence and hypotheses

The [launch article](https://joshuawarren.com/blog/neuralsplice-1-0/) and [technical article](https://joshuawarren.com/blog/neuralsplice-1-0-deep-dive/) are both dated Dec 20. Primary code citations below refer to [v1.0.0](https://github.com/joshuaswarren/neuralsplice/tree/14d7c0605e4925b9e715d498b627d41a7d34d5dd) `14d7c0605e4925b9e715d498b627d41a7d34d5dd`, 2,684 files. [Current main](https://github.com/joshuaswarren/neuralsplice/tree/ba3f1cd08825f46cd93ecd49a6c258d645203813) `ba3f1cd08825f46cd93ecd49a6c258d645203813` has 2,847 files and 310 changed paths since the tag. [Inkling-SelfSpec](https://github.com/TarunTomar122/inkling-selfspec/tree/2f588d06439a1d409cdd09ebf85ef5d016563863) `2f588d06439a1d409cdd09ebf85ef5d016563863` has 38 files. The [linked Halo branch](https://github.com/TarunTomar122/halo/tree/0acf7bf8101a2203262f89600dba02acfc43621b) `0acf7bf8101a2203262f89600dba02acfc43621b` supplies the trainers and skip implementation. Keep `code/LICENSE-HALO` distinct from the top-level license.

**Trust boundary.** All four trees were inventoried by file digest. Focused source review follows the control, data, training, verification and benchmark paths. I ran table consistency, pin and ratio scripts, exercised the planner, and independently replayed public evaluation records. No model generation, hardware qualification, Lean build or TLC run here. Statements labeled reported belong to the authors. The exact probes are finite checks and counterexamples. They cannot estimate a model's unknown accuracy.

### 1 · NeuralSplice 1.0, from route to commit

**Three interfaces.** The request to `:18092` enters a Python composer / Zig door. Engine discovery and profiles determine eligible endpoint roles. `composer/src/hccomposer/router.py:395` checks slot-directory/relay or XKV support, rejects a missing SpecFabric executor and delegates native speculation when advertised, for example by TensorFold. The blog's TensorFold path probes models, health, status, Myelin and metrics. Native MTP, DFlash2 or its arbiter must not be wrapped in a second speculative loop. Sticky prefixes and native tuning matter. Unmodified HTTP support for 20+ engines does not imply all expose state import, exact verification or split layers.

The C-compatible [LSP1 mailbox](https://github.com/joshuaswarren/neuralsplice/blob/v1.0.0/layer-splice/ABI.md) is single-producer/single-consumer, with release/acquire sequence counters at byte offsets 64 and 128 and payload at 4096. It spins then parks. `layer-splice/native/lsp1.h:1` and `layer-splice/ABI.md:3` specify the local mechanism. A mailbox is enough for one outstanding tensor per direction. Bulk state moves separately using framed, integrity-checked bytes. Do not project later Windows transport behavior back onto the release.

**OECP-1.** The actual [spec](https://github.com/joshuaswarren/neuralsplice/blob/v1.0.0/docs/standard/SPEC.md) is `docs/standard/SPEC.md:50`, `:210`, `:320` and `:423`. L0 covers identity, discovery and exactness. `oecp/oecp/fingerprint.py:20` hashes vocabulary size, sorted EOS IDs and fixed probe tokens into a 64-bit identifier. Probe agreement is necessary for admission, insufficient to prove all tokenization equal. Reference mode is cold, greedy, lowest-ID tie, no drafts, raw IDs. L1 permits stepping, batched verification and transactional rewind. L2 describes KV, latent and hybrid recurrent state. L3 advertises spans $[lo,hi)$, attention/MLP/expert parts, feature taps, prefetch or sampler hooks individually. A flat residual, pending fused value/residual pair, multi-stream carrier and concatenated attention carrier require distinct layouts. The reference adapter at `oecp/oecp/adapter.py:14` implements L0.

**Layer placement.** `layer-splice/layersplice/planner.py:96` and `:125` solve a shortest path. At stage $i$ on engine $e$, let $P_{ie}$ denote its parity result, $\ell$ its measured time and $T$ measured switch time. The Viterbi recurrence is

$$D_i(e)=\ell_{ie}+\min_f[D_{i-1}(f)+T(f,e)]$$

with zero same-engine cost and infinity for failed parity or missing cross-edge cost. Start at the first stage's latency, backtrack the minimum, compare with the best single engine. `solve` returns the optimum and a switched flag. Strict improvement must be checked separately on ties. `plan_stages` at line 184 uses half-layer boundaries. This costs $O(SE^2)$ for $S$ individual steps and $E$ engines. It assumes transferable timing and compatibility across successive cuts. The exact two-stage example has costs $(1,4),(4,1)$ and unit switch. Enumeration and DP give 3 vs 5 single. No parameter interpolation occurs.

**Three tiers of control.**

1. **Reflex.** The prior-step features in the deep dive are context position, previous width, acceptance and margin EMAs, entropy, load, fast/slow ratio and low-margin risk. The online bandit in `layer-splice/native/splice-core/src/metacontroller.zig:444` has 16 arms. Eligibility is contextual. The reward averages themselves are per arm. Only the pulled arm updates $R_i\gets.9R_i+r$, $C_i\gets.9C_i+1$ for observed tokens/s $r$. The score uses the larger of its retry floor and mean plus $.08\max_j\bar r_j\sqrt{\log(1+\sum C_j)/\max(1,C_i)}$. Regime change halves masses and supplies an optimistic retry. The reported 0.3–0.5 μs excludes history lookup.
2. **Conductor.** An Apple Neural Engine side task advises the next boundary over a 4 KiB seqlock. A torn, stale, missing or late decision returns to local policy. The M6 prompt-trained three-layer branch scorer and M1 Ultra 256² FP16 control tile are different experiments. Widths 0–4 score a survival benefit $\sum_{j=1}^w p^j$ less a measured linear width price. Other controls select source, prefetch 0–2 and sparse-page budget. `layer-splice/tier2-ane/tier2_ane/conductor.py:216`, `:239`, `:299` apply cost and acceptance updates. When nothing was proposed the old controller treated absence as rejection, reinforcing refusal. Skip that update and probe width one after eight quiet rounds, backing off to 64. Eight-row verification at 37 ms versus four at 18 ms helps explain the local width cap.
3. **XKV.** `xkv-bridge/xkv/admit.py:157` checks effective weight hash, type and scheme. `:173` tests $p_\text{fast}+t_\text{export}+t_\text{wire}+t_\text{import}+d_\text{fast}+t_\text{queue}-t_\text{overlap}<\min(T_A,T_B)$ and rejects negative exposed time. `:195` binds evidence to the live pairing and shapes. This is stricter than beating the receiver alone. The planning estimate at `composer/src/hccomposer/planner.py:286` may count unknown transfer stages as free. With layer pipelining it prices $\max(P,T)+\min(P,T)/n_\text{layers}$ plus setup and RTT. Require measurements at admission.

For cached post-RoPE K, `xkv-bridge/xkv/rope.py:11` gives $k^\text{ggml}_{2j+h}=k^\text{HF}_{hD/2+j}$. Applying the same permutation to Q preserves scores. `xkv-bridge/xkv/tensor.py:51` decodes the actual representation, removes the normalized Hadamard, then reorders components. `:104` rejects the direct Q8_0 → affine-8 path for rotated or permuted blocks. Undoing an orthogonal rotation cannot recover prior quantization loss. Hybrid sessions also require conv buffers, recurrent matrices, positions and valid lengths. A complete byte transfer can still be semantically wrong.

**Verification economics.** For $K$ drafts, $W=K+1$ rows include the anchor. If $a$ drafts match before the first mismatch, the round produces $a+1$ tokens before stop trimming. Let $c_W$ be verify time in plain steps and $\delta$ the remaining draft, switch, transfer and rollback cost in the same units. Positive mean gain requires $\mathbb E[a]>c_W-1+\delta$ for fixed prices. Across $R$ complete rounds and $A$ accepted drafts, $N=R+A$ and

$$S=\frac{N}{N-A+\sum_r(c_{W_r}-1+\delta_r)}.$$

The ceiling $1/(1-A/N)$ assumes nonnegative total overhead over the $R$ serial anchor steps. Price prompt, final clipping and cache installation separately. `composer/src/hccomposer/planner.py:256` assumes constant conditional acceptance $p$ for $(1-p^{K+1})/(1-p)$ expected tokens, or $K+1$ at one. It minimizes round cost per expected token. The round includes draft decode, RTT, bytes/bandwidth, target decode, per-row price and overhead. The deep dive reports GB10 width four 13.64 → 21.51 ms ($c=1.58$), 5060 Ti 9.21 → 21.63 ($2.35$, Strata $1.87$), Metal width five 31 → 105–120, CPU width three $c=3.04$–3.18. At width three at most two drafts can be accepted. That CPU case loses even with perfect free proposals.

**Correctness.** Greedy commit requires each retained row to agree with the serial target on the same prefix. For randomized proposals with actual distribution $q$ and target $p$, [SpecFabric](https://github.com/joshuaswarren/neuralsplice/blob/v1.0.0/spec-fabric/src/specfabric/sampling.py) accepts a proposed $x$ with $\min(1,p(x)/q(x))$ on proposal support. Rejection samples normalized $(p-q)_+$. The accepted mass $\min(p,q)$ plus residual equals $p$. This is the [classical sampler](https://arxiv.org/abs/2211.17192). The greedy Inkling experiment below does not use it.

A verify batch contains the anchor and guesses. After $j$ matches ordinary retention keeps $j+1$ consumed inputs. Guarded scalar replay must remove $W-j$ inputs before replaying row $j$. Removing $W-1-j$ feeds the anchor twice at $j=0$. See `formal/lean/NeuralSplice/Proofs/Ring/tie_serial.lean:9` and `trim_balance.lean:6`. `formal/lean/NeuralSplice/Proofs/Rollback/run_lossless.lean:6` assumes a valid trace and initial prefix. The proofs cover prefix induction, cache hygiene, deduplication, single-use rewind, trim and replay. `formal/lean/NeuralSplice/Proofs/Seqlock/fallback_bound.lean:9` bounds failed advice reads by five loads. `formal/SpecFabricRollback.cfg` uses a binary vocabulary, maximum length four, depth three and two resends. None proves general GPU floating-point equivalence.

I ran `scripts/sync_paper_tables.py --check`, `tools/check_engine_ratios.py` and `formal/lean/verify_pin.py` in both snapshots. Six successful exits. The article mentions eight pinned files. The tag checker actually verifies **10** and current main **11**. The ratio tool checks six receipt groups, including losses 0.839 and 0.713×. This verifies accounting and bytes only. The paper at `paper/neuralsplice.tex:635` describes exact reduction paths. Reported stock CUDA batched verification reproduced only 1–4 of 36 rows on affected tests. Corrected paths report 176/176 through width nine and 36/36 through width four on specified devices. Proof assumptions have to be earned again for each backend.

### 2 · NeuralSplice measurements, with controls

These are reported results from the two articles, [benchmarks](https://github.com/joshuaswarren/neuralsplice/blob/v1.0.0/docs/BENCHMARKS.md), paper and receipts. Tokens/s unless specified. Rounded article endpoints need not divide into the unrounded ratio.

| Path | Baseline → candidate | What was actually measured |
|---|---|---|
| M1 Ultra MLX Qwen3.5-2B | 89 plain / 137 fixed → 160 | Copy tasks, 1.81× plain, 1.17× fixed. High-entropy prose 62 / 73 → 60. Coda 32K 855 → 110 rescored keys, 16/16 hits. |
| M6 MLX Qwen3.5 | 120 plain / 236 CPU → 260 | 2.16× plain. 539 vs 3,006 μs scorer across 350 legs is a component ratio. |
| M1 Max Vulkan | 27 → 31 | IQ2X mix 1.14× |
| RTX 3090 Strata Compact | 138.27 → 303.79 | 2.197× worker decode. HTTP 133.22 → 280.35, 2.104×. Window 8, confidence .95, adaptive controller **off**, 12 prompts ABBA, 192 tokens. |
| Same card at 240K | code 113 plain / 176 production → 257, retrieval 114 / 236 → 373 | 2.28× and 3.28× vs plain. Follow-ups 237,568/240,213 reused on 8/8, separately 12/12 greedy panel with 4,059 offered. Host parking solves oversized snapshots. |
| 3090 llama.cpp IQ3_XXS | 117 → 124 | DFlash2 $K=2$, 1.06× |
| RTX 5090 Qwen3-14B | 134.29 → 164.42 | Online history +22.44%, best fixed 149.46, native lookup 156.34, frozen policy 132.89. Ten prompts, 16 arms, two orders. |
| RTX 5090 Qwen4-35B | 192 → 209 | DFlash2 +9% |
| RTX 5060 Ti Qwen3-4B | 115 → 166 | Adaptive 1.45×. On a different DFlash2 path the checked ratio falls below one. |
| GB10 Qwen3-32B / 14B / Qwen4-35B | 10 → 19 / 24 → 34 / 53 → 72 | Reported 1.84× / 1.43× / 1.37× |
| RTX 5060 Ti → M1 Max | 339.896 → 47.480 seconds | 7.16× vs cold receiver. Same host loopback, Qwen3-0.6B BF16, 65,536 prompt + 24 greedy output, ~7.5 GB F16 KV. |

The [64K ABBA record](https://github.com/joshuaswarren/neuralsplice/tree/v1.0.0/xkv-bridge/receipts/2026-12-14-agent-64k-abba-samehost) gives remote 47.544/47.416 s, local 338.082/341.710 s and four cross-pair ID matches. It is not a measured win over both endpoints. Same-host 3090 short handoffs and the GB10 → M2 Max LAN case can lose to staying put.

**A direct Inkling control exists.** [The release's Inkling receipt](https://github.com/joshuaswarren/neuralsplice/tree/v1.0.0/receipts/2026-12-19-inkling-hf-drafters) reports M5 Max Linux plain 27.850 vs 17.195/16.356 with Red Hat BF16/expanded FP8 DFlash2, and DGX Spark 45.405 vs 31.208/30.550. Each drafter matched only 2/4 outputs on each machine. Accepted/proposed were 194/1228 and 182/1276 on M5, 184/1272 on both Spark arms. These external drafters failed auto-selection. No result here qualifies p1 or DSpark by analogy.
