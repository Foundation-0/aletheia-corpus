# W19 INTELLECT-4 Architecture Report: Exact-Q Verification, Sizing, Law-5 Operator Peel

Task: W19-INTELLECT4-FINISH (LPI-229). Model: Prime Intellect INTELLECT-4 (post-train of DeepSeek-V4-Flash-Base). All inputs are the pre-staged primary artifacts in `intellect4_artifacts/`; zero network calls, zero weight downloads.

## 1. Executive Summary and Verdicts

INTELLECT-4 is a 284,334,567,511-parameter MoE (13,801,959,511 active including embeddings; 12,742,897,751 active excluding embed/head, which is the "13B active" convention) with a native MXFP8 checkpoint of exactly 296,280,377,692 bytes (verified byte-for-byte against `index.json` metadata `total_size`).

Quantization feasibility verdicts (weights + scales + KV cache + runtime overhead):

| Target | 4.0 bpw | 2.5 bpw | 2.0 bpw | 1.5 bpw | Verdict |
|---|---|---|---|---|---|
| RTX 3080 (8 GB) | 151.1 GB | 97.7 GB | 80.0 GB | 62.2 GB | **NO-GO** at any bpw (floor is 6.7x over) |
| M1 Max 32 GB | 151.1 GB | 97.7 GB | 80.0 GB | 62.2 GB | **NO-GO** at any bpw (floor is 1.9x over) |
| M1 Max 64 GB | 151.1 GB | 97.7 GB | 80.0 GB | 62.2 GB | **NO-GO at >= 2.0 bpw**; marginal GO only at the 1.5 bpw floor (53.3 GB bare weights, ~57-59 GB with KV + Metal overhead), quality-degenerate |

The PI's suspicion is confirmed with exact numbers: no consumer target fits this model at any non-degenerate bitwidth. The architecture, however, is genuinely distinctive and worth stealing from (Section 5).

## 2. Exact Footprint (Verified Against Primary Artifacts)

From `tensor_shapes.json` (67,548 tensors) cross-checked against `index.json`:

| Dtype | Tensors | Params | Bytes |
|---|---|---|---|
| F8_E4M3 (MXFP8 e4m3) | 33,325 | 281,263,734,784 | 281,263,734,784 |
| U8 (E8M0 scales, 1 per 32 params) | 33,325 | 8,789,491,712 (scales, not params) | 8,789,491,712 |
| BF16 (keep-list: wo_a, indexer, compressor, ffn.gate, lm_head, embed) | 254 | 3,032,743,936 | 6,065,487,872 |
| F32 (norms, hc_* weights, attn_sink, gate.bias) | 641 | 35,761,751 | 143,047,004 |
| I64 (tid2eid hash tables) | 3 | 2,327,040 | 18,616,320 |
| **Total** | 67,548 | **284,334,567,511** | **296,280,377,692** |

Exact identities verified in `verify_intellect4_operators.py`: `32 * scales == fp8 params` (one E8M0 scale per 32 elements, MXFP8 block size); total bytes == `index.json` metadata `total_size` == 296,280,377,692; component census (routed 277,025,390,592 + attn 5,086,317,888 + shared 1,082,130,432 + embed 529,530,880 + head 529,530,880 + router 47,426,048 + norm/hc 34,240,791) sums exactly to the total.

Structure behind the census: 43 layers x 256 routed experts, each expert = w1 (2048x4096) + w2 (4096x2048) + w3 (2048x4096) = 25,165,824 params; 1 shared expert per layer (same shapes); router gate weight (256x4096 BF16) per layer plus gate.bias (F32, 256) in only 40 of 43 layers; 3 hash layers carry `tid2eid` I64 tables of shape [129280, 6] (token-id to expert-id, 6 experts per token).

Active parameters per token (exact integer): everything dense + 6/256 of routed experts = 13,801,959,511 including embed+head; 12,742,897,751 excluding them. The official "13B active" is the no-embedding compute convention.

## 3. Exact Sizing and Quant Feasibility

### 3.1 Weight memory at target bitwidths

Model: `bytes = params * bpw / 8 + params/32` (one scale byte per 32 params, MXFP-style; GGUF K-quants carry 1-2 scale bytes per 32, so this is the optimistic floor).

| bpw | Weight bytes | Scale bytes | Total | GiB |
|---|---|---|---|---|
| 4.0 | 142,167,283,755.5 | 8,885,455,222 | 151,052,738,978 | 140.68 |
| 2.5 | 88,854,552,222 | 8,885,455,222 | 97,740,007,444 | 91.03 |
| 2.0 | 71,083,641,878 | 8,885,455,222 | 79,969,097,100 | 74.48 |
| 1.5 | 53,312,731,408 | 8,885,455,222 | 62,198,186,630 | 57.93 |
| native MXFP8 | | | 296,280,377,692 | 275.93 |

### 3.2 KV cache (fp8, 1 byte/element; model verified in check C4)

Every one of the 43 layers keeps a 128-token sliding window (tech report Appendix D: "Sliding-window attention over the most recent 128 tokens, present in every layer"): fixed cost 43 x 128 x 512 = 2,818,048 bytes. Per-token cost: 21 CSA layers x 512/4 + 20 HCA layers x 512/128 + 21 indexer states x 128/4 = 2,688 + 80 + 672 = 3,440 bytes/token.

| Context | KV bytes | GB |
|---|---|---|
| 4K | 16,908,288 | 0.017 |
| 32K | 115,539,968 | 0.116 |
| 1M (max) | 3,609,919,488 | 3.610 |

KV cache is negligible next to weights at any context length; the 1M-context claim is affordable precisely because of the three-tier compression (dense attention at head_dim 512 over 43 layers would cost 43 x 512 x 2 x T bytes, roughly 60x more at 1M).

### 3.3 Verdicts per hardware target

- **RTX 3080 8 GB: NO-GO.** The absolute floor (1.5 bpw bare weights, no scales) is 53.3 GB, 6.7x over capacity. Active-only weights at 4 bpw would be 6.9 GB, but MoE routing requires all 256 experts per layer resident for arbitrary token routings; expert offload over PCIe yields glacial decode. Even a 12 GB 3080 variant changes nothing.
- **M1 Max 32 GB: NO-GO.** Floor 53.3 GB bare weights is 1.67x over; with scales 62.2 GB is 1.94x over. Not feasible at any bpw >= 1.0 (1.0 bpw bare = 35.5 GB, still over once runtime is included).
- **M1 Max 64 GB: NO-GO at >= 2.0 bpw** (80.0 GB with scales). **Marginal GO only at the 1.5 bpw floor**: 53.3 GB bare weights + 0.12 GB KV (32K) + ~3-5 GB Metal runtime/activations lands at ~57-59 GB, inside 64 GB unified memory only if nothing else runs. This is a degenerate, quality-destroying configuration; the honest answer to the quant requester is NO for 32 GB and "only at the 1.5-bit floor, barely" for 64 GB.
- For reference, the native MXFP8 checkpoint (296.3 GB) needs ~300 GB: multi-GPU serving (the README's own vLLM command uses tensor-parallel-size 4) or a 256 GB+ Apple Silicon studio target with aggressive quant.

Stock support (from staged artifacts only, no network): vLLM supports INTELLECT-4 on `main` (README; expected in 0.37.0) with custom tokenizer/reasoning/tool-call parsers; llama.cpp has a DeepSeek-V4 loader (`ds4.cpp`, expects sqrtsoftplus MoE scoring, fused mHC kernels); mlx-lm support and community quants could not be verified offline.

## 4. Verification Script: Bugs Found, Fixes, R4 Parity

`scripts/verify_intellect4_operators.py` (36 checks, stdlib `fractions.Fraction`/`int` only, zero floats, zero bare asserts, every check an explicit if/raise) was drafted by the prior worker with 7 defects, all found by running it and fixed:

1. Crash on Python's 4300-digit int-to-str limit when printing exact rational details (fixed with `sys.set_int_max_str_digits(0)`).
2. **C6 mathematical error**: the draft claimed sum-zero within-window contrasts lie in the kernel of softmax-gated (oblique) compressor pooling. False: the kernel of the row-broadcast pooling matrix `C = 1 w^T` is exactly `{v : w.v = 0}`, not the sum-zero hyperplane; only uniform pooling annihilates contrasts. Replaced with exact checks of the true statements (oblique kernel, uniform-only contrast annihilation, rank-1 projector idempotence `C@C == C`, DC preservation).
3. **C8 bug**: `rot(n)` for negative n returned the identity (Python `range(-3)` is empty) instead of the inverse rotation; fixed via conjugate. The conjugate-RoPE relative-position identity now verifies exactly.
4. **C9 mathematical error**: the draft modeled the Value-Brake 4:1 criterion as extra-bit allocation, which ties at 1:1 under the error model `E = S*4^-b`. The correct 4:1 criterion is bit *moving* between two channels: `dE = 4^-b * (3*S2 - (3/4)*S1)`, negative iff `S1 > 4*S2`, with an exact tie at `S1 = 4*S2`. Rewritten and certified exactly, plus the closed form.
5. C10 indexed the wrong entry in the first-visibility check; replaced with the exact statement "t = (w+1)m - 1 is the first query that can see entry w".
6. C7 detail-string subscript bug and JSON serialization of raw Fractions (fixed with `default=str`).
7. The draft contained float64 sections (Sinkhorn convergence, sigmoid composite); the mission requires zero floats, so both were replaced with exact rational equivalents: an exact eps=0 Sinkhorn fixed-point check on a doubly-stochastic matrix, and an exact degree-1-homogeneity + radial-annihilation check for RMSNorm o hc_head built on perfect-square constructions and a squared-identity scale-invariance proof that needs no square roots.

R4 parity (3 runs, all exit 0, 36/36 checks pass):

```
-I -B        SHA-256 d4e2ae365c29a75704f2fb92e1ce6c1d33984b3ef722e08fec8724ffafc43721
-I -O -B     SHA-256 d4e2ae365c29a75704f2fb92e1ce6c1d33984b3ef722e08fec8724ffafc43721
-I -B -W error SHA-256 d4e2ae365c29a75704f2fb92e1ce6c1d33984b3ef722e08fec8724ffafc43721
```

Outputs saved to `w19intellect4_r4/out_{A,B,C}.txt`; identical hashes confirm determinism across flag combinations.

## 5. Law-5 Bare-Operator Extraction (Stage A -> Stage B, Branding Stripped)

Every distinctive operator, stripped to its exact mathematical content (sources: `config.json`, `ds4.cpp` reference kernels, tech report Appendix D, README):

**O1. Manifold-constrained hyper-connections (mHC), 4 residual streams.**
Stage A: "hyper-connections with Sinkhorn-normalized mixing for stable deep training".
Stage B: per token, gates are computed from `RMSNorm(concat(streams))` (scale-invariant input) via a learned linear map `hc_fn` (24 x 16384) + per-group affine + sigmoid; three gate groups: `pre` (sigmoid + eps, mixes streams before each block), `post` (2*sigmoid, scales block output), and `comb` (a per-token 4x4 matrix made doubly stochastic by Sinkhorn: row softmax, + eps, one column normalization, then 19 x (row + column) normalizations, 20 iterations total). Block output for stream dst: `post[dst] * block_out + sum_src comb[dst,src] * residual[src]`. A final `hc_head` re-gates and sums the streams before the last norm.

**O2. Three-tier attention hierarchy.**
Stage A: "1M-token context via compressed sparse attention".
Stage B: every layer runs sliding-window attention over the last 128 tokens with learned attention sinks (F32, 64 per layer); layers 0-1 are window-only; the remaining 41 alternate CSA (each entry pools a 4-token block together with the previous block, i.e. overlapping 8-token reads; each query attends to up to 512 entries chosen by a learned indexer) and HCA (each entry pools 128 tokens; each query attends to ALL earlier entries of its document). Single shared KV head (`num_key_value_heads = 1`) across 64 query heads, head_dim 512; entries serve as both keys and values.

**O3. Softmax-gated compressor pooling with overlap.**
Stage A: "learned compression of token blocks".
Stage B: per block, a score state and a kv state are produced by learned projections; the entry is `RMSNorm(rope(sum_i softmax(score_i) * kv_i))` over the 2 x ratio overlapping rows (previous block + current block), with YaRN RoPE (theta 160000, factor 16, original context 65536) applied to the rotary slice. The indexer has its own compressor producing top-k indices.

**O4. MoE routing stack.**
Stage A: "256 experts, top-6, aux-loss-free balancing".
Stage B: router logits -> `sqrtsoftplus` scoring (llama.cpp loader hard-requires it) -> top-6 selection with `norm_topk_prob` (renormalize selected probs to sum 1) -> `noaux_tc` balancing via a learned per-expert gate.bias (present in 40 of 43 layers) instead of an auxiliary loss -> routed output scaled by 1.5; plus 1 always-on shared expert per layer; plus 3 hash layers where routing is a pure I64 lookup table `tid2eid[token_id] -> 6 expert ids` (zero router FLOPs, exactly reproducible).

**O5. MLA-style low-rank projections with QK norm and partial RoPE.**
Stage A: "efficient attention projections".
Stage B: q and o projections are LoRA-style low-rank (`q_lora_rank = 1024`, `o_lora_rank = 1024`, `o_groups = 8`); RMSNorm on q and kv (`q_norm`, `kv_norm`); RoPE applied to only 1/8 of the 512 head dims (partial_rotary_factor 0.125, qk_rope_head_dim 64, theta 10000); compressed entries get YaRN-scaled RoPE.

**O6. Clamped SwiGLU experts.**
Stage A: "gated FFN".
Stage B: expert MLP = w3, w1 (gate/up, 4096 -> 2048 each) and w2 (down, 2048 -> 4096) with SiLU gating and a pre-activation clamp (`swiglu_limit = 10.0`, exported per layer as swiglu clamp exp) bounding the gate linear regime.

**O7. MXFP8 quantization with a sensitivity keep-list.**
Stage A: "FP8 training and serving".
Stage B: E4M3 values with one E8M0 scale per 32 elements (exact census: 8,789,491,712 scales x 32 = 281,263,734,784 values); keep-list in BF16: `wo_a`, all indexer and compressor tensors, `ffn.gate`, `lm_head`; norms, hc weights, attention sinks in F32.

**O8. One NextN multi-token-prediction layer + RLM post-training architecture.**
Stage A: "native recursive language model trained with async RL".
Stage B: `num_nextn_predict_layers = 1` (next-token head input width = hc_mult x n_embd); post-training runs 3 reasoning efforts (low/high/max) in a single RL run; expert routes are stored alongside the KV cache so the trainer replays the exact routes the inference engine used (exact on-policy replay); bidirectional KV transfer between prefill and decode engines.

## 6. Cross-Pollination Against Our Active Pillars

- **RMSNorm radial killer (Paper 2 v2): PRESERVED, and structurally guaranteed.** Because mHC gates read `RMSNorm(flattened streams)` (scale-invariant), `hc_head` is exactly degree-1 homogeneous, so the final RMSNorm annihilates the radial direction exactly (certified in C7 with zero floats). No logit softcapping exists in this architecture; QK-norm modifies attention-logit geometry but not the residual-stream radial structure. Our Woodbury-Tikhonov resolvent identity for RMSNorm Jacobian verifies exactly against this architecture's norms (C7).
- **Value-Brake 4:1 bit exchange (quant#205/#207): EXACT MATCH, newly certified.** C9 now proves the exact tie at `S1 = 4*S2` for bit-moving under `E = S*4^-b`. Direct application: expert w1/w3 (2048x4096) vs w2 (4096x2048) sensitivity-driven bit allocation; experts are 97.4% of all parameters, so this exchange rule dominates any quant of this model class.
- **Compressor pooling = rank-1 oblique projector: EXACT OPERATOR HOMOMORPHISM with our rank-1 Woodbury/TANG_KRON analyses.** `C = 1 w^T` with `w^T 1 = 1` is idempotent, rank 1, spectrum exactly {1, 0, ..., 0}, self-adjoint iff w is uniform (C6 certified). The draft's false "contrast annihilation" claim is itself a lesson: oblique projectors annihilate `{w.v = 0}`, not sum-zero contrasts.
- **Sinkhorn comb = soft permutation: homomorphism with our Diffusion Synchronous Scan Cycle / Flow-PLC thinking.** A doubly-stochastic matrix is a convex combination of permutation matrices (Birkhoff); the mHC comb is a per-token learned soft permutation over 4 streams, nonexpansive in 2-norm (C5 certified exactly: row sums of `C^T C` equal 1). Discrete routing relaxed to a convex mixture, exactly the synchronous-scan relaxation pattern.
- **Hash routing (tid2eid) = exact deterministic routing: homomorphism with our interval-winner / epistemic_rag determinism pillars.** Routing becomes a pure lookup: zero router FLOPs, bit-exact reproducibility across trainer and inference (which is why routes can be stored in the KV cache and replayed exactly).
- **Attention sinks + 128-token window: matches our sink/PC-WSC spectral filtering pillar.** Learned sink entries absorb softmax mass so the windowed softmax keeps bounded entropy; the sliding window bounds the spectral radius of the attention operator per layer.
- **Honest obstruction:** HCA attends to ALL earlier entries (unbounded span within document), so per-query attention cost grows with position for HCA layers and the indexer; the tech report itself notes later queries cost more. Any transfer of this hierarchy to our small models must respect that HCA is not constant-time.

## 7. SOP-27 Recursive "Why?" Peel (T1-T4 Sieve)

**O1 mHC / Sinkhorn comb.**
- T1 (surface): "stabilizes very deep training".
- T2: four residual streams multiply residual bandwidth and prevent representation collapse across 43 layers.
- T3: constraining the mix to the Birkhoff polytope keeps the map nonexpansive, so residuals cannot amplify layer over layer.
- T4 (CERTIFIED_BEDROCK): doubly-stochastic => `||C||_2 <= 1` exactly (C5: row sums of `C^T C` are exactly 1); Sinkhorn iterates are exactly diag(a) S diag(b) so cross-ratios are invariant (C5); degree-1 homogeneity + final RMSNorm gives exact radial annihilation (C7).
- FALSE_BEDROCK_SUSPECT: (a) that mHC is *necessary* at 43 layers (no public ablation in the staged artifacts); (b) the eps inside Sinkhorn (hc_eps = 1e-6) breaks exact doubly-stochasticity, so the nonexpansive certificate holds only in the eps -> 0 limit; (c) 20 Sinkhorn iterations per token per layer is a real FLOPs tax whose necessity is unverified.

**O2 Three-tier attention.**
- T1: "1M context at low cost".
- T2: KV bytes and attention FLOPs scale sublinearly in context; long-range retrieval is delegated to compressed entries.
- T3: a memory hierarchy (window / 4x / 128x) matches the statistical hierarchy of language (local syntax, document-level semantics).
- T4 (CERTIFIED_BEDROCK): exact KV arithmetic (C4): 3,440 bytes/token vs ~44,032 bytes/token for dense 43-layer head_dim-512 KV, a 12.8x reduction; causal visibility threshold `w < (t+1)//m` exact (C10).
- FALSE_BEDROCK_SUSPECT: retrieval quality at 128x compression (HCA) for needle-in-haystack style tasks is unquantified in the staged artifacts; the indexer topk=512 cap means CSA recall is bounded by construction.

**O3 Compressor pooling.**
- T1: "learned compression is better than mean pooling".
- T2: softmax gating lets the model choose what to keep per block.
- T3: overlapping windows (block + previous block) give every entry left context, removing boundary artifacts.
- T4 (CERTIFIED_BEDROCK): the pooling map is an exact rank-1 idempotent projector `C = 1 w^T` (C6); DC preserved exactly; kernel exactly `{w.v = 0}`.
- FALSE_BEDROCK_SUSPECT: that learned gating beats uniform pooling on downstream loss (no ablation staged); oblique projectors are not self-adjoint, so gradients through them are not the adjoint of the forward map, a subtlety often ignored.

**O4 MoE routing stack.**
- T1: "aux-loss-free balancing avoids interference with the language objective".
- T2: bias-based balancing (noaux_tc) moves load without touching gradients; sqrtsoftplus scoring reshapes the logit distribution; norm_topk_prob keeps selected-prob scale stable.
- T3: hash layers remove router noise entirely for 3 layers and guarantee exactly reproducible routes for RL replay.
- T4 (CERTIFIED_BEDROCK): top-k selection is invariant under any strictly monotone scoring transform (sqrtsoftplus is monotone), so the scoring function cannot change *which* experts are chosen, only their weights; hash-table routing is exactly deterministic (C11: the I64 payload is exactly the 3 tid2eid tables, 18,616,320 bytes).
- FALSE_BEDROCK_SUSPECT: that hash routing preserves quality (semantically similar tokens can collide to the same expert set); that gate.bias balancing converges to the same load distribution as aux-loss balancing (unverified here); note gate.bias exists in only 40 of 43 layers, an inconsistency whose reason is not documented in the staged artifacts.

**O5 Low-rank projections + QK norm + partial RoPE.**
- T1: "parameter and KV efficiency".
- T2: rank-1024 bottlenecks cut projection FLOPs; QK-norm tames attention logit growth; partial RoPE keeps 7/8 of dims position-agnostic.
- T3: NoPE dims carry length-invariant semantics while RoPE dims carry position, combining extrapolation with stability.
- T4 (CERTIFIED_BEDROCK): conjugate-RoPE identity: attending over keys rotated by R(s) then rotating the output by R(-t) equals attending over keys rotated by R(s-t) exactly (C8, exact rationals); single KV head minimizes KV bytes for a given head_dim by construction.
- FALSE_BEDROCK_SUSPECT: that rank 1024 is sufficient for 64 heads x 512 dims (no staged ablation); YaRN factor 16 on compressed entries assumes compress-position semantics transfer from the base model.

**O6 Clamped SwiGLU.**
- T1: "training stability".
- T2: clamping the gate pre-activation bounds SiLU's linear regime and prevents exponential blowup in the up-projection.
- T3: bounded activations quantize better (smaller dynamic range per tensor).
- T4 (CERTIFIED_BEDROCK): the clamp bounds the activation range exactly, which bounds per-tensor quantization error for any fixed bitwidth (monotone in range).
- FALSE_BEDROCK_SUSPECT: the specific limit 10.0 is inherited, not derived, in the staged artifacts.

**O7 MXFP8 with keep-list.**
- T1: "FP8 everywhere for speed".
- T2: E4M3 with per-32 E8M0 scales keeps relative error bounded per block.
- T3: the keep-list protects tensors whose function is discrete (argmax topk in the indexer, router logits) or tiny (norms, sinks), where quantization error flips decisions rather than perturbing values.
- T4 (CERTIFIED_BEDROCK): exact byte census (C1: 32 x scales == values; total == index total_size); argmax-flip sensitivity is a discrete, threshold phenomenon, qualitatively different from value perturbation.
- FALSE_BEDROCK_SUSPECT: that BF16 keep-list tensors could not survive FP8 with per-tensor scaling (no staged ablation); MXFP8 E4M3 has no inf and limited range, so activation outliers remain a risk the config does not address.

**O8 NextN + RLM post-training.**
- T1: "native agentic model".
- T2: MTP head improves speculative decoding and planning; reasoning-effort conditioning (low/high/max) trains one model to three compute budgets; route storage in KV cache makes RL exactly on-policy.
- T3: decoupled inference/training/orchestration lets a single rollout run up to 48 hours across 60k+ sandboxes.
- T4 (CERTIFIED_BEDROCK): route replay is bit-exact because routing inputs (hidden states, hash tables) are deterministic given the checkpoint; async RL correctness reduces to versioned weight broadcast (layerwise streaming, pause-before-broadcast protocol described in the report).
- FALSE_BEDROCK_SUSPECT: the off-policy gap from tokens generated across policy versions mid-turn (the report itself names this); whether 3 efforts in one run trade capacity against each other (unquantified).

## 8. Actionable Takeaways (Falsifiable, With Kill Gates)

1. **Rank-1 oblique pooling probe (interp/quant).** Implement CSA-style softmax-gated block pooling in a small model and probe what information survives each compression ratio. Kill gate: if downstream loss degrades > 2% at 4x compression with learned gating vs uniform pooling, abandon learned gating and keep uniform (which is the orthogonal projector and annihilates contrasts exactly).
2. **4:1 bit-exchange for MoE expert quants (quant).** Measure per-tensor sensitivities S(w1/w3) vs S(w2) in our own MoE models and move bits across the exact tie S1 = 4*S2 (now certified, C9). Kill gate: if measured sensitivity ratios never cross 4:1, the rule never triggers and uniform bitwidth stands.
3. **mHC-lite for small-model training (train).** 2-4 residual streams with a Sinkhorn comb (few iterations, eps -> 0) in modded-nanogpt-scale runs. Kill gate: if no val-loss improvement at matched FLOPs within a fixed step budget, drop; also track the FLOPs tax of Sinkhorn iterations honestly.
4. **Hash-routing determinism for RL replay (train).** Replace the learned router with a token-id hash table in one RL fine-tune to get bit-exact route replay. Kill gate: if task reward drops vs the learned router, keep the learned router and store routes in the KV cache instead (the INTELLECT-4 solution).
5. **Argmax-flip quant sensitivity census (quant).** For our models, measure topk/argmax flip rate per block type under 4-bit and 2-bit quant; use it to derive a keep-list like O7's. Kill gate: if flip rate is negligible at 4 bpw for all block types, skip the keep-list entirely.

## 9. Artifact Paths

- Verify script: `scratch/lpi206_ml_campaign/scripts/verify_intellect4_operators.py` (36/36 PASS, zero floats, zero bare asserts)
- R4 parity outputs: `scratch/lpi206_ml_campaign/w19intellect4_r4/out_{A,B,C}.txt` (identical SHA-256 d4e2ae365c29a75704f2fb92e1ce6c1d33984b3ef722e08fec8724ffafc43721)
- Primary artifacts: `scratch/lpi206_ml_campaign/intellect4_artifacts/` (config.json, ds_v4_flash_base_config.json, README.md, blog.txt, intellect4_tech_report.txt, ds4.cpp, tensor_shapes.json, index.json)
- This report: `scratch/lpi206_ml_campaign/REPORT_W19_INTELLECT4_ARCHITECTURE.md`
- Receipt: `scratch/lpi206_ml_campaign/RECEIPT_W19_INTELLECT4_ARCH.md`
