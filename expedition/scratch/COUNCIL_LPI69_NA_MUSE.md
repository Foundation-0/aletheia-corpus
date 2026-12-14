# EXP-TUBEGUARD-1 — Systems & GPU Kernel Architecture Specification

## Macroscopic Wilkinson Tube Unification: Zero-Overhead `TubeGuard` + Blackwell `sm_120` `NVFP4` / Mean-Centered `FWHT-16` Fused Kernels

| Field | Value |
|---|---|
| Document | `COUNCIL_LPI69_NA_MUSE.md` — North-America Systems & GPU Kernel Architecture seat |
| Targets | `SiliGoedel-V3.2` (2.125 bpw / NVFP4-class), `Qwen4-35B-A3B` MoE; production serving `SiliQuant` |
| Hardware | Blackwell `sm_120` (RTX PRO 6000 Blackwell, RTX 5090, GeForce Blackwell); datacenter `sm_100` explicitly out of scope except §3.5 contrast |
| Benchmark pool | Brev `sm_120`, hard cap **$14.18** (§4) |
| Principle | Guard the *decision boundary*, not every logit. Pay precision cost only where the quantized argmax / top-$k$ routing decision is provably within one tube radius of flipping. All other tokens take the unmodified fast path at zero extra HBM traffic |

### 0. Notation and invariants used throughout

- $d$: hidden size. `SiliGoedel-V3.2`: $d$ per checkpoint card (examples below use $d=4096$; substitute the shipped value — every formula is parametric in $d$, $V$, $L$).
- $V$: vocabulary size. Worked examples use $V = 151{,}936$ (Qwen-class tokenizer) and $V=128{,}256$ where noted; substitute shipped $V$.
- $z \in \mathbb{R}^V$: exact (BF16/FP16-model) final logits for one decode step; $\tilde z$: quantized-model logits actually computed.
- $z_{(1)} \ge z_{(2)} \ge \dots$: sorted exact logits. $e^*=\arg\max z$, $\tilde e=\arg\max\tilde z$.
- $\tilde\Delta_{\mathrm{logit}} = \tilde z_{(1)}-\tilde z_{(2)}$: margin *as computed by the quantized fast path* (this is the only margin available at inference; §1.2). It is a lower-bound proxy for the exact margin up to logit error $\varepsilon_z=\|\tilde z-z\|_\infty$ (§1.4 calibration).
- $\tau$: escalation threshold on $\tilde\Delta_{\mathrm{logit}}$; $\tau_{\mathrm{router}}$: analogue for MoE gating (§2).
- $p_{\mathrm{esc}} = \Pr[\tilde\Delta_{\mathrm{logit}} < \tau]$: escalation fraction, measured per §4 gate, target $0.05$–$0.10$ on the production mix — **not assumed**; §1.5 derives cost as a function of $p_{\mathrm{esc}}$ so the kill criterion is falsifiable.
- $B_{\mathrm{HBM}}$: sustained HBM bandwidth (bytes/s), measured (§4), nameplate values are only for sizing: RTX 5090 ≈ 1.79 TB/s GDDR7, RTX PRO 6000 Blackwell ≈ 1.6 TB/s class. Never quote nameplate in a gate decision.
- $b$: decode batch (sequences in flight). $b=1$ is the latency-critical single-stream case and the worst case for Tier-2 amortization; offline batched serving amortizes better (§1.5).
- Tube invariant (the whole design): **if $\tilde\Delta_{\mathrm{logit}} \ge 2\varepsilon_z$ then $\tilde e = e^*$**, because $|\tilde z_{e^*} - z_{e^*}|\le\varepsilon_z$, $|\tilde z_{\tilde e}-z_{\tilde e}|\le\varepsilon_z$, and a flip requires the exact gap to be $<2\varepsilon_z$. $\tau$ is set $\ge 2\hat\varepsilon_z$ at a calibrated quantile (§1.4), so non-escalated tokens are *provably* argmax-identical to the unquantized model under the $\varepsilon_z$ bound — not merely empirically lucky.

---

## 1. Zero-Overhead Inference-Time Output `TubeGuard` (Selective FP16/BF16 Escalation)

### 1.1 Placement and exact decode-step control flow

`TubeGuard` lives **inside the existing final `lm_head` GEMV + top-$k$ kernel**. It adds no kernel launch, no HBM read, and no device→host synchronization on the fast path. The escalation decision is a device-side predicate consumed by the sampler; only escalated positions (a sparse subset) touch Tier-1 or Tier-2 (§1.3, §1.5).

Per decode step, per sequence (the $b>1$ case is the same kernel with a `view_id` dimension; see §1.2.3):

```
1.  backbone_forward_quantized(h_1..h_{L-1}, x_t)          # existing NVFP4 path, unchanged
2.  h_L = final_rmsnorm(h)                                  # existing kernel, unchanged
3.  (top1_id, top2_id, z1, z2, packed_logits_tile?) =
        lm_head_gemv_tubeguard(W_lmhead_NVFP4, h_L)         # §1.2 — replaces plain lm_head+argmax
4.  margin = z1 - z2                                        # warp-broadcast, in registers
5.  if margin >= tau:  token = top1_id                     # FAST PATH: sample per policy (greedy/temp)
       # zero extra HBM reads, zero extra kernels, zero sync
6.  else: esc_flag[step] = 1                               # escalate this position only
7.  if any esc_flag in step: run Tier-1 (§1.3);             # default. Tier-2 (§1.5) only if
       tier1_residual_margin also < tau1                   # Tier-1 cannot resolve the position
8.  token = argmax(refined_logits) for escalated positions # sampler reads flag-indirected result
9.  append token; loop
```

Hard rules:

1. **No `.item()`, no stream sync, no host branch on the margin in the hot loop.** The `margin >= tau` test and the `token` select are device-side `select` operations in the sampler kernel that already reads `top1_id`. A host sync per step costs 5–20 µs of pipeline bubble and serializes continuous batching — that alone would exceed the entire TubeGuard overhead budget (§1.5).
2. **Escalation is per-position, never per-step- abort.** A step with one escalated position does not re-run the backbone for the whole batch except under Tier-2's batched-verifier mode (§1.5.2), where the re-eval is explicitly amortized.
3. **Greedy vs. sampling:** for sampled decoding (temperature/top-$p$), the guard criterion is unchanged in form but the action changes: escalated positions draw from the Tier-1-refined distribution instead of $\tilde z$. Non-escalated sampled positions are astronomically likely to be from the same top-1-dominated region that passed the margin test; the *proof* in §0 covers argmax, and for sampling the guard bounds total-variation distance by the same $2\varepsilon_z/\tau$ argument applied to the softmax (Lipschitz in $\ell_\infty$ logit perturbation with constant $\le 1$). State this honestly in eval reports: greedy = exact-equivalence claim; sampling = bounded-TV claim.
4. **Speculative-decoding composition:** if a draft model proposes a block, apply the margin test per drafted position against the *target-model* logits produced by the verify GEMV (§1.5.2). Acceptance already pays for the target pass; TubeGuard then costs only the in-register margin (§1.2) — the cheapest composition, and the recommended production mode when a draft exists.

### 1.2 Zero-extra-HBM top-2 margin inside the `lm_head` GEMV

#### 1.2.1 Why the margin is free

The `lm_head` GEMV reads $W_{\mathrm{lmhead}}$ once (quantized: $V \times d$ E2M1 nibbles @ 0.5 B/elem + E4M3 scales @ 1 B/16 elem + global scale) and computes every logit $\tilde z_i = \langle \tilde w_i, h_L\rangle$ in registers before writeback. Top-2 extraction is a *reduction over values already in registers* — it touches no extra memory. The only added work is shuffle/compare instructions in the epilogue, hidden under the GEMV's HBM latency (§4 measures this; kill gate §4.6).

#### 1.2.2 Warp layout and butterfly top-2 reduction

Standard decode GEMV tiling: one warp owns a contiguous tile of vocabulary rows; each lane accumulates a partial dot product for its rows into registers (split-$d$ across lanes, or split-$V$ across lanes — either works; the reduction below is written for split-$V$, the common `lm_head` decode layout where lane $\ell$ finishes a subset of logits in registers, then a warp reduction finds the warp's top-2, then block/shared reduction merges warps via atomics-free two-phase merge).

Per-warp top-2 butterfly (5 shuffle stages for 32 lanes; each stage merges two (value,id) pairs keeping the larger, tie-break by smaller id for determinism):

```cuda
// Each lane holds its local best two: (v1,i1), (v2,i2), v1>=v2. -inf if empty tile.
struct Top2 { float v1, v2; int i1, i2; };

__device__ __forceinline__ Top2 top2_merge(Top2 a, Top2 b) {
    // merge two sorted pairs -> sorted top-2. 3 compares, fully in registers.
    Top2 r;
    if (a.v1 >= b.v1) { r.v1 = a.v1; r.i1 = a.i1;
                        r.v2 = fmaxf(a.v2, b.v1); r.i2 = (a.v2 >= b.v1) ? a.i2 : b.i1; }
    else              { r.v1 = b.v1; r.i1 = b.i1;
                        r.v2 = fmaxf(b.v2, a.v1); r.i2 = (b.v2 >= a.v1) ? b.i2 : a.i1; }
    return r;
}

__device__ __forceinline__ Top2 warp_top2(Top2 t) {
    #pragma unroll
    for (int mask = 16; mask > 0; mask >>= 1) {          // 5 stages: 16,8,4,2,1
        Top2 o;
        o.v1 = __shfl_xor_sync(0xffffffffu, t.v1, mask);
        o.v2 = __shfl_xor_sync(0xffffffffu, t.v2, mask);
        o.i1 = __shfl_xor_sync(0xffffffffu, t.i1, mask);
        o.i2 = __shfl_xor_sync(0xffffffffu, t.i2, mask);
        t = top2_merge(t, o);
    }
    return t;   // valid in EVERY lane (xor-butterfly) — broadcast is free, no __shfl_sync(…,0)
}
```

- Cost: 5 stages × 4 shuffles = **20 `SHFL` + ~15 FMNMX/ISETP per warp**, all register-resident, issue-hidden behind the next tile's loads (§4.5 asserts `SHFL` issue stalls stay off the critical path; expected $\le$1–2% GEMV time, measured not asserted).
- Block merge: warps write their Top2 (16 B) to shared, warp 0 reduces ≤ 32 Top2s in registers/shared, writes `(top1_id, z1, z2, margin)` once per sequence per step. No global atomics on the fast path (atomics would serialize across the $b$ dimension and complicate determinism).
- `margin = z1 - z2` is computed in the same epilogue; `esc_flag = (margin < tau)` is a single `ISETP` written to a pinned-shape `uint8` buffer `[b]`.

#### 1.2.3 Batched decode

With continuous batching, each sequence's `lm_head` tile set is independent. The kernel grid is `(ceil(V / rows_per_tile), b)` (or a persistent-kernel tile scheduler); Top2 state is per-(tile, sequence), merged per sequence exactly as above. `esc_flag[b]` is produced every step at a cost of $b$ bytes of writeback — negligible against the $V{\cdot}d{\cdot}0.5625$ B quantized `lm_head` read.

### 1.3 Tier-1 — Head-Only / Residual-Patch Escalation (no full-model BF16 copy)

Tier-1 resolves the position with a *small, always-resident* high-precision patch. It never streams backbone weights. Three composable sub-mechanisms, in order of preference:

**(a) Exact FP16 `lm_head` re-eval (default Tier-1).** A dense FP16 copy of the `lm_head` matrix only, kept resident:

$$
\mathrm{VRAM}_{\mathrm{T1a}} = V \cdot d \cdot 2\ \mathrm{B}
$$

Worked numbers: $V{=}151{,}936,\ d{=}4096 \Rightarrow 151936 \times 4096 \times 2 = 1.245$ GB. At $V{=}128{,}256,\ d{=}4096$: 1.051 GB. Against a 35B-class NVFP4 model ($\approx 35{\times}10^9 \times 0.5625 \approx 19.7$ GB weights + activations/KV), Tier-1(a) is **≈ 5–6% VRAM overhead** and — critically — it is *not* a second model copy; it is one matrix. If VRAM is tight, tier-1(b) replaces it:

**(b) Low-rank + sparse residual patch.** Store $W_{\mathrm{lmhead}}^{FP16} \approx \tilde W_{\mathrm{lmhead}}^{\mathrm{dequant}} + U_r \Sigma_r V_r^{\top}$ (top-$r$ SVD of the quantization residual, $r = 32$–$128$) with optional LoRA-style $A\in\mathbb{R}^{V\times r}$... in practice store the two thin factors $P \in \mathbb{R}^{V\times r}$, $Q\in\mathbb{R}^{r\times d}$ in FP16:

$$
\mathrm{VRAM}_{\mathrm{T1b}} = 2\,(V r + r d)\ \mathrm{B} \;\xrightarrow{V=151936,\,d=4096,\,r=64}\; 2\,(9.72\mathrm{M} + 0.26\mathrm{M}) \approx 19.97\ \mathrm{MB}
$$

i.e. **~20 MB, three orders below (a)**. The refined logit is $\tilde z_i + \langle P_i, (Q h_L)\rangle$; note $Qh_L$ ($r{\times}d$ GEMV) is computed **once per escalated position**, then the $V{\times}r$ GEMV is the streaming cost. Residual RMS after rank-$r$ correction must be validated offline (§1.4); if the tube bound $2\varepsilon_z^{(T1)} < \tau_1$ is not met at chosen $r$, fall back to (a) — this is a calibration outcome, not a runtime surprise.

**(c) Last-$m$-layer residual refinement.** Re-run the final $m$ backbone layers ($m=1$–$2$) in FP16 for escalated positions only, starting from the quantized run's hidden state at layer $L{-}m$ (which must be tapped — one extra activation read of $d$ floats per position, in L2). Cost is $m/L$ of a full FP16 step *per escalated position*, VRAM = FP16 copy of $m$ layers only: $\approx (m/L)\times$ model FP16 size ($m{=}2, L{=}40$, 35B: $\approx 3.5$ GB — **only** choose this if (a)/(b) empirically fail to resolve; it exists because some logit errors originate in late-layer representation error, not `lm_head` weight error, and (a) cannot fix those).

**Tier-1 latency formula** (per escalated position, decode $b_e$ escalated sequences):

$$
T_{\mathrm{T1a}} \;=\; \frac{V\,d\cdot 2\ \mathrm{B}}{B_{\mathrm{HBM}}} \;+\; T_{\mathrm{launch}} \;+\; \underbrace{\frac{2Vd}{F_{\mathrm{FP16}}}}_{\text{FLOPs, usually negligible}}
$$

At $V{=}151936, d{=}4096$: 1.245 GB streamed. At $B_{\mathrm{HBM}}{=}1.5$ TB/s sustained: **0.83 ms** per isolated escalated position. Batched over $b_e$ escalated positions the FP16 GEMM reads $W$ once and $b_e$ activations: $T \approx 1.245\mathrm{GB}/B_{\mathrm{HBM}} + 2Vd\,b_e/F$ — the weight-stream cost is *shared*, so per-token Tier-1(a) cost falls as $1/b_e$ until compute-bound. Tier-1(b) at $r{=}64$: streams $\approx$20 MB → **≈13 µs** + launch; per-token cost is effectively flat in $b_e$ (compute $2Vr$ per token dominates quickly). Tier-1(b) latency is therefore the production default where calibrated; (a) is the correctness-reference tier and the fallback.

**Tier-1 resolution semantics:** Tier-1 recomputes the margin on refined logits. If refined margin $\ge\tau_1$ (set from Tier-1's own $\varepsilon_z^{(T1)}$, §1.4), accept refined argmax. Else escalate to Tier-2. Expected Tier-1→Tier-2 fallthrough should be $\ll p_{\mathrm{esc}}$ (measure; §4 gate G4); if fallthrough is high, $\tau$ or $r$ is mis-calibrated — fix calibration, do not silently widen the BF16 path.

### 1.4 Calibration of $\tau$ (offline, once per checkpoint; no runtime tuning)

1. Run a calibration corpus (production mix, ≥ 512k tokens) through both quantized and FP16-reference models; record per-token $\varepsilon_z^{(t)} = |\tilde z_{\tilde e} - z_{\tilde e}|$ and $|\tilde z_{e^*}-z_{e^*}|$ (use the max of the two relevant errors), plus exact margins.
2. Set $\tau = \max_t \big(2\varepsilon_z^{(t)}\big)$ at the 99.9th percentile, **then** verify $\Pr[\tilde\Delta < \tau]$ on held-out data lands in $[0.03, 0.10]$. If the 99.9th-percentile $\tau$ escalates $>25\%$ of tokens, the quantization is too lossy for TubeGuard economics — that is a quantization-quality finding (§4 kill gate G5), not a $\tau$ knob to abuse by shrinking $\tau$ and voiding the §0 proof.
3. Same procedure for $\tau_1$ (Tier-1 residual error) and $\tau_{\mathrm{router}}$ (§2.3).
4. Ship $\{\tau, \tau_1\}$ in the checkpoint manifest next to the quantization config; log $p_{\mathrm{esc}}$, Tier-1 fallthrough, and Tier-2 rate as serving metrics with alerting at $p_{\mathrm{esc}} > 0.15$.

### 1.5 Tier-2 — Full-Step Speculative/Verifier Re-Eval (batched, amortized)

Tier-2 handles positions Tier-1 cannot resolve: the *entire step* is re-evaluated with the FP16/BF16 backbone. This is the expensive tier and the design obligation is: **never pay it per-token-per-stream in a way that breaks the latency budget.** Two sanctioned modes:

#### 1.5.1 Mode A — In-place batched verifier pass (single GPU, weights resident or streamed once per verifier batch)

Escalated positions across the batch accumulate (device-side flag scan, no host sync per token — the sampler kernel already emits `esc_flag[b]`; a tiny cub-style device scan every step costs <2 µs) into a verifier queue. When the queue is non-empty at a step boundary, run **one** batched FP16 forward over the $b_e \le b$ escalated positions' *full prefix context from the last verified token* — in practice, for decode, re-run the single step (backbone weights streamed once, $b_e$ activation rows): 

$$
T_{\mathrm{T2,batch}} \;=\; \frac{W_{\mathrm{FP16}}\ \text{bytes}}{B_{\mathrm{HBM}}} \;+\; \frac{2\,N_{\mathrm{param}}\,b_e}{F_{\mathrm{FP16}}}
\qquad\text{(weight-stream term shared across all } b_e\text{)}
$$

Roofline / amortization math (the load-bearing inequalities). Let a normal quantized decode step take $T_q \approx W_q/B_{\mathrm{HBM}}$ (decode is bandwidth-bound at small $b$; $W_q$ = quantized weight bytes read per step). Amortized overhead fraction:

$$
\mathrm{overhead} \;=\; \frac{p_{\mathrm{esc}}\; T_{\mathrm{T2,per-token}}^{\mathrm{amortized}}}{T_q}
\;=\; p_{\mathrm{esc}}\cdot\frac{W_{\mathrm{FP16}}/B_{\mathrm{HBM}}\;/\,\bar b_e \;+\; 2N/F}{W_q/B_{\mathrm{HBM}}}
\;\approx\; p_{\mathrm{esc}}\cdot\frac{W_{\mathrm{FP16}}}{W_q}\cdot\frac{1}{\bar b_e}
\quad\text{(bandwidth-bound regime)}
$$

with $\bar b_e$ = mean escalated positions per verifier batch. $W_{\mathrm{FP16}}/W_q \approx 2/0.5625 \approx 3.56$ for NVFP4 vs FP16. Worked cases ($p_{\mathrm{esc}}=0.075$ mid-target):

| Regime | $\bar b_e$ | Overhead $\approx p_{\mathrm{esc}}\cdot 3.56/\bar b_e$ | Verdict |
|---|---|---|---|
| Single-stream, isolated trigger | 1 | **26.7%** | ✗ violates budget — Mode A forbidden here; use Mode B or accept Tier-1-only |
| $b=8$ continuous batch | $\approx p_{\mathrm{esc}}b = 0.6$–$1.6$ per step, batched over a step | ~17–45% step-time spikes, mean lower | marginal — see latency note below |
| Offline throughput serving, $b \ge 64$, verifier batching window $w$ steps | $\bar b_e \approx p_{\mathrm{esc}}\,b\,w$ capped by queue | $<5\%$ once $\bar b_e \gtrsim 6$ | ✓ sanctioned Mode A regime |

Two honest consequences, stated plainly because the arithmetic demands it:

- **The $<5$–$10\%$ amortized overhead claim is conditional on batching, not automatic.** At $b=1$ a full FP16 re-eval costs $\approx 3.56\times$ one quantized step for that token; amortized at $p_{\mathrm{esc}}=0.075$ that is $\approx$27% mean latency overhead on that stream. Any design doc claiming otherwise at $b=1$ is wrong. Single-stream latency products must therefore rely on Tier-1 resolving ≥ ~95% of escalations (so Tier-2 rate $\le 0.4\%$ of tokens → $\approx 1.4\%$ overhead) and treat Tier-2 as a rare correctness backstop, or use Mode B.
- **Mean overhead ≠ tail latency.** A verifier batch inserted into the step stream adds $T_{\mathrm{T2,batch}}$ (multi-ms at 35B FP16: $70\ \mathrm{GB}/1.5\ \mathrm{TB/s} \approx 47$ ms weight-stream — unacceptable inline for interactive serving). Mode A is therefore for **throughput/offline serving and speculative-verify windows**, scheduled between steps, never inline in a latency-critical stream's step. Interactive streams use Tier-1 + Mode B.

#### 1.5.2 Mode B — Disaggregated verifier GPU (async, off the critical path)

Decode runs on the `sm_120` pool; a verifier GPU (second `sm_120` or datacenter card) holds the FP16 model. Escalated positions are shipped (hidden state at layer $L{-}m$ tap + token ids, $O(d)$ floats — KBs, over NVLink/PCIe/infiniband via the serving fabric) to the verifier, which runs FP16 forward for those positions **asynchronously** and returns refined logits. Cost analysis:

- Transfer: $(m \text{ boundary hidden } + \text{context pointers}) \approx$ few KB per position — PCIe Gen5 (64 GB/s) or NVLink (900 GB/s class) makes transfer noise vs. the 47 ms FP16 weight-stream-equivalent step; the verifier amortizes its own weight reads across its batch exactly as Mode A, with $\bar b_e$ now set by cross-stream aggregation (all decode GPUs feeding one verifier → large $\bar b_e$ natural).
- Latency: the escalated token's emission waits one verifier round-trip, but **other streams are unaffected**, and the escalated stream can speculatively continue with the Tier-1 token and reconcile (rollback KV by 1 position on verifier disagreement — standard speculative-decoding machinery, KV rollback cost $O(d\cdot L)$ copies, microseconds). This converts Tier-2 from a pipeline stall into a background throughput cost: verifier GPU utilization $\rho = p_{\mathrm{esc}}^{(T2)} \cdot b \cdot 2N / F$ must be provisioned $\le 0.7$; at $p^{(T2)}_{\mathrm{esc}} \le 0.004$ (Tier-1-resolves-95% case) a single verifier serves a large decode fleet.
- PCIe/HBM streaming amortization, explicitly: if the verifier must *stream* FP16 weights per batch (weights not resident — e.g. CPU-offloaded verifier), cost per batch is $W_{\mathrm{FP16}}/B_{\mathrm{PCIe}}$ and the batch must satisfy $\bar b_e \cdot (\text{value of verified tokens}) > W_{\mathrm{FP16}}/B_{\mathrm{PCIe}}$ — i.e. require $\bar b_e \ge 32$ before launching a streamed-weight verifier pass; below that, wait/coalesce or fall back to Tier-1 token acceptance with a logged tube-violation counter. **Resident-weight verifier (Mode B default) removes this term entirely**; streamed-weight Mode B is a fallback for VRAM-constrained fleets and must be gated on measured $\bar b_e$.

#### 1.5.3 Tier selection policy (normative)

```
margin >= tau                    -> fast path (majority)
margin <  tau, Tier-1 resolves   -> Tier-1 token            [expected >= 95% of escalations]
margin <  tau, Tier-1 fails:
    throughput serving           -> Mode A batched verify (windowed, >= 6 positions/batch)
    interactive / disaggregated  -> Mode B async verify + speculative continuation + KV rollback
    single-stream, no verifier   -> Tier-1 token + tube-violation metric (never inline FP16 step)
```

---

## 2. MoE Router High-Precision Guard & Router-`TubeGuard` (`Qwen4-35B-A3B`: 40 layers, $E=256$, $k=8$, $d=2048$)

### 2.1 Keep every gate matrix in FP16/BF16 — exact byte arithmetic

Each MoE layer $\ell$ has a router/gate matrix $W_g^{(\ell)} \in \mathbb{R}^{E \times d} = \mathbb{R}^{256 \times 2048}$.

$$
\text{per-layer FP16 bytes} = 256 \times 2048 \times 2\ \mathrm{B} = 1{,}048{,}576\ \mathrm{B} = 1.000\ \mathrm{MiB}
$$

$$
\text{all layers} = 40 \times 256 \times 2048 \times 2\ \mathrm{B} = 41{,}943{,}040\ \mathrm{B} = \mathbf{41.94\ MB}\ (40.00\ \mathrm{MiB})
$$

Relative cost: the full 35B model at NVFP4-class 0.5625 B/param is $\approx 19.7$ GB of weights; at BF16 it is 70 GB. Hence:

$$
\frac{41.94\ \mathrm{MB}}{19.7\ \mathrm{GB}} \approx 0.21\% \ \text{(vs NVFP4 weights)}, \qquad
\frac{41.94\ \mathrm{MB}}{70\ \mathrm{GB}} \approx 0.06\% \ \text{(vs BF16 weights)} \;\; \Rightarrow \;\; < 0.12\% \text{ of a BF16-resident accounting, } \approx 0.2\% \text{ worst-case}
$$

Either way: **rounding to "free" is honest** — the entire router fleet costs less VRAM than the KV cache of a single long-context sequence, and less than 0.25% under any denominator. There is no engineering justification for quantizing $W_g$.

Why this eliminates router-weight quantization cliffs completely (not approximately): the router decision is an arg-top-$k$ over $g = W_g h$. Quantizing $W_g$ injects error $\|\Delta W_g h\|$ directly into every gate logit, uniformly, on every token — and near the $k$-th boundary ($g_{(8)}$ vs $g_{(9)}$) that error flips expert selection discontinuously. Keeping $W_g$ in FP16/BF16 sets $\Delta W_g = 0$ (up to FP16 rounding, $\sim 2^{-11}$ relative, three orders below any FP4-induced term). The *only* remaining error source in $g$ is activation error in $h$ — which is exactly what Router-`TubeGuard` (§2.2) detects and patches. Router-weight quantization error is not reduced; it is **structurally absent**.

Additional free benefits of FP16 gates: (i) gate GEMV is tiny (§2.2.1) and reads from L2-resident territory across steps at small $b$; (ii) no dequant epilogue in the router kernel; (iii) router logits become directly comparable across quantization revisions of the expert weights (routing stability across checkpoints — operationally valuable for fleet upgrades).

### 2.2 Fused warp-level Router-`TubeGuard` inside `mlp.gate`

#### 2.2.1 Kernel placement and cost of the gate GEMV itself

The gate computation $g = W_g^{(\ell)} h$ per token per layer: $256 \times 2048 = 524{,}288$ MACs, 1 MiB streamed (FP16) — vs. the layer's expert compute at $k{=}8$: $8 \times$ (expert MLP) which is two to three orders larger. At decode $b{=}1$ the gate GEMV is bandwidth-trivial ($\approx$0.7 µs at 1.5 TB/s if HBM-resident, typically L2-hit); at $b$ large it is a small GEMM ($[b{\times}2048]\times[2048{\times}256]$). **Router-`TubeGuard` must be fused into this existing kernel** — a separate kernel launch per layer per step (40 launches/step) would cost more than the gate compute itself.

Layout: one warp per (token, layer) at decode, or a warp-tile of the GEMM at prefill/batch. $E=256$ experts → each lane owns 8 expert rows; split-$d$ accumulation: lane $\ell$ accumulates partial sums over $d/32 = 64$ hidden dims for its 8 rows → 8 partial sums/lane in registers. Warp reduction: butterfly over lanes for **8 independent sums simultaneously** — pack the 8 partials as a `float4`×2 register vector and shuffle each component (8 shuffles per butterfly stage × 5 stages = 40 `SHFL`), or transpose via shared memory (256 floats = 1 KB/lane-tile; shared is simpler and the gate kernel is not occupancy-starved — but register shuffle keeps it launch-fusable with zero shared carve-out changes; **prefer shuffles**, shared only if SASS (§4) shows shuffle-port stalls).

#### 2.2.2 Top-9 detection in registers

After the warp reduction each lane holds its 8 gate logits. Merge to warp top-9 with the §1.2 butterfly generalized to top-9 (merge two sorted-9 lists keeping top-9; 5 stages; $\le$ 9 compares per stage — or cheaper: two-phase — warp top-9-of-8-per-lane via 5-stage tree merge of Top-9 structs). The values needed by the guard are only $g_{(8)}$ and $g_{(9)}$ (the $k$-th and $(k{+}1)$-th largest, $k=8$), the expert ids $\mathrm{id}_{(8)}, \mathrm{id}_{(9)}$, and the full top-8 id set for dispatch. Computing top-9 vs top-8 costs one extra merge slot — negligible, and it is what makes hedging (§2.4b) possible without a recompute.

```cuda
// inside mlp.gate kernel, warp per token; g[8] per lane after hidden-reduction
TopK<9> t = warp_topk9(g);                 // 5-stage butterfly, registers only
DeltaRouter = t.v[7] - t.v[8];             // g_(8) - g_(9), 0-based: v[7], v[8]
boundary    = (DeltaRouter < tau_router);  // warp-uniform after butterfly (all lanes agree)
```

`boundary` is warp-uniform by construction (xor-butterfly leaves identical TopK in every lane), so the branch below is uniform — no divergence penalty, no ballot needed. (If a future layout uses segmented warps, replace uniformity with `__ballot_sync` — noted so nobody "optimizes" the butterfly into a lane-0 reduction and silently breaks this.)

#### 2.2.3 The guard predicate and $\tau_{\mathrm{router}}$

When activations $h$ are themselves quantized (FP4/INT4 activation path) or carry upstream noise (quantized previous layers), gate logits computed from $\tilde h$ differ from exact by $\Delta g = W_g(\tilde h - h)$, bounded by $\|\Delta g\|_\infty \le \|W_g\|_{2\to\infty}\,\|\tilde h - h\|_2$. Route flip between experts (8) and (9) is possible iff $g_{(8)} - g_{(9)} < 2\|\Delta g\|_\infty$. Calibrate $\tau_{\mathrm{router}} = 2\hat\varepsilon_g$ at the 99.9th percentile on the production mix exactly as §1.4 (record $\varepsilon_g^{(t)} = |g_{(8)}^{\mathrm{quant}} \text{-relevant error}|$ per token), then verify boundary rate $<5\%$. Same honesty clause as §1.4: if the calibrated $\tau_{\mathrm{router}}$ flags $\gg$5%, the activation quantization is too lossy upstream — fix activations, don't shrink $\tau_{\mathrm{router}}$.

Note the asymmetry vs §1: a router flip is a **discontinuous $O(1)$ shock** — swapping one of 8 experts replaces $1/8$ of the MoE branch output with a *different function*, not a small perturbation. This is why the router guard exists even though $W_g$ is FP16-exact: weight precision removed one error term; activation error remains, and its consequence is discrete.

#### 2.2.4 Response (a): FP32 gate re-compute with un-quantized residual stream

For boundary tokens, recompute $g = W_g^{FP32} h_{\mathrm{resid}}$ where $h_{\mathrm{resid}}$ is the FP16/BF16 residual-stream activation *before* activation quantization (tapped at the norm output — one $d$-vector read, already in L2). $W_g$ in FP32 transiently: compute the FP32 gate on-the-fly by upconverting FP16 $W_g$ tiles in registers (cast-on-load, $W_g$ stays FP16 in HBM — zero extra VRAM) and accumulating in FP32 (the normal path already accumulates FP32; the difference is only that $h$ is now un-quantized). Cost per boundary token: one extra $256\times2048$ GEMV ≈ 1 MiB read + 0.5M FMA ≈ **<1 µs**, executed only for flagged tokens, warp-uniform branch. Recompute margin; if still $< \tau_{\mathrm{router}}^{(FP32)}$ (residual FP16-rounding-level threshold, $\approx$0), fall through to (b) — this should be rare and usually means a true tie, where either expert is defensible.

#### 2.2.5 Response (b): 9th-expert soft hedging (top-$(k{+}1)$)

Instead of choosing, dispatch the borderline 9th expert as well and blend: weights renormalized over top-9 with the 9th expert's gate prob included (or a fixed hedge weight $w_9 = \sigma(-\Delta_{\mathrm{router}}/T_h)\cdot g_{(9)}^{\mathrm{norm}}$). This converts the discontinuous selection into a continuous one: as $\Delta_{\mathrm{router}} \to 0$ the output interpolates between the two candidate routings instead of jumping. §2.4 prices it.

### 2.3 Exact amortized cost of hedging

Hedging adds **one** expert evaluation to a $k=8$ dispatch, only on boundary tokens:

$$
\text{extra expert FLOPs on a boundary token} = \frac{1}{8} = 12.5\%
\qquad\Longrightarrow\qquad
\text{amortized} = 0.125 \times p_{\mathrm{boundary}} \;\xrightarrow{p_{\mathrm{boundary}}<5\%}\; <\,12.5\% \times 5\% = \mathbf{0.625\%}
$$

of total expert FLOPs — and expert FLOPs are themselves only the MoE branch fraction of layer FLOPs, so end-to-end overhead is well under 0.625%. VRAM cost of hedging: zero (expert 9 is already resident; only its activation buffer +1 slot). Latency: the 9th expert rides the existing grouped-GEMM dispatch as one extra row — at batch, grouped GEMM marginal cost of +1 row on $<5\%$ of tokens is sub-launch-overhead; at decode $b$ small, it is one extra expert GEMV (bandwidth: one expert's weights, $\approx$ 3×256×2048×0.5625 B ≈ 0.9 MB at NVFP4 → <1 µs) on <5% of tokens. **Default production response is (b) hedging; (a) is the diagnostic/reference path** (use (a) in eval harnesses to measure what hedging avoids; use (b) in serving because it is cheaper than a re-compute + re-dispatch and numerically smoother).

### 2.4 Interaction rules (normative)

1. $W_g$ FP16 always; no quantization config may target gate matrices. CI check: checkpoint manifest asserts gate dtype ∈ {FP16, BF16} for all 40 layers.
2. Guard fused in `mlp.gate`; separate guard kernel is a review-blocking defect (§2.2.1 launch math).
3. Hedging weight policy (renorm-over-9 vs fixed hedge) is a model-quality hyperparameter validated offline (§4 G6); the *mechanism* (compute top-9, test $g_{(8)}-g_{(9)}$, dispatch 9th on boundary) is fixed by this spec.
4. Log per-layer boundary rate; a layer exceeding 10% at calibrated $\tau_{\mathrm{router}}$ indicates upstream activation-quantization damage concentrated at that layer — alert, don't widen hedging silently.
5. Router-`TubeGuard` composes with §1 TubeGuard independently: §1 guards the *output* argmax, §2 guards *internal* discrete routing. Neither substitutes for the other.

---

## 3. Blackwell `sm_120` Fused Mean-Centered `FWHT-16` + `NVFP4` Kernel Specification

### 3.1 What is being fused, and why mean-centering is not optional garnish

NVFP4 quantizes blocks of 16 values to E2M1 (4-bit, values $\{0,\pm0.5,\pm1,\pm1.5,\pm2,\pm3,\pm4,\pm6\}$) with one shared E4M3 micro-scale per block (plus a per-tensor/global FP32 scale in the NVFP4 recipe). A Hadamard rotation ($H_{16}/\sqrt{16}$) spreads outliers across the block before quantization, shrinking the block amax that the scale must cover. **Mean-centering** subtracts the block mean $\bar x = \frac1{16}\sum_i x_i$ before the rotation. Two consequences, both load-bearing:

1. The DC coefficient of the rotated block is $\sum_i (x_i-\bar x) = 0$ exactly. Without centering, the DC coefficient is $16\bar x$ — typically the largest-magnitude coefficient in the block — and it single-handedly inflates `amax`, hence the E4M3 scale $s$, hence the quantization step for *every other coefficient*. Centering removes the outlier that the rotation itself creates. (Un-centered FWHT+NVFP4 is benchmark (c) in §4 precisely so this claim is measured, not believed.)
2. The stored DC slot becomes exactly zero and is **not stored as data at all** — it is reconstructed from the separately-stored mean (§3.4). The quantized payload is 15 non-trivial coefficients in 16 nibble slots (slot 0 written as nibble 0 for layout regularity; §4 counts it honestly in bytes).

Normalization convention (fixed, do not improvise): use the *unnormalized* Hadamard sum per butterfly stage, then multiply by $1/4$ once at the end fused into the scale computation: $y = \tfrac14 H_{16}(x-\bar x\mathbf 1)$. Since $s = \mathrm{amax}(y)/6$ absorbs any positive global factor, normalization choice does not change quantized values — but it must be pinned so kernel (c)/(d) comparisons in §4 and checkpoint scales agree bit-for-bit.

### 3.2 Warp/lane layout (exact)

One **half-warp** (16 lanes) owns one block-16. A 32-thread warp processes **two independent blocks** (lanes 0–15 = block A, lanes 16–31 = block B) so that every butterfly shuffle uses the full-warp mask `0xffffffff` with `__shfl_xor_sync` — full-warp participation is required for `0xffffffff` masks; a lone half-warp kernel must use segment masks (`0x0000ffff` / `0xffff0000` with lane remapping) and is **not** the production layout. Production: warp = 2 blocks, never divergent. Lane $\ell \in [0,16)$ of a half-warp holds exactly one element $x_\ell$ in one FP32 register (`val`), loaded as FP16/BF16→FP32 upconvert on load (inputs are stored FP16/BF16; compute FP32 — `amax`, mean, and butterflies in FP32, packing via the FP32 E2M1 convert §3.3; do **not** run butterflies in FP16: butterfly adds can cancel, and FP16 butterfly error is an unbudgeted second quantization).

Register budget per lane for the fused kernel: `val` (1), `mean` broadcast materializes via shuffle into `val`'s partner register (1), butterfly partner (1, via shuffle return), `amax` (1), scale `s` (1), packed output `uint32`×2 (E2Mx2 packs pairs — §3.3) plus addressing. Total **≤ 16 registers** for the quantize body excluding addressing/loop state — the kernel must compile ≤ 32 registers/thread to sustain the occupancy assumed in §4 roofline (~100% theoretical occupancy at 32 threads/block-tile granularity; in the real GEMM/GEMV epilogue this quantizer is fused into the producer warp, so register pressure is charged against the host kernel's budget — see §3.6).

### 3.3 The fused single-pass procedure (per half-warp)

Exact forms used below: block mean $\bar{x} = \frac{1}{16}\sum x_i$; FWHT xor-shuffle masks mask ∈ {1, 2, 4, 8} via `__shfl_xor_sync(0xffffffff, val, mask)`; E4M3 micro-scale $s = \mathrm{amax}/6.0\mathrm{f}$ (code: `s = amax * 0.25f / 6.0f` after the §3.1 normalization fold).

```cuda
// val = x[lane] as float (FP16/BF16 load + upconvert). lane in [0,16) within half-warp;
// warp processes two blocks: lane32 = block*16 + lane; use __shfl_xor_sync(0xffffffff,...)
// with masks {1,2,4,8} — xor masks <16 never cross the half-warp boundary. 

// --- Stage M: exact block mean, 4 xor-butterflies (log2(16)=4) ---
float mean = val;
#pragma unroll
for (int mask = 1; mask < 16; mask <<= 1)
    mean += __shfl_xor_sync(0xffffffffu, mean, mask);
mean *= (1.0f/16.0f);                      // exact: /16 is a power of two (barrier-free, no rounding beyond the adds)
float c = mean - val;                      // centered value  (x_i - xbar)

// --- Stage H: 4-stage H16 butterfly on c, masks {1,2,4,8} ---
// Lane with bit `mask`=0 emits a+b; lane with bit=1 emits a-b (a = own value).
// Unconditional `c = a + b` is the classic FWHT-shuffle bug: both partners would
// emit the sum and the transform silently collapses. §4 golden vectors catch it.
#pragma unroll
for (int mask = 1; mask < 16; mask <<= 1) {
    float p = __shfl_xor_sync(0xffffffffu, c, mask);
    c = ((lane & mask) == 0) ? (c + p) : (c - p);
}
```

```cuda
// --- Stage S: amax across the 16 lanes, 4 xor-butterflies with fmaxf ---
float amax = fabsf(c);
#pragma unroll
for (int mask = 1; mask < 16; mask <<= 1)
    amax = fmaxf(amax, __shfl_xor_sync(0xffffffffu, amax, mask));
// c now scaled: y_i = c_i * 0.25  (1/sqrt(16)); fold 0.25 into scale:
float y = c * 0.25f;
float s = amax * 0.25f / 6.0f;             // E4M3 target scale (before E4M3 rounding, §3.3.1)
s = fmaxf(s, FLT_MIN_NORMAL);              // all-zero block: s=0 -> guard, store codes=0, scale code 0
float inv_s = 1.0f / s;                    // one reciprocal per half-warp (all lanes recompute identically;
                                           // predicated/cheap — do NOT add a broadcast shuffle for this)
```

#### 3.3.1 E4M3 scale derivation (exact)

1. Raw scale $s_{raw} = \mathrm{amax}(y)/6$ (6 = max E2M1 magnitude, so $\max_i |y_i/s_{raw}| = 6$ maps exactly onto the largest E2M1 code).
2. Round $s_{raw}$ **to nearest representable E4M3** (1 sign bit unused/0, 4 exponent bits bias 7, 3 mantissa bits; subnormal step $2^{-9}$ for exponent field 0 with bias 7 ⇒ smallest normal $2^{-6}$, values $k\cdot2^{-9}, k{=}1..7$ subnormal) — via `cvt.rn.satfinite.e4m3x2.f32` pair-convert or scalar `cvt.rn.satfinite.e4m3.f32` on `sm_120` (§3.5 requires SASS proof of the native instruction, §4.5). Rounding direction matters: round-to-nearest can round *down*, making $|y_i/s| > 6$ for the amax element — the saturating E2M1 convert (`satfinite`) clamps it to 6, introducing ≤1 ulp-of-scale error on one element. Acceptable and standard (NVFP4 recipe does this); do **not** round scale up to avoid saturation — that wastes a full E4M3 step of range on every block.
3. Store the E4M3 byte. Dequantization at GEMM time: $\hat y_i = \mathrm{E2M1}^{-1}(\mathrm{code}_i)\times \mathrm{FP32}(\mathrm{E4M3}^{-1}(\mathrm{byte}))\times s_{\mathrm{global}}$.

Edge cases (all must be unit-tested, §4.2): all-zero block ($s{=}0$, codes 0, scale byte 0); single non-zero (mean-centering spreads it: $x{-}\bar x$ has 15 entries at $-x/16$ and one at $15x/16$ — amax after rotation is $15|x|/16\cdot\frac14\cdot$… handled by the general path, no special case); constant block ($x_i = c\ \forall i$ → centered block ≡ 0 → codes 0, mean $=c$ carried entirely by §3.4 DC path — this is the *best* case and the reason centering exists); FP16 inf/NaN inputs are a precondition violation upstream (assert/clamp at load in debug builds; production trusts the norm kernels).

#### 3.3.2 Packing 16 E2M1 nibbles

`sm_120` PTX (8.7+) provides the packed convert `cvt.rn.satfinite.e2m1x2.f32` (two FP32 → one `.b16` holding two E2M1 codes in low/high nibbles) and the `e2m1x4` variant where available. Per half-warp: lane $\ell$ converts its pair $(y_\ell / s,\ y_{\ell\oplus ?}...)$ — careful: packing must gather *neighboring lanes'* scaled values. Standard solution: lane $\ell$ (even) shuffles partner value for odd lane $\ell{+}1$ (one `__shfl_sync` gather per pair, 8 gathers per half-warp serialized as 1 per lane), then:

```cuda
// scaled values: v_even = y[2j]*inv_s (own), v_odd = shuffle(v, 2j+1) from lane 2j
unsigned packed16;
asm volatile("cvt.rn.satfinite.e2m1x2.f32 %0, %1, %2;"
             : "=h"(packed16) : "f"(v_even), "f"(v_odd));
// -> .b16 in low 16 bits: bits[3:0]=code(2j), bits[7:4]=code(2j+1)  (verify nibble order vs PTX ISA / SASS dump, §4.5)
// 8 lanes (even) hold 8 x .b16 = 16 nibbles = 8 bytes per block.
// Store: st.global.b64 from a lane pair, or st.shared then vectorized global store in the epilogue tile.
```

Fallback if `e2m1x2` SASS is absent on the shipping driver (§4.5 gate): scalar sequence `cvt.rn.satfinite.e2m1.f32` ×2 + `PRMT` pack — slower, and its presence is a *finding* (driver/arch mismatch), not a silent path. Nibble order, saturation behavior at exactly 6.0, and NaN handling must be pinned by golden vectors against a CPU reference implementing the PTX-spec semantics (§4.2).

### 3.4 The DC mean $\bar x$: exact bit-cost accounting — two sanctioned options

Mean-centering removes $\bar x$ from the rotating block; the information must live somewhere or be provably unnecessary. There are exactly two sanctioned designs. **Choose per tensor role (weights vs activations), never mix within a tensor.**

**Option A — Static weights: store the mean, pay +1.0 bpw.**
Store $\bar x$ per block-16 as one FP16 scalar: 16 bits / 16 elements = **+1.0 bit per weight**. Weight bytes per block go from $16\times0.5\ \mathrm{B\ (E2M1)} + 1\ \mathrm{B\ (E4M3)} = 9$ B to $9 + 2 = 11$ B — i.e. NVFP4's 4.5 bpw becomes **5.5 bpw** for mean-centered-FWHT weights (global scale amortized separately, unchanged). At GEMM/GEMV time the reconstruction is exact and cheap:

$$
\sum_{j=0}^{15} w_j a_j \;=\; \underbrace{\sum_j \hat y_j\,\tilde a_j}_{\text{quantized path}} \;+\; \bar w \cdot \underbrace{\sum_{j=0}^{15} a_j}_{\text{activation block sum}}
$$

where $\bar w\cdot\sum_j a_j$ is **one FP16×FP32 FMA per block** ("fused into an FP16/BF16 channel/block residual dot product"), using the activation block-sum which the activation-side quantizer (§3.6) computes anyway when it centers activations (its own block mean $\bar a = (\sum a_j)/16$ is in registers). Inverse rotation folds in: with $w = \bar w\mathbf1 + \tfrac14 H_{16}^{\top}\hat y$ and $H$ orthogonal-symmetric ($H^{-1}=H/16$ in unnormalized convention — track the $\tfrac14$ consistently per §3.1), the dense path is a standard NVFP4 GEMM on $\hat y$ against the correspondingly rotated activations $\tilde a = \tfrac14 H_{16} a$ (activation rotation is Option-A/B-independent, §3.6), plus the rank-1-per-block DC correction. **When to choose A:** weight tensors, where the mean is static, stored once, read once per GEMV — +1 bpw buys the centering win permanently. For `SiliGoedel-V3.2` at 2.125 bpw nominal this accounting must be re-derived per tensor class (the 2.125 bpw figure is a whole-model average over mixed tensors; gate matrices are FP16 per §2 and excluded; `lm_head` handling per §1.3).

**Option B — Dynamic activations: ZERO extra weight bytes.**
When FWHT+NVFP4 is applied **on the fly to activations** (activation quantization in the GEMM producer), the block mean $\bar a$ is computed in registers during the activation's own quantize pass (§3.3 stages M/H/S run on activation values already in registers) and consumed *in the same kernel*: the DC term needs no storage because $\bar a$ never leaves the SM. Weight side stores plain NVFP4 (no FWHT-mean column, no +1 bpw): the identity $\langle w, a\rangle = \langle H w, H a\rangle$ (orthogonality) means the weight tensor is pre-rotated offline *without* centering (offline rotation is free — computed once at quantize time on CPU/GPU farm, §3.6), while the activation is centered+rotated online; centering the activation changes $\langle Hw, Ha\rangle$ to $\langle Hw, H(a-\bar a\mathbf1)\rangle = \langle Hw, Ha\rangle - \bar a\langle Hw, H\mathbf1\rangle = \langle Hw,Ha\rangle - 16\bar a\,\bar w_{DC}$ where $\bar w_{DC}$ is the mean of the *rotated* weight block's DC coefficient — recoverable because $\langle Hw, H\mathbf1\rangle = \langle w,\mathbf1\rangle = 16\bar w$… the point for engineering purposes: **the correction term is computable from quantities already in registers on both sides with no per-block stored scalar**, provided the weight-side DC coefficient $\langle w,\mathbf1\rangle$ per block is either (i) folded into the weight's global/per-channel scale at offline quantize time, or (ii) carried as the single FP32 global-scale-style correction per output channel (not per block — $d$ scalars total, not $d/16$). Implementation must pick (i) or (ii) in the checkpoint format spec and pin it in §4 golden vectors; hand-waving "folded into the scale" without naming which is a review-blocking ambiguity. **When to choose B:** activation quantization paths (the common SiliQuant serving case) — zero weight-byte overhead, mean computed free in registers. **When B is unavailable:** any path where activations arrive pre-quantized from a different kernel that did not center (then DC info is already destroyed — use Option A weights + matching centered-activation quantizer, or accept un-centered error measured as §4 kernel (c)).

Summary accounting:

| | Extra stored bytes / block-16 | bpw delta | Where paid |
|---|---|---|---|
| Un-centered NVFP4 (baseline) | 9 B (8 B codes + 1 B E4M3) | 4.5 bpw | — |
| Option A (weights, stored mean) | +2 B (FP16 $\bar x$) → 11 B | **+1.0 bpw → 5.5 bpw** | checkpoint/HBM, per GEMV read |
| Option B (activations, on-the-fly) | **+0 B** | **0** | registers only; correction folded per §3.4B(i)/(ii) |

### 3.5 `sm_120` vs `sm_100` — do not conflate

| | `sm_100` (datacenter Blackwell, B200-class) | `sm_120` (consumer/workstation Blackwell: RTX 5090, RTX PRO 6000) |
|---|---|---|
| Tensor-core MMA path | **UMMA via `tcgen05.mma`** — warpgroup-wide (128-thread) async MMA, operands from shared memory via TENSORMAP descriptors, accumulators in TMEM | **`mma.sync.aligned` warp-level** (Volta-style sync semantics, Blackwell-extended shapes/dtypes); block-scaled variants `mma.sync.aligned.m16n8k32.row.col.f32.e4m3.e4m3.f32` + block-scale form with per-block E4M3 scales supplied in registers (`block_scale` qualifier / `.scale` operands per PTX ISA for `sm_120`) |
| Accumulator home | TMEM (tensor memory) | Register file |
| Operand delivery | Shared-memory matrices + TENSORMAP, async `tcgen05` pipeline | Registers/shared via `ldmatrix`-style loads, sync warp execution |
| FP4 convert | `cvt…e2m1x2/x4` (PTX 8.7+) | Same PTX converts available on `sm_120` — **verify SASS emission per driver** (§4.5); presence in PTX ≠ native SASS on every `sm_120` SKU/driver pair |
| Kernel design consequence | Warpgroup kernels, TMA pipelines, TMEM allocation | Warp kernels, register blocking; **the §3.3 half-warp layout targets `sm_120` register operands directly** — a `tcgen05` design cannot be ported by recompilation |

Normative: all kernels in this spec target `mma.sync.aligned.…block_scale` on `sm_120`. Any reference to `tcgen05`/UMMA/TMEM in a `sm_120` deliverable is a defect. Conversely, `sm_100` ports must re-derive §3.3 around TENSORMAP shared-memory block layout (block-16s become shared-memory tiles; the shuffle stages become shared-memory passes or are eliminated by pre-rotating offline — a different kernel, out of scope here). CUTLASS/cuBLAS FP4-path availability differs by arch exactly here; §4 pins the exact library version on the Brev image instead of assuming.

Software-fallback trap (both archs): a kernel written with FP32 arithmetic + PTX `cvt` will *run* on `sm_120` even if the driver lacks native FP4 pipe support, by emulating converts in FP32 FMA sequences at a fraction of tensor throughput. **"It ran and produced correct codes" is not evidence of native FP4.** §4.5's SASS audit (`QSPC`/`F2FP`/`HMMA`/`OMMA` counts) is the only accepted evidence.

### 3.6 Fused integration points

1. **Activation-side (Option B, serving default):** the GEMM/GEMV producer warp that loads activations runs §3.3 (stages M/H/S + pack) in-register and writes E2M1+E4M3 tiles directly into the consumer's operand fragments/shared tile — no extra global round-trip for quantized activations. Mean $\bar a$ from stage M is consumed by the §3.4B correction in the epilogue. This fusion is what makes the §4 kill gate (≤8% over naive) achievable: an unfused FWHT pass (extra kernel, extra HBM stream) cannot pass it and must not be shipped as "the fused kernel."
2. **Weight-side (Option A, offline quantize):** weights are centered+rotated+quantized *offline* (quantization farm, batch job, any arch — correctness only, no latency requirement), producing E2M1 codes + E4M3 scales + FP16 means. No runtime weight transform.
3. **GEMV decode special case:** at $b$ small, decode GEMV is bandwidth-bound on weight reads; activation quantization cost is $O(d)$ per token vs $O(Vd)$/$O(Nd)$ weight streaming — §3.3's ~30 shuffle/FMA ops per 16 activations are <0.1% of step FLOPs and hidden under weight-stream latency. The §4 harness therefore benchmarks both GEMM (prefill/large-$b$) and GEMV (decode) shapes; a kernel that passes only one shape has not passed.
4. **Register budget guard:** §3.3 quantizer fused into a producer warp adds its ≤16 registers (§3.2) to the host kernel. Gate: host kernel register count ≤ 255 with occupancy ≥ 50% at target tile, verified via `--ptxas-options=-v` output archived in §4 evidence. Spilling quantizer state to local memory voids the fusion benefit and fails §4 G2.

---

## 4. Ready-to-Run Brev `sm_120` `ncu` / SASS Benchmark Harness Blueprint (≤ $14.18 Pool)

### 4.1 Pool discipline and instance pinning

- Hard budget **$14.18 total**. Pre-flight: `brev` account/credits check, then provision **one** `sm_120` instance (RTX 5090 or RTX PRO 6000 Blackwell per Brev catalog at provision time; record exact SKU — §3.5 SASS evidence is SKU+driver specific). Budget the session: provisioning + image setup ≤ 15 min, benchmark runs ≤ 45 min wall-clock, teardown immediately after evidence capture. At typical Brev `sm_120` hourly rates this fits inside $14.18 with margin for one re-run; **do not** provision a second GPU for "parallel" runs — serialize kernels on the one device (also removes cross-GPU clock variance).
- Pin and record *before* any timed run: `nvidia-smi` (driver, SKU, memory clocks, persistence mode), CUDA toolkit version (must be ≥ 12.8 for `sm_120`; PTX ISA ≥ 8.7 for `cvt…e2m1x2`), Nsight Compute version, CUTLASS/cuBLAS versions if used, GPU clocks locked (`nvidia-smi -lgc <max>,<max>` where permitted; if the Brev image forbids clock locking, record `nvidia-smi -q -d CLOCK` before/after every suite and flag thermal drift — see §4.4). An unpinned driver invalidates §4.5 SASS comparisons against other sessions.
- Teardown is part of the harness (`brev` delete in the same script, guarded by `trap`), because a forgotten instance burns the pool silently. Evidence artifacts (`.ncu-rep`, SASS dumps, JSON metrics, harness logs) are pulled to local disk / committed to the experiment directory **before** teardown.

### 4.2 Harness layout and correctness gates (run before any timing)

```
bench/
  kernels/
    k_a_bf16_gemm.cu        # (a) BF16 GEMM/GEMV baseline (cuBLAS or CUTLASS sm120)
    k_b_nvfp4_naive.cu      # (b) naive block-16 NVFP4: cvt.rn.satfinite.e2m1x2 + E4M3 scale, no FWHT
    k_c_fwht_nvfp4.cu       # (c) un-centered FWHT-16 + NVFP4 (§3.3 minus Stage M)
    k_d_mc_fwht_nvfp4.cu    # (d) mean-centered FWHT-16 + NVFP4 fused (§3.3 complete)
    tubeguard_lmhead.cu     # §1.2 top-2 margin GEMV (variant of (b) epilogue)
    router_guard.cu         # §2.2 gate+top9+hedge-flag kernel
  ref/
    cpu_ref.py              # independent CPU golden: FP32 mean/H16/amax/E4M3-round/E2M1 per PTX spec
  run_bench.sh              # build -arch=sm_120, correctness, timing, ncu, sass audit, teardown hook
  results/                  # JSON + .ncu-rep + *_sass.txt per kernel, archived (§4.1)
```

Correctness (blocking — timing a wrong kernel measures nothing):

1. **Golden-vector unit test** per kernel (b/c/d): impulse $e_0$, constant vector, single-outlier ($100\times$ median), alternating $\pm$, all-zero, and random Gaussian/Student-$t$ blocks. Compare codes+scales+means bit-exactly against `cpu_ref.py` (E4M3 round-to-nearest-even per PTX; note `cvt.rn` = round-to-nearest-even). This test is what catches the §3.3 butterfly-sign bug and nibble-order flips.
2. **Round-trip error:** dequantize(X) vs X per kernel; report block-relative RMSE and amax-reconstruction error. Expected ordering (verify, don't assume): (d) ≤ (c) < (b) on outlier-heavy data; on clean Gaussian data differences shrink — the *production* claim for (d) rests on outlier/activation data, so include a real activation capture (from `SiliGoedel-V3.2` / `Qwen4-35B-A3B` forward pass) as a test input, not only synthetic distributions.
3. Tag the §3.3.2 nibble order and §3.4B(i)/(ii) choice as **resolved-by-test** from this step; amend kernel comments with the observed order.

### 4.3 Exact kernel matrix

All four kernels benchmarked at **both** shapes (a kernel passing one shape only has not passed — §3.6.3):

| ID | Kernel | Shapes | Purpose |
|---|---|---|---|
| (a) | Raw BF16 GEMM/GEMV baseline | GEMM $4096{\times}4096{\times}4096$, $8192{\times}2048{\times}8192$; GEMV $V{\times}d$ ($151936{\times}4096$), $35\mathrm{B}$-class layer shards | Roofline ceiling (§4.4); Tier cost denominators (§1) |
| (b) | Naive block-16 NVFP4 (`cvt.rn.satfinite.e2m1x2.f32` + E4M3 block scale, no rotation) | same | The ≤8% kill-gate denominator (§4.6 G2) |
| (c) | Un-centered FWHT-16 + NVFP4 | same | Isolates centering gain: (d) vs (c) quality + latency |
| (d) | Mean-Centered FWHT-16 + NVFP4, **fused single-pass warp kernel (§3.3)** | same | Ship candidate |

Plus two guard-overhead probes (not in the a–d latency comparison): `tubeguard_lmhead.cu` vs same GEMV without top-2 epilogue (§1.2 cost), and `router_guard.cu` boundary-path cost at $p_{\mathrm{boundary}}\in\{0, 0.05\}$ (§2). Each probe reported as delta over its own unguarded twin — never over a different kernel.

Method per shape: ≥ 25 timed iterations after ≥ 10 warmup, CUDA-event timing around the kernel only (events bracketing the launch in-stream, `cudaEventRecord`/`cudaEventSynchronize` outside the timed region), median + p5/p95 reported, `ncu` runs separated from timing runs (profiling perturbs clocks/occupancy — never mix the two numbers). Cold-cache variant: flush L2 (write a ≥ L2-size dummy buffer) between iterations for GEMV shapes, because decode in production streams weights that do not fit L2; report cold numbers as the §1/§4.4 inputs and warm numbers as secondary.

### 4.4 `ncu` metrics (exact names) and roofline

Per kernel per shape, one `ncu` invocation with `--set full` is too slow for the budget; use the targeted metric list below (`ncu --metrics <list> --kernel-name regex:<k> --launch-skip N --launch-count 1`):

| Metric | Question it answers |
|---|---|
| `sm__throughput.avg.pct_of_peak_sustained_elapsed` | SM pipe utilization over elapsed kernel time — are we compute-starved or latency-starved? |
| `dram__throughput.avg.pct_of_peak_sustained_elapsed` | HBM utilization — GEMV/decode should approach roofline here; GEMM should not need to |
| `smsp__warp_issue_stalled_wait_per_warp_active.pct` | Warp issue stalls on scoreboard wait — the §3.3 shuffle-heavy (d) kernel's prime suspect; a spike here vs (b) predicts G2 failure before latency confirms it |
| `smsp__inst_executed_pipe_tensor.avg.pct_of_peak_sustained_active` | Tensor-pipe active fraction — proves FP4 MMA actually engages the tensor pipe (complement of §4.5 SASS audit; high value here + no `OMMA`/`HMMA` in SASS = profiler/kernel-name mismatch, investigate) |
| `gpu__time_duration.sum` (ns) | Kernel duration cross-check vs CUDA-event timing (≥5% disagreement = methodology bug, stop and fix) |
| `sm__warps_active.avg.pct_of_peak_sustained_active`, `launch__registers_per_thread`, `launch__occupancy_limit_registers` | Occupancy/register pressure — §3.6.4 gate evidence |
| `dram__bytes_read.sum`, `dram__bytes_write.sum` | Actual HBM traffic per kernel — source of truth for roofline bytes (not the formula's bytes) |

**Roofline arithmetic intensity**, reported per kernel-shape:

$$
\mathrm{AI} = \frac{\mathrm{FLOPs}}{\mathrm{dram\ bytes\ (measured)}} \ \mathrm{FLOP/B}, \qquad
\text{ridge point} = \frac{F_{\mathrm{peak}}}{B_{\mathrm{HBM}}^{\mathrm{measured}}}
$$

with $F_{\mathrm{peak}}$ from the tensor-pipe metric×duration back-computation or SKU spec for `sm_120` FP4 tensor (record which), and $B_{\mathrm{HBM}}^{\mathrm{measured}}$ from kernel (a) GEMV at plateau (`dram__throughput… × elapsed` — the *achieved* bandwidth, never nameplate). Classification rule: GEMV shapes must sit within 15% of the bandwidth roofline ($t \approx \mathrm{bytes}/B_{\mathrm{HBM}}^{\mathrm{meas}}$) or the kernel is latency/occupancy-bound and (d)-vs-(b) deltas on that shape are not yet meaningful. GEMM shapes classify against the compute roofline analogously. Every §1 formula input ($B_{\mathrm{HBM}}$, $T_q$, Tier-1/Tier-2 times) is taken from these measured cells, with the cell coordinates recorded — §1 numbers in this document are planning estimates until §4 replaces them (state this in the experiment report; do not carry nameplate numbers into a production decision).

Clock discipline: lock clocks if permitted (§4.1); otherwise capture `nvidia-smi -q -d CLOCK` before/after each suite, discard suites with >2% SM-clock drift between (b) and (d) runs, and interleave (b)/(c)/(d) order (b,c,d,d,c,b) so thermal drift cannot masquerade as a kernel effect.

### 4.5 SASS audit — proving native FP4 (falsifiable, per kernel)

Tool form: `cuobjdump --sass` (implemented as `cuobjdump --dump-sass <cubin>`). Router byte identity, for the record: $40 \times 256 \times 2048 \times 2\ \mathrm{B} = 41.94$ MB; hedging fraction $1/8 = 12.5\%$ per boundary token, $12.5\% \times 5\% = 0.625\%$ amortized; output margin $\tilde\Delta_{\mathrm{logit}} = z_{(1)} - z_{(2)}$.

```bash
cuobjdump --dump-sass bench/kernels/k_d_mc_fwht_nvfp4.so > results/k_d.sass.txt   # per kernel
grep -cE 'QSPC|F2FP|HMMA|OMMA' results/k_d.sass.txt
grep -E 'QSPC|F2FP|HMMA|OMMA' results/k_d.sass.txt | sort | uniq -c | sort -rn
nvdisasm -c k_d_mc_fwht_nvfp4.so   # cross-check when SASS mnemonics are driver-renamed
```

Required evidence per kernel (b/c/d GEMM variants; GEMV variants report the convert instructions at minimum):

1. **Convert emission:** native FP4 quantize converts present (§3.3.2 `e2m1x2` → SASS FP4-convert mnemonic family, counted via `F2FP`/`QSPC` grep on this driver — record the *observed* mnemonics; if the driver renames them, the `nvdisasm` cross-check column is the evidence and the rename is documented, not guessed). **Red flag = absence:** a g_FMA/FFMA-only quantize path = software fallback (§3.5) → G1 fail regardless of speed (an emulated path can even be fast at benchmark sizes and still be the wrong production kernel — wrong pipe, wrong power, wrong scaling).
2. **MMA emission:** `HMMA`/`OMMA`-family tensor instructions present in the GEMM path with counts consistent with the tile math (e.g. per $k{=}32$ block-scale step: expected MMA count per warp-tile from the PTX `mma.sync.aligned…block_scale` issued — compute expected, compare, report ratio; a 10× shortfall means the "FP4 GEMM" is secretly dequantize-to-BF16 + BF16 MMA, which must then be benchmarked and costed as BF16, and §1/§3 bpw claims do not apply to it).
3. **No `tcgen05`/UMMA mnemonics** in any `sm_120` binary (§3.5) — presence indicates wrong `-arch` in the build (recheck `-gencode arch=compute_120,code=sm_120`; a fatbin silently containing `sm_100` code that never runs on this SKU also fails this audit hygiene check).
4. Archive full SASS text + `cuobjdump --list-elf` output proving the `sm_120` ELF is the one loaded.

### 4.6 Kill gates (all must pass; any failure stops the associated claim, with the named fallback)

| Gate | Criterion (measured, §4.3–4.5) | On failure |
|---|---|---|
| **G1 Native FP4** | SASS shows native FP4 convert + tensor MMA emission per §4.5 (counts within 2× of tile-math expectation) in (b),(c),(d) | Stop. Fix arch/driver/toolkit pin (§4.1) and rebuild. No latency/quality claim from a fallback binary is valid |
| **G2 ≤8% fused overhead** | $t_{(d)} \le 1.08\, t_{(b)}$ **and** $t_{(d)} \le 1.08\, t_{(c)} + \text{(M-stage only)}$ sanity, per shape (GEMM *and* GEMV, cold-cache), median of §4.3 protocol. "Fused MC-FWHT over naive NVFP4 ≤ 8% latency overhead" — this is the headline gate | (d) does not ship fused. Ship (b) with (d) demoted to offline-weight-only Option A path (§3.4) where its cost is amortized offline, or iterate the kernel (first suspect: `smsp__warp_issue_stalled_wait…` §4.4) **within remaining pool budget only** |
| **G3 Centering pays** | (d) round-trip RMSE < (c) RMSE < (b) RMSE on production activation captures (§4.2.2), and (d) vs (c) gap is material (≥10% RMSE) — otherwise centering's complexity (+1 bpw Option A) is unjustified | Ship (c) (un-centered) instead; §3.4 Option A cost accounting then argues against (d) |
| **G4 TubeGuard economics** | Guarded `lm_head` GEMV ≤ +2% over unguarded twin; Tier-1(b) resolves ≥95% of escalations at calibrated $\tau,\tau_1$ (§1.3/1.4); measured $p_{\mathrm{esc}} \in [0.03,0.10]$ on production mix | Recalibrate $\tau/r$ once (§1.4). Persistent failure = quantization too lossy for TubeGuard (§1.4 honesty clause) — escalate as quantization-quality finding, do not ship with violated §0 proof |
| **G5 Router guard economics** | $p_{\mathrm{boundary}} < 5\%$ at calibrated $\tau_{\mathrm{router}}$ (§2.2.3); hedging overhead ≤ 0.625% expert FLOPs measured (`router_guard.cu` probe §4.3) | Upstream activation quantization is the defect (§2.2.3 note 4); fix activations. Do not widen $\tau_{\mathrm{router}}$ |
| **G6 Model-quality spot check** | Offline eval (perplexity + routing-flip rate + argmax-agreement vs FP16 reference) for (d)+TubeGuard+Router-`TubeGuard` combined vs (b) unguarded: argmax agreement ≥ FP16-agreement of (b) (guard must not *reduce* agreement), routing-flip rate reduced vs unguarded | Guard/hedging policy (§2.4.3) is a quality hyperparameter — retune offline; kernel gates G1–G5 passing is necessary, not sufficient |

Pool guardrail: gates are evaluated in order G1 → correctness (§4.2) → G2/G3 → G4/G5 → G6 (G6 may run partly off-GPU on captured logits). If the pool is exhausted mid-sequence, the report states exactly which gates have evidence and which are open — an ungated claim is reported as ungated, never as passed.

### 4.7 Run script skeleton (copy, adjust only SKU/budget lines)

```bash
#!/usr/bin/env bash
set -euo pipefail
POOL_CAP=14.18; trap 'brev delete "$INSTANCE_ID" || true' EXIT   # §4.1 teardown guarantee
nvidia-smi | tee results/nvidia-smi.txt
nvidia-smi -q -d CLOCK >> results/nvidia-smi.txt
nvcc --version >> results/nvidia-smi.txt
for k in k_a_bf16_gemm k_b_nvfp4_naive k_c_fwht_nvfp4 k_d_mc_fwht_nvfp4 tubeguard_lmhead router_guard; do
  nvcc -O3 -arch=sm_120 --ptxas-options=-v -cubin kernels/$k.cu -o kernels/$k.so 2> results/$k.ptxas.txt
  cuobjdump --dump-sass kernels/$k.so > results/${k}_sass.txt
  cuobjdump --list-elf kernels/$k.so >> results/${k}_sass.txt
done
python3 ref/test_golden.py        # §4.2 — must pass before timing (set -e enforces)
./bench_driver --suite abcd --shapes gemm,gemv --cold-l2 --reps 25 --warmup 10 --json results/timing.json
for k in k_b_nvfp4_naive k_c_fwht_nvfp4 k_d_mc_fwht_nvfp4; do
  ncu --metrics sm__throughput.avg.pct_of_peak_sustained_elapsed,dram__throughput.avg.pct_of_peak_sustained_elapsed,smsp__warp_issue_stalled_wait_per_warp_active.pct,smsp__inst_executed_pipe_tensor.avg.pct_of_peak_sustained_active,gpu__time_duration.sum,sm__warps_active.avg.pct_of_peak_sustained_active,launch__registers_per_thread,dram__bytes_read.sum,dram__bytes_write.sum \
      --kernel-name regex:$k --launch-skip 10 --launch-count 1 -o results/$k --force-overwrite ./bench_driver --profile-one $k
done
python3 ref/eval_gates.py results/   # G1..G6 table; non-zero exit if any gate fails
```

Deliverable from the run: `results/` (timing JSON, `.ncu-rep` files, SASS dumps, ptxas logs, `nvidia-smi` captures) + a one-page gate report mapping each G1–G6 line to its evidence file. That report — not this spec's planning numbers — is the input to the production go/no-go for EXP-TUBEGUARD-1 on the $14.18 Brev pool.

---

*End of COUNCIL_LPI69_NA_MUSE.md — EXP-TUBEGUARD-1, Systems & GPU Kernel Architecture seat.*




