# ASTRA-18 GPU Breakthrough Suite: Fused Triton Causal Dilated Equilibrium Kernel, SOP-25 Residual-Fixed $\gamma^*$, and Live `LFM3-1.7B` + Serialization-Invariant Typed Graph Layer

Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra18_triton_lfm3_graph`
Target output: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra18_triton_lfm3_graph/ASTRA18_GPU_REPORT.md`

## Context & Predecessors (Read-Only Reference)
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra16_gpu_promotion/` contains our verified predecessor study:
  * **E1 (`PASS` on operator):** Causal dilated operator $L = aI - \operatorname{diag}(b)S_d$ ($d \in \{1, 2, 4, 8\}$) improved WikiText-2 NLL by `-0.251 / -0.300 / -0.336` nats vs `BlockBase`, but unfused PyTorch prefix-product scan cost `50.58 ms/step` (`714 tok/J`) vs `BlockBase 20.25 ms/step` (`1,952 tok/J`).
  * **E2 (`FALSIFIED` on strict `.005` NLL gate):** Exact optimal skew preconditioner $\gamma^* = -\frac{bu}{a + \sqrt{a^2 + b^2 u}}$ cut ticks `-67.5%`, cut wall time `-37.4%..-40.0%`, and raised `tok/J` `+55.9%..+62.3%` in high-skew Regime H, but NLL drifted beyond `.005` on Seed `16033` and Oscillator 256.
  * **E3 (`PASS`):** Pre-sync host-dispatched serialization-invariant typed graph layer achieved `4,608/4,608` (`100%`), `1,536/1,536` path contrasts, `34,603,008/34,603,008` bitwise-identical text logits, and `+2.94%` worst pure-text overhead on a `464K` model.
- Offline pretrained model available in local HF cache (`HF_HUB_OFFLINE=1` strictly — ZERO network calls!):
  * `LiquidAI/LFM3-1.7B` (`$HOME/.cache/huggingface/hub/models--LiquidAI--LFM3-1.7B/`).
- Python environment: `$HOME/.venvs/aletheia-gpu/bin/python3` (`torch=2.15.0+cu132`, `triton=3.9.0`, RTX 3080 Laptop GPU `8 GiB` VRAM, TF32 off).

## Mandatory Preregistration & Hardware Rules
1. Seal `PREREGISTRATION.json` (with exact gates, seeds, splits, hyperparams, and kill criteria) BEFORE running any GPU trial!
2. Wrap GPU scripts with `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 8 --require-gpu-idle --timeout-seconds 900 -- ...` (note: keep `--min-mem-gib 8` since sibling CPU workers are running concurrently; keep peak host RAM `< 4 GiB` and peak GPU VRAM `< 6.5 GiB`!).
3. Use real NVML power polling (`>= 20` samples per metered interval, batching fast intervals to `>= 250 ms`), explicit `try/finally` frame cleanup + `torch.cuda.empty_cache()`, confirming `torch.cuda.memory_allocated() == 0` and post-exit `nvidia-smi <= 50 MiB`.
4. **ZERO weights saved in output directory (`WEIGHTS=0`)**, ZERO network calls (`HF_HUB_OFFLINE=1`), ZERO Lean calls, `PYTHONDONTWRITEBYTECODE=1`.

---

## Experiment 1 — Fused Triton 3.9.0 Causal Dilated Triangular-Solve Kernel vs PyTorch Scan & Matched Causal Attention (`Moissanite-Labs/kernels` + `weft-loom`)
**Mathematical Core:** For $L = aI - \operatorname{diag}(b)S_d$ with grounded causal delay $d \in \{1, 2, 4, 8, 16, 32\}$, solving $(I + cL)x = y$ decouples into $d$ independent stride-$d$ first-order recurrences:
$$(1 + c a_t) x_t - c b_t x_{t-d} = y_t \quad (x_t = 0 \text{ for } t < 0),$$
and its exact adjoint/transpose solve $(I + cL^\top) z = g$ decouples into $d$ independent **reverse** stride-$d$ recurrences:
$$(1 + c a_t) z_t - c b_{t+d} z_{t+d} = g_t \quad (z_t = 0 \text{ for } t \ge T)!$$
1. Implement a **fused Triton 3.9.0 autograd `Function`** (`triton_dilated_solve.py`) that executes BOTH the forward solve $(I + cL)^{-1} y$ AND the exact backward/transpose solve $(I + cL^\top)^{-1} g$ (plus exact parameter gradients $\partial \mathcal{L}/\partial a, \partial \mathcal{L}/\partial b$ via implicit differentiation!) in **single register-resident Triton kernels** (`1` kernel launch per forward, `1` per backward, $O(T)$ FLOPs, zero intermediate HBM scans!).
2. **Numerical Correctness Gate:** Verify Triton forward + exact VJP against dense FP64 exact triangular solve across all $d \in \{1, 2, 4, 8, 16, 32\}$ and $T \in \{64, 128, 256, 512\}$: max relative error `< 1e-5` (FP32) and exact gradient check (`< 1e-4`).
3. **End-to-End Training & Decode Benchmark (3 fresh seeds, WikiText-2 splits, `T = 64 / 128 / 256 / 512`):**
   Compare **four matched-parameter arms** (`~464K–500K` params, same depth/width/heads/AdamW budget):
   - **Arm 1 (`DilatedDiff-PyTorch`):** Unfused `ASTRA-16` prefix-product Crank-Nicolson baseline (`d ∈ {1,2,4,8}`).
   - **Arm 2 (`DilatedDiff-Triton`):** Same `d ∈ {1,2,4,8}` using our **fused Triton kernel** (verifying parity with Arm 1 NLL within `< 0.005` nats AND measuring exact wall-clock speedup + `tok/J` gain!).
   - **Arm 3 (`DilatedMultiScale-Triton`):** Expanded multi-scale dilations `d ∈ {1, 2, 4, 8, 16, 32}` (exact same parameter count, using fused Triton!).
   - **Arm 4 (`CausalAttn-Matched`):** Matched-parameter standard causal multi-head self-attention Transformer (same width, depth, heads, RoPE or learned causal pos, exact same WikiText-2 batches and AdamW budget!).
   - **Preregistered Promotion Gates:**
     * `Triton Kernel PASS`: max dense FP64 error `< 1e-5`, **>= 2.0× faster** `ms/step` AND **>= 1.8× higher `tok/J`** than `DilatedDiff-PyTorch` on all 3/3 seeds while matching NLL within `< 0.005` nats.
     * `Beat-Attention Check` (honest Law-4 report): compare `DilatedMultiScale-Triton` vs `CausalAttn-Matched` on `T = 64 / 128 / 256 / 512` WikiText-2 NLL, `ms/step`, `tok/J`, and decode `ms/byte`!

---

## Experiment 2 — SOP-25 Diagnosis & Repair of High-Skew Adaptive $\gamma^*$ vs Direct $2\times 2$ Paired Solve (`Moissanite-Labs/kernels`)
In `ASTRA-16` E2, $\gamma^* = -\frac{bu}{a+\sqrt{a^2+b^2u}}$ cut high-skew ticks `-67.5%` and raised `tok/J` `+56–62%`, but failed `.005` NLL drift on Seed `16033` and Oscillator 256.
Test the **exact SOP-25 root-cause diagnosis** in Regime H ($b/a \approx 1.63$, 3 fresh seeds, WikiText-2 + mod-32 oscillator):
- **Arm H-Base (`tol=1e-4`):** Unpreconditioned midpoint baseline.
- **Arm H-Adaptive-UnprecondTol (`tol=1e-6` on true unpreconditioned residual $\|r - Kx\|/\|r\|$):** Uses exact $\gamma^*$ with strict unpreconditioned residual stopping (`1e-6`) in both forward and adjoint solves!
- **Arm H-Direct2x2:** Closed-form exact $2\times 2$ analytic inverse $K^{-1} = \frac{1}{a^2+b^2}(aI - bJ)$ (zero iterative ticks — directly testing `ASTRA-16`'s recommendation: does analytic paired inversion beat iterative preconditioning altogether when $K$ is block-$2\times 2$, and where does $\gamma^*$ genuinely remain irreducible, i.e., for **coupled non-block-diagonal** skew operators $K = aI + bJ + \epsilon C$ where $K^{-1}$ has no $O(1)$ closed form?!).
- **Bonus Coupled Skew Test:** Include a **non-diagonal spatial-skew coupled operator** $K_{\text{coupled}} = aI + b(S_1 - S_1^\top)/2$ (antisymmetric causal/tridiagonal coupling where $2\times 2$ inversion does NOT apply!) and test whether analytic $\gamma^*$ beats unpreconditioned iteration on BOTH ticks/`tok/J` AND `< 0.005` NLL drift!

---

## Experiment 3 — Live Pretrained `LiquidAI/LFM3-1.7B` + Pre-Sync Serialization-Invariant Typed Graph Layer (`HoloGraph-Router`) with Malformed-Header Fuzzing (`Moissanite-Labs/holosphere` + `weft-loom`)
Load offline `LiquidAI/LFM3-1.7B` in `bfloat16` on the RTX 3080 (`HF_HUB_OFFLINE=1`, peak VRAM `< 5 GiB`) and wrap it with our **pre-sync host-dispatched `HoloGraph-Router`** (extended to 4 deterministic problem classes: **reachability**, **weighted shortest path**, **DAG cycle detection / topological verification**, and **non-Abelian $S_4$ group-word composition**, with independently replayed exact witnesses!):
1. **Pure-Text Bitwise Preservation & Overhead (`WikiText-2` + `MBPP`):**
   - Run alternating paired blocks of real `LFM3-1.7B` forward passes (pure text batches, `>= 250 ms` metered NVML intervals).
   - **Gate 3a:** **`100%` bitwise-identical logits** (`0` mismatches across all FP32/BF16 logit elements) AND **pure-text latency overhead `< 2.0%`** (stretch `< 1.0%`!).
2. **Hard Deterministic Reasoning vs Base `LFM3-1.7B` (`depths 4, 8, 16, 32, 64`):**
   - Evaluate `>= 256` structured instances across canonical, `S_perm`, `S_relabel`, `S_interleave`, and **degree-preserving path-rewiring / noncommuting-word contrast pairs**!
   - Compare **Base `LFM3-1.7B`** (clean 2-shot prompt, greedy decode, exact answer parser) vs **`LFM3-1.7B + HoloGraph-Router`**:
     * Exact accuracy, serialization-flip rate (fraction of pairs whose answer changes under relabeling/permutation!), witness verification rate, wall-clock latency (`ms/query`), and real NVML energy (`J/query` and `queries/Wh`)!
   - **Gate 3b:** `LFM3-1.7B + HoloGraph-Router` attains **`100.0%` verified accuracy (`0%` serialization flip rate, `100%` contrast pairs)**, beats Base `LFM3-1.7B` by **`>= +30 pp`**, and achieves **`>= 20×` lower `J/query`** on structured queries!
3. **Adversarial Malformed-Header & Injection Fuzzing (`>= 512` adversarial inputs!):**
   - Craft `>= 512` adversarial payloads: truncated headers, negative/zero/out-of-range node IDs, malformed edge weights, huge fake node counts (`N = 10^9`), valid-looking headers embedded mid-sentence inside prose or Python comments/strings, null bytes / invalid UTF-8 / control characters, conflicting duplicate keys, and degenerate 0-edge / self-loop graphs.
   - **Gate 3c:** **`100.0%` (`512/512`) graceful handling** — zero unhandled exceptions, **`0` false-positive intercepts** on prose/code containing embedded header strings (`100%` exact fallback to `LFM3-1.7B` with bitwise-identical logits!), and `0` invalid witnesses emitted!

---

## Mandatory CPU Offline Verification (`run_r4.py`, `3× R4`, `>= 80` Mutations)
Write a standalone offline CPU verifier `run_r4.py` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, zero bare `assert`s, zero GPU calls!) that independently checks all sealed JSON/CSV receipts, preregistration hash, Triton numerical cross-checks, E1/E2/E3 verdict logic, exact graph witness replay across all 4 problem classes, malformed-header fuzzing suite, NVML sample counts, and runs **`>= 80` deterministic mutations (`100%` kill rate, `0` survived)**.
Confirm `3× R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout SHA-256) and generate `SHA256SUMS`.

Write crisp, honest `ASTRA18_GPU_REPORT.md` (recording exact `PASS`/`PARTIAL`/`FALSIFIED` verdicts, tables, NVML telemetry, `3× R4` SHA-256, and zero-leak proof) finishing cleanly inside the `2400s` budget!
