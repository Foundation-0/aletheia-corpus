# SOP-25 × SOP-27 Why-Peel: Delta-35 Static-Schedule Dispatch Elimination & Blinded Pre-Audit Gate

**Date:** `2026-12-26` · **Scope:** Cross-track convergence from `KAIZEN_DELTA35_REPORT.md` (`fc_static_deep` Stage-2 RTX 3080 `GA104M` falsification ↔ `Moissanite-Labs/kernels#47` `sm_86` `cp.async` calibration ↔ `Automodel#5448` Dory 2.0 Hopper guard) · **Discipline:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), `PRIV=0`, `H4=0`.

---

## Part A — Why Static-Schedule Dispatch Elimination Won Across Both Tracks While Both Dynamic Planners Failed

### Empirical Anchor (Primary-Source Verified)
- **`fc_static_deep` (`STAGE2_GPU_VERDICT.md`, `stage2_gpu_results.json`, `RUN_ID=stage2-20261226T145615Z-131598-6509`):** `4L` `Conv4 + Householder-Delta (β∈(0,2)) + SwiGLU(451)` + `1` `MH-NoPE` (`L=3`), `963,236` params (`+0.030%` vs `llama`), `2.10 MB` 4K BF16 KV (`5×` smaller than `llama` `10.49 MB`). Static CUDA-Graph capture lifted 4K decode **`4.45×`** (`268.8 -> 1,195.2 B/s`), beating `llama` graph (`590.8 B/s`, only `1.16×` over eager `508.8`) by **`2.023×`** and `qwen4_mini` eager (`150.9 B/s`) by **`7.92×`**, while taking `#1` Same-Data (`2.122`), `#1` `EqT LM1024` (`1.444` vs `qwen4 1.487`, `llama 2.729`), and `arith_binary@1024 = 1.000`.
- **`Moissanite-Labs/kernels#47` (`04554ebf`, `STEP0B_FINDINGS.md`, `STEP0_SILICON_CONVERGENCE.md`):** On `sm_86` `2 KiB` warp copies, compile-time immediate `cp.async.wait_group <K>` (`K ∈ {0..7}`) beat `wait_group 0` **`3.602×`**, whereas runtime `switch(k)` paid a **`2.165×`** dispatch penalty (`+116.5%`), and software XOR indexing on `{31,33,62,66}` hit `85.201` cyc (`3.689×` slower than odd-stride `23.096`). In Step 0B, static Bronze Dial schedules beat BOTH naive and batched-fence baselines in **`294/294` cells** (`3.123×` median over naive, `3.73×` at `N=64, B=7`: `5,552` vs `20,724` cyc; `1.452×` median over batched fences; `403/404 = 99.75%` exact orderings), plateauing at `B_sat = 6` (`N=64` lag `6/7/8/9` = `4,506/4,505/4,490/4,468` cyc).
- **Double Failure of Dynamic Planners:**
  1. **`R4/C4/K1` Frame Compiler (`fc_net_v2` vs `fc_v2_no_comp`):** Lost **`-6.2%`** 4K Graph decode (`804.4` vs `857.7 B/s`; `-32.7%` vs `fc_static_deep` `1,195.2 B/s`) and degraded quality on every split (`SameData +0.035`, `EqW +0.046/+0.047`, `EqT +0.030/+0.030` nats), while its Python FP64 masked sparse path ran `82.6 B/s` (`14.5×` slower than static graph).
  2. **Step-0B Automated Async Planner (`STEP0B_CP_ASYNC_STATIC=FAIL`):** Failed both preregistered numerical gates (`6.90% > 5.0%` median error, `1/404` reversal at `N=80, B=6` `ID 144 vs 145`: `9,204` vs `8,924` cyc, `3.14%`), driven by throughput saturation at `B_sat = 6` vs linear-model depth `L=7` (`ID 188`: doubling `B` `6 -> 12` predicted `117 -> 102` ticks while silicon stayed flat at `6,630` cyc).

### 4-Test False-Bedrock Sieve (`SOP-27`)

#### `T1` — Prototype vs. Capacity vs. Implementation-Bug Split
Decomposing the losses separates three distinct physical mechanisms that were previously conflated:
1. **Dispatch/Launch Tax (Implementation Bug -> Eliminated by Static Schedule):**
   - `fc_static_deep` at `963K` params has `1.93 MB` BF16 weights + `2.10 MB` 4K KV = `4.03 MB` working set (`~11 µs` HBM floor at `369.2 GB/s` Triad). Eager decode (`3.72 ms/tok`, `268.8 B/s`) was **`99.7%` host Python/CUDA launch-bound**; CUDA Graph capture erased host dispatch (`4.45×` lift to `0.837 ms/tok`).
   - Training STILL suffers this exact bug: `architecture_v2.py:412–427,1377` runs an `nc`-step Python loop (`chunk_size=32`) plus `2×` FP32 `torch.linalg.solve_triangular` per layer across `4` layers (`0.64 TFLOP/s` vs `llama` SDPA `2.70 TFLOP/s` = **`4.21×` gap** -> **`4.00×` data starvation** `56.2K` vs `225.1K` examples in `140s`). That starvation—NOT model capacity—explains why `fc_static_deep` trails `llama` on `EqT LM256` (`1.481` vs `1.371`) while beating `llama` at Same-Data (`-0.191`) and `EqW` (`-0.145`).
   - On `sm_86`, PTX ISA encodes `cp.async.wait_group N` as an **instruction-stream immediate literal** (`N ∈ {0..7}`). Any runtime `switch(k)` forces warp divergence + branch/scoreboard serialization (`2.165×` penalty) before a single byte moves.
2. **Capacity Cannibalization (True Structural Penalty):**
   - `fc_net_v2`'s dynamic `R4/C4/K1` Frame Compiler cannibalized L3 `SwiGLU(408)` width for a stale (`C=4`) rank-4 readout—slashing nonlinear feature rank **`102×`** (`408 -> 4`) while adding extra dispatch ops. Adding a second global attention layer (`fc_v2_no_comp` vs `fc_static_deep`) cut FFN width (`451 -> 408`), doubled KV (`2.10 -> 4.19 MB`), degraded `EqW` (`+0.045`), and cut 4K Graph decode **`-28.2%`** (`1,195.2 -> 857.7 B/s`).
3. **Model-Mismatch Saturation (Planner Calibration Bug):**
   - Step-0B's planner failed not because static scheduling failed (static schedules won **`294/294`**), but because an unsaturated 1-port linear model (`L=7`) extrapolated past hardware copy-queue saturation (`B_sat = 6` on `2 KiB` tiles).

#### `T2` — Basis / Representation Swap (Including Dory 2.0 `FLA_TILELANG=0` Guard)
Replacing the representation (Python eager loop -> fused static kernel) changes the throughput regime completely, **provided** the kernel basis respects backend compilation invariants:
- **Stage-3 Fused `HouseholderDelta` Chunk Kernel (`architecture_v2.py:398–430`):** Static compile-time unrolling of the `nc`-chunk recurrence (`chunk_size=32`, fused intra-chunk WY/triangular solve in SRAM registers) + **odd-stride SMEM padding** (`23.096` vs `85.201` cyc software XOR) + **`constexpr cp.async.wait_group <K>` clamped to `B <= B_sat = 6`** removes the `4.21×` training dispatch bottleneck (`0.64 -> >=2.0 TFLOP/s`) without altering mathematical semantics.
- **Mandatory Dory 2.0 / Hopper Representation Guard (`UPSTREAM_PR_QUEUE.md:734`):** `NVIDIA-NeMo/Automodel#5448` (`gdp.py:465-487`) proved that on Hopper (`H100`/`H200`), `fla-core >= 0.5.2` TileLang backward compilation **hangs `2/3` runs** unless **`FLA_TILELANG=0` AND `Triton >= 3.7.1`** are pinned in the environment. `STAGE2_GPU_VERDICT.md:29` proposed a Triton/CUDA `HouseholderDelta` kernel with zero reference to this guard. **Stage-3 Requirement:** Every Hopper or `fla-core`-backed fused delta-rule benchmark MUST hard-pin `FLA_TILELANG=0` + `Triton >= 3.7.1` (and verify operator equivalence against `chunk_gated_delta_rule` in FP64 before any timing run).
- **Sparse Attention Representation Swap:** Stage-2 proved real-weight certified clustered pruning works (`0% -> 46.39%/44.61%` tokens, `51.57%/48.55%` clusters, `0/576` violations, `max_cert_ratio <= 0.0682`, `argmax = 1.000`), but evaluated it via dense-padded FP64 masked Python (`82.6 B/s`). Wall-clock sparse speed requires a **fused BF16 sparse-gather kernel** indexing only surviving cluster IDs in contiguous blocks.

#### `T3` — Exact Dual / Quotient Crossover `N*` Where Dynamic Beats Static
Static dispatch elimination is NOT universally optimal; it dominates below an exact hardware-governed quotient threshold $N^*$:
- **Decode Regime (Static Dense CUDA Graph vs. Dynamic Certified Sparse-Gather):**
  Let $\mu_{\text{KV}}$ be global-attention KV bytes per token, $BW_{\text{eff}}$ dense HBM read bandwidth, $BW_{\text{sparse}} = \eta BW_{\text{eff}}$ ($\eta \in (0,1]$) block-gather efficiency, $s \in (0,1)$ certified token-skip fraction, and $t_{\text{dyn\_oh}}$ the fixed per-step dynamic cluster-selection & gather-dispatch overhead. Dynamic beats static dense **iff** net HBM read savings exceed dynamic dispatch overhead:
  $$T_{\text{dyn}}(N) < T_{\text{static}}(N) \iff N > N^* = \frac{t_{\text{dyn\_oh}}}{\mu_{\text{KV}} \cdot \frac{1 - (1 - s)/\eta}{BW_{\text{eff}}}}, \qquad \text{requiring } s > 1 - \eta.$$
  - **Stage-2 Regime (`963K` params, `fc_static_deep` `1L` KV $\mu_{\text{KV}} = 512\text{ B/tok}$, $BW_{\text{eff}} \approx 300\text{ GB/s}$, $s = 0.50$, $\eta = 0.85 \implies \Delta_{\text{eff}} = 0.412$):** Each KV token costs only `1.71 ns`, so `4K` KV costs `7.0 µs` total (`0.84%` of `837 µs` step time). Even a tight fused sparse-gather tax $t_{\text{dyn\_oh}} = 25\,\mu\text{s}$ yields **$N^* \approx 35{,}500$ tokens** (`>> 4,096`). Below $N^*$, static CUDA Graph wins unconditionally (and Stage-2 Python overhead made $t_{\text{dyn\_oh}} \approx 11.3\text{ ms}$, pushing $N^* > 10^7$!).
  - **Above $N^*$ (HBM-Bound Scale `>= 30M` params or `16K–1M` Context):** Raising width to `d_model = 512..1024` (`μ_KV = 4–16 KB/tok`, `8–32×` larger) drops **$N^*$ to `1.1K–4.4K` tokens**; at `16K–32K` context with a fused BF16 block-gather kernel ($\eta \ge 0.85, s \ge 0.50$), dynamic certified pruning compounds **`1.4–1.8×`** on top of the `5×` 1-layer hybrid KV win!
- **Copy-Schedule Regime (`kernels#47` Static Bronze Dial vs. Dynamic Scheduler):**
  Dynamic scheduling beats static Bronze Dial **iff** runtime latency jitter $J$ enables adaptive work recovery strictly exceeding runtime dispatch tax $t_{\text{dispatch}}$. Inside a single `sm_86` warp, PTX immediate-literal constraints impose $t_{\text{dispatch}} = +116.5\%$ (`2.165×`) while fixed-tile silicon jitter is `MAD = 0.0341%` — a `3,400×` margin in favor of static schedules! Dynamic scheduling can only cross over at **coarse macro-graph / multi-stream granularity** (heterogeneous PCIe/network/MoE batches) where $t_{\text{dispatch}} \ll 0.01\,T_{\text{tile}}$ AND real jitter satisfies $J \ge 10\%$ of tile time (gated in `dial_compiler_suite` against the static baseline on identical hardware).

#### `T4` — Explicit Bedrock Certificate vs. `FALSE_BEDROCK_SUSPECT` Boundary
- **TRUE BEDROCK (Certified Narrow Scope):**
  1. On `sm_86` warp-level `cp.async` copy pipelines with fixed tile sizes (`MAD <= 0.1%`) and PTX immediate wait-group encoding (`K <= 7`, `B <= B_sat = 6`), **compile-time static schedules strictly dominate runtime dispatch** (`294/294` silicon cells, `3.602×` immediate vs `2.165×` `switch(k)` tax).
  2. In launch-bound decode/training regimes ($N \ll N^*$, working set `<= 10 MB`, `< 5%` HBM utilization), **static CUDA Graphs + fused unrolled chunk kernels strictly dominate eager Python loops and capacity-cannibalizing dynamic compilers** (`fc_static_deep` `4.45×` graph lift, `2.023×` `llama`).
- **`FALSE_BEDROCK_SUSPECT` (Explicit Open Scale Boundary):**
  - **Claim REJECTED as false bedrock:** *"Dynamic/sparse selection can never beat static dense schedules."* Stage-2 falsified ONLY (i) dense-padded Python FP64 sparse simulation (`82.6 B/s`) at `N = 4K << N* ≈ 35.5K`, and (ii) a width-cannibalizing `R4/C4/K1` compiler. At `N > N*` (`16K–32K` context or `>= 30M` HBM-bound models) with a **fused BF16 sparse-gather kernel** ($\eta \ge 0.85, s \ge 0.50$), certified cluster pruning remains **UNFALSIFIED** and is the highest-leverage post-Stage-3 multiplier.

---

## Part B — Why 6 Rounds of Blinded Wrapper Audit (`1h57m`) Missed `init_log_temp=+2.5` & Fixed `Δt=192`

### 4-Test False-Bedrock Sieve (`SOP-27`)

#### `T1` — Audit Blind Spot Decomposition (Measurement Integrity vs. Dynamical/Task Health)
`BLINDED_AUDIT_FCNET_V2_R1..R6_REPORT.md` (`06:57:58 -> 08:54:37`, `1h57m`, `1,240L` across 6 rounds) operated exclusively on **harness & accounting invariants** inside a monolithic `3,612`-line script (`R2-8a/8b/10/11`: JSON schema, transactional `fcntl.flock` finalizer, `50 Hz` NVML VRAM shutdown poisoning, `60/60` PASS->FAIL + `20/20` finalizer mutation tests). Zero checks inspected:
1. **Task Anti-Shortcut Geometry (`train_and_falsify_stage2.py:263–278`):** `gen_copy(L)` fixes `m = max(16, L // 4)` and `gap = max(4, L - 2*m)`, locking every single training target to an identical constant lag **`Δt = m + gap = 192`** at `L=256` (`std(Δt) = 0.000000`, `unique = 1` across `3,712` targets) and **`Δt = 768`** at `L=1024` (`16,000` targets). Both RoPE baselines (`llama` `1.000 -> 0.006`, `qwen4_mini` `0.998 -> 0.006`) memorized constant offset `192` and collapsed completely at `L=1024`.
2. **Step-0 Optimization Dynamics (`architecture_v2.py:1337,1400–1424`):** `MultiHeadNoPEAttention` multiplies unit-RMSNorm `q, k` by `exp(log_temp) / sqrt(d_k)`, yielding Step-0 pre-softmax logit std $\sigma_0 = e^{2.5} = 12.1825$ nats (`12.204` empirical). Live CPU probe (`CUDA_VISIBLE_DEVICES=""`, `0.19s` on `fc_static_deep`, `T=256`, seed `370`) proves the exact failure mechanism:

| Metric (`fc_static_deep` L3 `MH-NoPE`, `T=256`, CPU `0.19s`) | Stage-2 (`init_log_temp = +2.5`) | Stage-3 (`init_log_temp = 0.0`) | Diagnostic Contrast |
|---|---:|---:|---|
| Pre-softmax logit std $\sigma_0$ (nats) | `12.204` | `1.002` | `12.18×` over-scaled |
| Raw Step-0 attention entropy $H(p_0)$ (nats) | `0.4597` | `4.1297` | **`8.98×` collapse** (`exp(H)=1.58` vs `62.2` keys!) |
| **Normalized Step-0 entropy $H(p_0)/\ln(t+1)$** | **`0.0998`** (`t>=32: 0.1002`) | **`0.8978`** (`t>=32: 0.9034`) | **`9.0×` cliff — 90% entropy dead at Step 0!** |
| Mean max weight $\bar{p}_{\max}$ / frac `p_max > 0.99` | `0.8308` / `27.39%` | `0.0906` / `0.00%` | Random 1-hot lock on `~1.6` wrong keys |
| Global `||grad(W_q)||_F` / `||grad(W_k)||_F` | `4.791e-1` / `4.675e-1` | `3.496e-2` / `3.295e-2` | **TRAP:** `14×` LARGER noisy grad on 1–2 keys! |

> **Critical SOP-25 Catch (The `||grad||` False-Pass Trap):** A naive gradient-vanishing gate (`||grad(W_q)|| > 1e-6`) would **FALSE-PASS** `init_log_temp = +2.5`! Because $\partial \text{score}/\partial q \propto e^{2.5} = 12.18$, the non-saturated rows produce **`14×` larger global gradient norm** concentrated exclusively on 1–2 random argmax keys while the other `~126` causal keys (including the true copy source) get `~0` softmax Jacobian mass. Only **normalized Step-0 entropy `norm_H`** and **`p_max`** cleanly separate healthy exploration (`0.90`) from Step-0 lock-in (`0.10`)!

3. **Post-PASS Launch Drift (`KAIZEN_DELTA35_REPORT.md §3`):** `BLINDED_AUDIT_FCNET_V2_R6_REPORT.md` passed at `14:54:37Z`; `train_and_falsify_stage2.py:3493` was edited 48s later (`14:55:25Z`, `9a5a63a8... -> ca058e2b6c...`, setting `device = torch.device(f"cuda:{torch.cuda.current_device()}")`), `SHA256SUMS` refreshed at `14:56:05Z`, and GPU started at `14:56:15Z` while `FC_NET_V2_DESIGN_AND_PREREG.md:26` still cited `9a5a63a8...`. `analyze_stage2_gpu.py:576–577` checked only `SHA256SUMS` vs disk—never `PREREG` prose vs `SHA256SUMS`, nor `mtime <= PASS`.

#### `T2` — Structural Process Swap (Preventing 5-Round Wrapper Churn)
Auditing `3,612` monolithic lines in LLM loops is the wrong verification basis:
- **Extract once, reuse everywhere:** Factor `kg_validator`, transactional `finalizer` (`flock` + `fsync` + atomic rename), `vram_monitor` (`50 Hz` NVML + NaN-poisoning shutdown), and `prereg_seal` into a shared, version-locked library (`stage_harness_core.py`) tested once by a deterministic property fuzzer. Stage-3 audits then inspect ONLY the ~300 lines of **new scientific delta** (model + tasks + kernel), cutting audit cost from 6 rounds (`1h57m`) to 1–2 rounds (`< 20m`).

#### `T3` — Exact Dual Cost-Benefit Boundary of Pre-Audit Checks
A `0.2–5.0s` CPU pre-audit gate costing `< 0.001×` of a `31m` RTX 3080 run + `1h57m` audit cycle has strict positive ROI whenever it catches ANY failure mode with `P(bug) > 0.1%` and `0%` false-positive rate on valid dynamics (validated live: `0.19s` runtime, `9.0×` SNR on `norm_H`, `∞` SNR on `std(Δt) = 0`).

#### `T4` — True-Bedrock Specification: Mandatory 5-Second CPU Pre-Audit Gate for Stage-3
Run `pre_audit_gate.py` (`CUDA_VISIBLE_DEVICES=""`, `< 5s`, `0` bare asserts, exit `0` required **BEFORE** Round-1 LLM audit AND re-invoked inside `run_stage3_gpu.sh` immediately before GPU execution):

| # | Gate Name | Exact Fail-Closed Condition | Stage-2 Failure Caught | Runtime |
|---|---|---|---|---:|
| **G1** | **`lag_var > 0`** (Task Anti-Shortcut) | Draw `64` batches per synthetic induction/copy task (`L ∈ {256, 1024}`); measure empirical source->target lag $\Delta t$ directly from `(x, y)` pairs. Require `std(Δt) >= 0.15 * L` AND `unique(Δt) >= min(32, L // 4)`. | `gen_copy` fixed `Δt = 192` (`std=0.0`, `unique=1` -> caught instantaneously!) | `~0.02s` |
| **G2** | **`step0_entropy`** (Attention Init Health) | Run 1 CPU forward+backward step at init (`B=2, T=256`, seed `370`) across EVERY attention module in every arm. Require per-head normalized entropy `mean(H(p_0) / ln(t+1)) >= 0.65` (for `t >= 32`), `mean(p_max) <= 0.35`, `frac(p_max > 0.99) <= 0.01`, AND finite non-zero `||grad(W_q)||_F, ||grad(W_k)||_F, ||grad(W_v)||_F` (`1e-6 < ||g|| < 1e2`). | `init_log_temp = +2.5` (`norm_H = 0.100 < 0.65`, `p_max = 0.831`, `27.4% > 0.99` -> caught instantaneously!) | `~0.20s` |
| **G3** | **`PREREG == SHA256SUMS`** (Hash Bijection) | Extract every 64-hex SHA-256 paired with a tracked filename in `*_PREREG.md` (excluding explicitly tagged `POST_PASS_ADDENDUM` / `PRE_EDIT` historical anchors); require exact equality with `SHA256SUMS` AND live disk bytes (`0` stale hashes). | Post-R6 `PREREG:26` stale `9a5a63a8...` vs live `ca058e2b6c...` | `~0.02s` |
| **G4** | **`mtime <= PASS`** (Launch Seal) | Inside `run_stage*_gpu.sh`, assert `max(mtime(f) for f in SHA256SUMS) <= mtime(latest_PASS_report)` (unless `SHA256SUMS` was regenerated ONLY after a signed post-PASS delta audit receipt citing old->new SHA). Rejects unlogged post-PASS edits before GPU allocation. | `14:55:25Z` edit 48s after `14:54:37Z` R6 PASS | `~0.01s` |

---

## Stage-3 Immediate Action Checklist (Zero Drift)
1. **Architecture & Kernel:** Keep `fc_static_deep` (`4L` `Conv4+HD` + `1` global attn @ `L=3`, `2.023×` 4K Graph decode, `#1` OOD/SameData); fuse `HouseholderDelta` chunks (`chunk_size=32`, odd-stride SMEM, `constexpr cp.async.wait_group` `B <= 6`, `FLA_TILELANG=0` + `Triton >= 3.7.1` guard on Hopper).
2. **Induction & Pruning Schedule:** Randomize `m, gap` in `gen_copy` (`G1` verified `std(Δt) >= 0.15 L`); initialize `init_log_temp = 0.0` (`G2` verified `norm_H = 0.90`) with delayed cosine entropy sharpening (`0 -> 0.005` after 20% steps); add lightweight `Conv2` key-shift or `2-ALiBi + 2-NoPE` heads on `L=3`.
3. **Process & Scale Frontier:** Run `G1–G4` (`< 0.5s` CPU) before R1 audit & GPU launch; reuse extracted `stage_harness_core.py`; defer certified sparse-gather speedup claims until tested above crossover $N^*$ (`>= 16K–32K` context or `>= 30M` width) with a fused BF16 sparse-gather kernel.
