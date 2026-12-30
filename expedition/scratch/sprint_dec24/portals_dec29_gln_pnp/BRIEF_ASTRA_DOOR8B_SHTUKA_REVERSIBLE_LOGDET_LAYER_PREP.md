# Worker Brief — Door 8B-Prep (Unlock #3 · Smith Rank 3 · Tier 1 · Strictly Non-Claude per H4 · CPU-Only Design, Exact Unit Gates & Preregistered GPU Harness): Shtuka-First Reversible LogDet-Equivariant Scale-Leg + `SU(2)` Orthogonal Value Transport Layer

**Environment & Hygiene Rules (STRICT):**
- **STRICTLY CPU-ONLY FOR THIS PREP STAGE:** `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`. **ZERO GPU execution during prep, ZERO Lean builds, ZERO repo edits/clones, ZERO PyTorch multi-GB model downloads (`HF_HUB_OFFLINE=1`).**
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` ONLY for lightweight CPU PyTorch unit/gradient/determinism verification (`CUDA_VISIBLE_DEVICES=""`), and stdlib/exact-$\mathbb{Q}$ (`fractions.Fraction`) for the exact algebraic invariants!
- Work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door8b_shtuka_reversible_gpu/`.
- All exact-math unit verifiers MUST pass R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s, byte-identical stdout).

---

## Scientific Context (Read Bounded Reference Files First)
Read the relevant sections of:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/NEON_ROUND3B_BEDROCK_PEEL_AND_PROFOUND_UNLOCKS.md` (Section 4 Unlock #3)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door5_axiomatic_forward/DOOR5_AXIOMATIC_SHTUKA_FIRST_REPORT.md` (Section 5B `Axiom-6` LogDet exact-$\mathbb{Q}$ metric solver + Section 5C reversible scale-leg rollout achieving `0` Gram drift across `1,024` steps at `4.00x` fewer scalar ops than dense!)
- Check if Door 3 (`HoloSphere` `CovariantSU2Attention` / orthogonal value transport floor) report exists under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/` (use `ls` / `rg -n` bounded!).

## Core Objective — Braid 4 Verified Operators Into ONE Clean, Kill-Gated, Ready-to-Run RTX 3080 Stage-1 Benchmark
We are turning the **verified pure-math operators** from our Dec 29 Langlands / Shtuka-First campaign into a concrete, compute-multiplying ML architecture primitive — **with ZERO Law-5 smuggling, ZERO shared-norm isolation leaks, and RUTHLESS matched controls + quotient-safe scrambled nulls!**

### 1. Exact Mathematical Layer Architecture (`shtuka_logdet_su2_layer.py`)
Design and implement a clean, modular PyTorch `nn.Module` (`ShtukaLogDetSU2Block`) braiding:
1. **Exact `Axiom-6` LogDet Metric Gauge Calibration ($H^* = A^{-1}$):**
   - Given a batch/channel covariance or SPD metric descriptor $A \succ 0$ (constructed strictly SPD via $A = L L^\top + \epsilon I$ or regularized second-moment Gram matrix), solve the unique LogDet variational optimum $H^* = A^{-1}$ (using Cholesky `torch.linalg.cholesky` / symmetric inverse square-root whitening $A^{-1/2}$ for isometric coordinates!) so that any random orthogonal / invertible channel scramble $P \in O(d)$ (or $P \in \mathrm{SL}_d$) is **EXACTLY cancelled** ($P^\top A P \mapsto P^{-1} H^* P^{-\top}$, giving exact equivariance error $< 10^{-5}$ in fp32 / `0` in exact-$\mathbb{Q}$!).
   - **CRITICAL GUARD (Learned from Door 3 + SpinorFlow Peer Guide):** **NO shared LayerNorm / RMSNorm across isolated or newly-born channels** that breaks one-way isolation or corrupts the exact $O(d)$ / $SU(2)$ metric gauge!
2. **Reversible Scale-Leg Transport (`ShtukaCondition` Piecewise-Constant Band Rollout + Discrete Leg Modifications):**
   - Between discrete "leg" positions $a_1 < \dots < a_m$, transport state $h_t$ by **exact orthogonal / Cayley / $SU(2)$-block Givens rotations** (block-diagonal $2\times 2$ complex / $4\times 4$ real quaternion $SU(2)$ rotors — **exact norm & Gram preservation: $\|h_t\|_2 = \|h_0\|_2$ and $\langle h_t^{(a)}, h_t^{(b)}\rangle = \langle h_0^{(a)}, h_0^{(b)}\rangle$!**), applying sparse discrete **leg modification operators** ONLY at scheduled/gated leg steps $t \in \{a_i\}$ (matching Door 5C's `4.00x` op-sparsity vs dense mixing!).
   - Also implement **Zero-Shock Isometric Width Expansion (`expand_width_zero_shock`)** following the SpinorFlow peer principles (outgoing weights from newly added $SU(2)$ heads initialized to `0`, incoming pathways active at $O(1)$ amplitude — One-Way Active Channels! — guaranteeing $|\Delta \mathcal{L}_0| < 10^{-5}$ and immediate step-1 gradients on new heads, plus Differential-LR parameter groups curing Trap 5 Late-Cosine Birth Tax!).

### 2. Preregistered Stage-1 Benchmark Protocol (`PREREG_DOOR8B_STAGE1.md` + `run_door8b_gpu_bench.py`)
Write a **100% self-contained, single-pass RTX 3080 (8 GiB VRAM) GPU benchmark script** (`run_door8b_gpu_bench.py`) that will be executed in our next idle-GPU slot (wrapped in `host_resource_guard.py --min-mem-gib 12 --require-gpu-idle`, peak VRAM `< 2 GiB`, total wall time `< 8 min`!) testing **FOUR rigorous, adversarial tasks with multi-seed + quotient-safe scrambled nulls**:
- **Task 1 — Long-Horizon Exact Gram-Drift & Equivariance Stress Test ($L \in \{64, 256, 1024, 4096\}$, 5 seeds):**
  - Measure exact Gram-matrix drift $\max_t \|G_t - G_0\|_F / \|G_0\|_F$, random $O(d)$-channel-scramble equivariance error, FLOP count, and CUDA wall-clock throughput (with CUDA events + real NVML power/energy telemetry `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` via `pynvml` / `nvidia-smi` fallback!).
  - **Matched Controls (MANDATORY):**
    1. `dense_residual_rmsnorm`: standard dense linear mixing + RMSNorm at matched width
    2. `matched_op_gauge_control`: same FLOP/op count as our sparse scale-leg transport, WITHOUT exact $SU(2)$/LogDet gauge invariance (expected to blow up Gram drift like Door 5C's `2,136` error!)
    3. `uncalibrated_su2_no_logdet`: $SU(2)$ transport WITHOUT `Axiom-6` LogDet metric gauge calibration (ablation proving LogDet's exact contribution under non-orthogonal / ill-conditioned $\mathrm{SL}_d$ input scrambles!)
    4. `scrambled_leg_null`: quotient-safe scrambled-leg-order / scrambled-input null!
- **Task 2 — Non-Abelian Group Composition / Associative Long-Horizon Extrapolation ($S_4$ or $SO(3)$ / $SU(2)$ sequence composition: train $L_{\text{train}} = 16 \to$ OOD test $L_{\text{test}} \in \{64, 256, 1024\}$, 3 seeds):**
  - Compare `ShtukaLogDetSU2Block` vs matched-parameter `dense_transformer` (with RoPE + RMSNorm) and `matched_op_sparse_mlp` on long-horizon OOD length generalization, throughput (`tok/s`), and peak VRAM!
- **Task 3 — Zero-Shock Online Capacity Expansion ($H=4 \to H=8$ $SU(2)$ heads mid-training) + Differential-LR Birth Schedule vs Naive Freeze & Single-Cosine Trap-5 Control:**
  - Verify $|\Delta \mathcal{L}_0| < 10^{-5}$ at expansion step, immediate step-1 non-zero gradient norm on newly added heads, and test whether Differential-LR cures Trap 5 vs single-cosine control!
- **Task 4 — Exact Preregistered Kill Gates (Honest, Fail-Closed `STAGE1_VERDICT.json`):**
  - **KG-1 (Gram Drift):** `ShtukaLogDetSU2` Gram drift at $L=1024$ must be `< 1e-4` AND at least `100x` tighter than `matched_op_gauge_control`!
  - **KG-2 (Exact $O(d)$ / $\mathrm{SL}_d$ Equivariance):** `Axiom-6` LogDet calibration error under random scrambles must be `< 1e-4` AND strictly beat `uncalibrated_su2_no_logdet` by `>= 100x`!
  - **KG-3 (Compute & Throughput Efficiency):** At matched width/depth on $L=1024$, `ShtukaLogDetSU2` must deliver `>= 2.0x` lower FLOPs AND real measured CUDA wall-clock speedup `> 1.15x` (honestly measured — kill if Python/kernel launch overhead destroys the theoretical FLOP gain!).
  - **KG-4 (OOD Generalization $L=16 \to 1024$):** Must beat matched-param dense Transformer/MLP baseline on $L=256, 1024$ OOD accuracy across 3/3 seeds (with scrambled-input null strictly at chance!).
  - **KG-5 (Zero-Shock Expansion):** $|\Delta \mathcal{L}_0| < 10^{-5}$ with non-zero step-1 new-head gradients.

### 3. CPU-Only Verification & Dry-Run Proof (RUN NOW ON CPU!)
1. Write `verify_door8b_cpu_exact.py` (exact-$\mathbb{Q}$ `fractions.Fraction` verification of Cayley/$SU(2)$ exact orthogonality, LogDet $H^* = A^{-1}$ scramble cancellation, and zero-shock expansion identity; passes R4 3/3 byte-identical, `0` floats, `0` bare `assert`s!).
2. Run `run_door8b_gpu_bench.py --device cpu --smoke` via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES=""`) proving the ENTIRE benchmark pipeline (all 4 tasks, all controls, all kill gates, `STAGE1_VERDICT.json` flush, zero crashes, exact PyTorch backward gradients, zero NaNs!) works end-to-end on CPU right now!
3. Seal `SHA256SUMS` over `PREREG_DOOR8B_STAGE1.md`, `shtuka_logdet_su2_layer.py`, `run_door8b_gpu_bench.py`, and `verify_door8b_cpu_exact.py` so the GPU run is **strictly preregistered** before a single CUDA kernel touches the RTX 3080!

## Deliverable
1. `PREREG_DOOR8B_STAGE1.md`, `shtuka_logdet_su2_layer.py`, `run_door8b_gpu_bench.py`, `verify_door8b_cpu_exact.py`, `SHA256SUMS`, `VERIFICATION.txt`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door8b_shtuka_reversible_gpu/DOOR8B_PREP_AND_CPU_SMOKE_REPORT.md` ending with `# VERDICT: DOOR8B_PREREG_AND_CPU_SMOKE_READY_FOR_GPU`.
