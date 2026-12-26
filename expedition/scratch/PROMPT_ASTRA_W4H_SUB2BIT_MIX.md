# Wave 4H — NEW PARALLEL RESEARCH REPO: `Moissanite-Labs/sub2bit-mix` (Breaking the `<55 PPL` Real-LLM 2.25 bpw Wall via Curvature-Optimal Mixed-Precision `E8` + Zero-LUT AVX-512)

You are an autonomous frontier ML quantization & systems researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Context & Exact Mathematical Unlock from Wave 3T
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3T_E8_2BPW_WALL_DEC11.md` and `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3t-e8-2bpw-wall/ACCURACY.md` (read-only), PLUS `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CARBON_ML_HONE_SILIQUANT_DEC11.md` (read-only).
In Wave 3T on real `SmolLM2-135M` (`210` projections, FP32 = `37.89682` test PPL, `36.90742` val PPL):
- Uniform `Group 64 distilled` (`2.25 bpw`) hit **`87.67` test PPL** (`552.9 tok/s` `4T` linear, `103×` better than `Q2_K`), and `Group 32 small step` (`2.50 bpw`) hit **`82.12` test PPL** — STILL above `55 PPL`!
- **THE EXACT `SOP-25` CAUSE WAVE 3T ISOLATED:** **`down_proj` ALONE added `0.44514` validation nats**, ALREADY exceeding the entire `0.39892`-nat budget needed for `55 PPL`! Meanwhile the other 6 projection families (`q, k, v, o, gate, up`) are far more compressible!

## Mission: Smash Through the `<55 PPL` Wall at `<=2.35 bpw` Average on Real `SmolLM2-135M`!
Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4h-sub2bit-mix` (target new public repo: `Moissanite-Labs/sub2bit-mix`, `CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, ZERO downloads, ZERO pushes/PRs, ZERO tracked model weights `WEIGHTS=0`, keep peak RSS `<1.2 GiB` by streaming layer-by-layer instead of holding duplicate full-model FP32 tensors!).

1. **Exact Disjoint Split Hygiene (Same Pinned Splits as Wave 3T!):**
   - Reuse the EXACT local `SmolLM2-135M` weights and EXACT disjoint `cal` (`3ad26b10`), `val` (`327bcc47`), and STRICTLY HELD-OUT `test` (`1d570a1d`, `4,064` labels, FP32 = `37.89682 PPL`) splits from `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3t-e8-2bpw-wall` (`96` distinct windows, `0` shared 16-token spans!).
   - ALL curvature/sensitivity profiling, Lagrange bit allocation, and scheme tuning MUST use ONLY `cal` + `val`! Pre-register your final Pareto arms with a SHA-256 hash BEFORE scoring `test` ONCE!

2. **Exact Curvature-Optimal Mixed-Precision Bit Allocator (`Lagrange / Water-Filling over Per-Projection Sensitivity`):**
   - Measure per-projection sensitivity $s_j = \Delta \mathcal{L}_{\text{val}, j}(b)$ (and calibration-only diagonal Hessian/Fisher proxy $\operatorname{tr}(H_j \Delta W_j^\top \Delta W_j)$ — test BOTH exact val-oracle AND strictly calibration-only Fisher proxy so you prove generalizability with ZERO val overfitting!) across all `210` projections (`30` layers × `7` projection types).
   - Build a clean multi-tier **Lattice Quantizer Palette** (every single byte accounted for honestly — codewords, scales, signs, headers!):
     - **Tier 1 (`~1.75–2.05 bpw`):** Shifted-`E8` / `Group-64` / `600-cell+8` (`2.00 bpw`) / Zero-LUT `SQ2_E8Y` (`84 B / 256 = 2.625 bpw` or `~2.0 bpw` register-direct coset) for low-sensitivity projections (`k_proj`, `q_proj`, `gate_proj`, `up_proj`, middle layers),
     - **Tier 2 (`~2.25–2.50 bpw`):** `Group 64 distilled` / `Group 32` for medium-sensitivity projections (`o_proj`, `v_proj`),
     - **Tier 3 (`~3.25–4.25 bpw`):** High-precision Zero-LUT `SQ4_E8Y` (`144 B / 256 = 4.50 bpw` from `siliquant#147`!) OR `3-bit` shifted/residual `E8` (`E8 + E8` 2-stage residual!) selectively allocated to **`down_proj` (and high-leverage layers `0, 1, 28, 29`)** via the exact knapsack / Lagrange multiplier solver at budgets **`2.05 bpw`, `2.25 bpw`, `2.50 bpw`, and `2.75 bpw`**!
   - **Pre-Registered Target Gate:** Can strictly-calibration-allocated mixed-precision `E8` break **`<55 PPL` (ideally `<48–52 PPL`, within `1.35×` of `37.90` FP32!)** at **`<= 2.35–2.50 bpw`** average across ALL `210` projections — beating BOTH uniform `Wave 3T` (`87.67` at `2.25 bpw` / `82.12` at `2.50 bpw`) AND equal-byte scalar mixed-precision LDLQ AND `Q2_K` (`9,050.78` at `3.28 bpw`) on `32/32` held-out test windows?! Report ALL favorable AND unfavorable numbers honestly (Law 4)!

3. **Fused Heterogeneous C11 AVX-512 VNNI Runtime (`0-ULP`, `1T/4T/8T` End-to-End Decode):**
   - Build a standalone C11 AVX-512 VNNI mixed-precision inference engine (`gcc -O3 -march=native -Wall -Wextra -Werror`, `ASan+UBSan` clean!) dispatching Tier-1/Tier-2/Tier-3 projections seamlessly with **zero dispatch overhead** (`0` bit mismatches / `0` ULP vs NumPy across `1T` & `8T` multi-token traces!).
   - Benchmark `1T`, `4T`, and `8T` linear + full decode tok/s head-to-head against `Wave 3T` `Group 64 distilled`, `Q2_K`, and `INT2 WS` in the same shuffled run!

4. **`SOP-27` Why-Peeling & R5 Verification:**
   - Peel Layer 1 → Bedrock on WHY `down_proj` dominates quantization KL (`SwiGLU` multiplicative `silu(gate) * up` heavy-tailed input kurtosis + direct residual-stream injection without post-MLP LayerNorm scaling!).
   - `>=30` R5 mutants rejected `100%` across `-I -B`, `-I -O -B`, `-I -B -W error` (zero bare `assert`s!), `3×` byte-identical isolated audits, `SHA256SUMS` PASS.

## Clean Public Hygiene (New Public Repo Ready!)
- Initialize clean Git repo on `main` (`README.md`, `THEORY.md`, `LICENSE` MIT, C11 engine, Python solver/verifiers, `SHA256SUMS`, `WEIGHTS=0`, ZERO pushes).
- ZERO internal IDs (`Wave 4*`, `Wave 3*`, `Track S*`, `SOP-*`, `CS-*`, `LPI-*`, `#7xxx`), ZERO `[REDACTED_SECRET:unix_home_path]` paths in tracked files, ZERO model/vendor names, ZERO secrets.
- Write a concise (`<=30`-line) executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4H_SUB2BIT_MIX_DEC11.md` with repo path, commit SHA, prereg SHA-256, held-out test + val PPL & `bpw` Pareto table (vs FP32 `37.90`, uniform `87.67/82.12`, equal-byte scalar mixed-precision, `Q2_K` `9,050.78`), C11 `1T/4T/8T` linear/full tok/s, `0-ULP` + ASan/UBSan + mutant count, peak RSS, and `SHA256SUMS` digest.
