# Wave 3T — Cracking the Real-LLM 2-Bit `E8` Wall on `SmolLM2-135M` (`SOP-25` + `SOP-27` Peel of Wave 3I)

You are an autonomous frontier ML systems & quantization researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25 Expectation-Mismatch Inversion, SOP-27 Recursive "Why?" Peeling).

## Context & Problem
Read `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3i-rht-e8-llm` (commit `bea8c3c660635a4ee299f2652f7f58a27dc16202`, read-only) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3I_RHT_E8_LLM_DEC11.md` (read-only).
In Wave 3I, on real `SmolLM2-135M` (all `210` linear projections, `32 × 128` test windows = `4,064` labels, FP32 baseline `37.89682 PPL`, CPU-only, zero downloads):
- Right `H128` `E15` + 8-col LDLQ (`1.921875 bpw`) achieved **`179.57 PPL`** (`FP32` act) / **`181.12`** (`A8`) — crushing raw `E15` (`679.41`, `3.78×`) and `Q2_K` (`9,050.78`, `50.40×`) on `32/32` windows, with an adaptive persistent-`pthreads` C11 AVX-512 VNNI engine hitting `127–223` linear tok/s.
- **HOWEVER:** `179.57 PPL` is still **`4.74×` FP32 (`+141.67 PPL`)**, AND full `8T` inference (`59.47 tok/s` for `H128 E15 G`) still trails `INT2 WS` (`92.80`) and `Q2_K` (`72.65`).

## Mission: Apply SOP-25 + SOP-27 to Break Both Walls Simultaneously (Honest Held-Out Evaluation!)
Build a standalone, clean local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3t-e8-2bpw-wall` using ONLY the locally cached `SmolLM2-135M` weights and pinned datasets (check `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3i-rht-e8-llm/results/inputs.json` for exact local paths; **ZERO network downloads, `HF_HUB_OFFLINE=1`, `CUDA_VISIBLE_DEVICES=""`, CPU only, keep peak RSS `<2.0 GiB`**).

### Part 1 — Honest Data Hygiene (NO Overfitting to the 32 Test Windows!)
- Keep Wave 3I's exact 32 test windows (`1d570a1d…`) as a **STRICTLY HELD-OUT FINAL TEST SET** (evaluate ONLY your pre-registered final candidate arms on it at the end!).
- Create a **DISJOINT validation split** (e.g., 32 separate windows from the local corpus disjoint from both calibration `3ad26b10…` and test `1d570a1d…`) for ALL diagnostic ablations, sensitivity sweeps, and architecture selection! (Check exact SHA-256 disjointness in code!)

### Part 2 — Exact Layer-by-Layer & Obstruction Tomography (`SOP-25` + `SOP-27`)
Diagnose **WHY** `Right H128 E15` (`1.92 bpw`) sits at `179.57 PPL` instead of `<55 PPL`:
1. **Layer/Projection Attribution:** Quantize ONE projection/layer group at a time (or cumulative sensitivity by `q_proj`, `k_proj`, `v_proj`, `o_proj`, `gate_proj`, `up_proj`, `down_proj`, early layers `0..3` vs middle vs late layers `26..29`) to measure exact per-projection $\Delta\text{PPL}$ and $\Delta\text{KL}$ on the validation split!
2. **Codebook/Lattice Geometry Diagnosis:** Separate the error budget into:
   - (a) **Radius/Shell Clipping Error** (`E15` has only 15 nonzero shells / finite radius! What happens when heavy-tailed rotated blocks clip against `E15`'s max shell vs a **256-codeword `E8P` / 2-bit multi-radius `E8` shell table / `E8` + 1-bit sign-scale or `E8` nested lattice `E8/2E8` or `E8` residual**?),
   - (b) **LDLQ Block/Feedback Error** (8-col LDLQ vs full-block / `64`-col / full-row `Cholesky-LDLQ` with `PC-WSC` Wishart regularization $H_a = H + a I$ tuned per projection from condition number $\kappa(H)$ — exact closed-form or principled rule, NOT test-set peeking!),
   - (c) **Salient-Channel / High-Leverage Outlier Error** (does keeping `0.5%–2%` salient columns or `2`-stage residual on the top-$k$ leverage projections — e.g., `down_proj` / `v_proj` / layer `0` — collapse PPL dramatically at only `+0.08..0.25 bpw`?),
   - (d) **Two-Sided Hadamard vs Output-Side Rotation & Per-Block Scale Granularity** (group-64 vs row scales, joint scale-codeword coordinate descent / 2-pass LDLQ, FP16/BF16 scale packing overhead in exact `bpw`!).
3. **Peel to Bedrock (`SOP-27`):** Identify the exact mathematical reason behind the dominant error term (e.g., exact rate-distortion gap $D_{\text{clip}}$ vs $D_{\text{voronoi}}$ vs inter-layer Hessian compounding) and state it cleanly as a quantitative law verified on the validation set.

### Part 3 — Construct & Verify the Breakthrough `~2.0–2.3 bpw` Scheme + Fast C11 AVX-512 VNNI Kernel
1. **Pre-register** (on the validation split BEFORE touching the held-out 32 test windows!) a clean Pareto ladder of `4–6` schemes spanning **`~1.92 bpw` to `~2.50 bpw`** (strictly accounting for ALL bytes: codewords, scales, signs, outlier indices/values, headers — zero hidden metadata!), plus matched equal-byte scalar/RTN/LDLQ and `Q2_K` baselines!
2. **Final Held-Out Test Evaluation:** Evaluate the pre-registered ladder ONCE on Wave 3I's exact held-out `32 × 128` test set (`4,064` tokens, FP32 = `37.89682 PPL`) AND on the disjoint validation set (`2×` splits for out-of-sample confidence!). Report exact PPL, paired win rate (`?/32` windows), bits-per-weight (exact linear + total bytes), and OOD activation MSE — **including every negative or Pareto-dominated result honestly!**
3. **C11 AVX-512 VNNI Kernel & 8T Scaling:**
   - Profile WHY `8T` full tok/s in Wave 3I was `59.47` vs `INT2 WS` `92.80` (is it `H128` transform overhead, LUT gather / decode latency, false sharing, or L1/L2 cache thrashing across the 8 threads?).
   - Engineer a fused C11 AVX-512 / VNNI decode+dot kernel for your winning `E8`/lattice scheme (keeping `0` bit mismatches / `0` ULP vs NumPy reference on 1T & 8T multi-token traces, ASan+UBSan clean!), and benchmark `1T`, `4T`, and `8T` full + linear tok/s head-to-head in the same run against Wave 3I's `H128 E15 G`, `INT2 WS`, and `Q2_K`!

## Strict Engineering, Verification & Host Hygiene Rules
- **CPU ONLY (`CUDA_VISIBLE_DEVICES=""`), `HF_HUB_OFFLINE=1`, ZERO downloads, peak RSS `<2.0 GiB`.**
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (NumPy/PyTorch/SciPy) if needed, or system Python + C11 (`gcc -O3 -march=native`).
- **Verification (R1–R5):**
  - Zero bare `assert`s in Python verification scripts.
  - Exact 0-ULP / bit-exact parity between Python reference and C11 (1T & 8T).
  - ASan+UBSan clean on C11 test harness.
  - `>=20` R5 structural mutants (`100%` kill rate) verified under `-I -B`, `-I -O -B`, and `-I -B -W error`.
  - `3×` isolated verification determinism check + `SHA256SUMS` (`sha256sum -c SHA256SUMS`).
- **Clean Public Hygiene:**
  - Do NOT push to GitHub, do NOT commit model weights (`.safetensors`/`.bin`/`.gguf`), do NOT touch other repos.
  - Keep ALL tracked files in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3t-e8-2bpw-wall` clean of internal IDs (`Track S*`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `Wave 3*`, `#7xxx`), host home paths (`[REDACTED_SECRET:unix_home_path]`), and model/vendor names — ready for direct PR accrual into `Moissanite-Labs/siliquant` / `silikernels`.
- **Executive Receipt:**
  - Write a concise (`<=32` lines) executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3T_E8_2BPW_WALL_DEC11.md` with repo path, commit SHA, exact held-out test + disjoint val PPL & `bpw` Pareto table (vs FP32 `37.89682`, Wave 3I `179.57`, `Q2_K` `9,050.78`), root-cause error breakdown, C11 `1T/4T/8T` linear & full tok/s vs `INT2 WS` & `Q2_K`, `0-ULP` + ASan/UBSan + mutant kill rate + `SHA256SUMS` digest.
