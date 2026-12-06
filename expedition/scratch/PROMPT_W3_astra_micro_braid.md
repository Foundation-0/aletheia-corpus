# Mission W3: Weight-Space-Programmed Micro-Specialist (`NanoCast` x `ProbFormer Eq.(33)` x `HBRI` Braid, `SOP-22b`)

You are operating as `GPT-6.2 Astra` + `SWE-2.1` (`fusion`) inside `$HOME/Projects/expedition/studies/astra_weight_space_dec05/`.

## Strict Constraints (Fail-Closed)
- **EXCLUSIVE FILE OWNERSHIP (create/edit ONLY these files in CWD):**
  - `w3_micro_braid.py`
  - `test_w3_micro_braid.py`
  - `w3_results.json`
  - DO NOT touch any `w1_*`, `w2_*`, `HALO_*`, `*.lean`, `lake*`, or `lean-toolchain` files!
- **CPU-only (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`), `<500 MiB` RAM, `<5M` params (target `<250K` params so runtime is fast `<15s` on CPU!), `$0.00` spend.** Use `$HOME/.venvs/aletheia-gpu/bin/python3` (`numpy`, `torch`).
- **Zero bare `assert` statements** anywhere in Python code (use explicit `if not cond: raise ValueError(...)` / `require_ok(...)` in scripts, and `self.assertEqual` / `self.assertTrue` inside `unittest.TestCase`).
- **Zero host-path literals** (NEVER write `[REDACTED_SECRET:unix_home_path]` anywhere in code, comments, or JSON).
- **Zero `__pycache__` / `.pyc`**, **LF line endings only** (`\n`, zero `\r`).
- **`3x -I` bit-exact determinism**: running `w3_micro_braid.py --check` under `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `-I -O -B`, and `-I -B -W error` (with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, deterministic CPU seeds, `torch.use_deterministic_algorithms(True)`, `torch.set_num_threads(1)`) MUST produce `0 B` stderr and **bit-identical** canonical JSON output matching `w3_results.json`.
- **`test_w3_micro_braid.py`** MUST run cleanly standalone under `-I -B`, `-I -O -B`, and `-I -B -W error` (load `w3_micro_braid.py` via `importlib.util.spec_from_file_location` with `sys.modules[name] = mod` BEFORE `exec_module`).

## Portal Context (`NanoCast-40M` x `ProbFormer Eq.(33)` x `HBRI`)
From `$HOME/Projects/expedition/scratch/NANOCAST_PROBFORMER_REPORT.md`:
1. **`NanoCast` Specialization Principles (`P1..P6`):**
   - Positive-index circular longitude wrap + $180^\circ$ antipodal across-pole shift (`sphere_pad_v2`) on spherical equiangular lat-lon grids; exact spherical-band cosine area quadrature weights (`weatherbench_lat_weights`, mean == `1.0`).
   - Zero-parameter analytic exogenous forcing (e.g., $\sin(\text{lat}), \cos(\text{lat})$, analytic harmonic/solar forcing) + physical centering + residual tendency head scaled by `diff_std` with **zero-init persistence** (`max |next - cur| == 0.0` at init).
   - Coarsened bottleneck global self-attention over compact tokens (keeping $O(N^2)$ tiny!).
2. **`ProbFormer` `Eq.(33)` Defect & Exact Shift-Invariant Fix:**
   - Original `ProbFormer` `Eq.(33)` (`avc @ v^2`, where $u^A_{ij} = a_{ij}^2(\sum_m a_{im}^2 u^S_{im} + (1 - 2a_{ij}) u^S_{ij})$) omits off-diagonal negative softmax covariances $\mathrm{Cov}(a_{ij}, a_{im})$ ($j \neq m$), violating partition of unity $\sum_j a_{ij} \equiv 1$!
   - Under constant value shift $v_j \mapsto v_j + c$, true attention output variance is **strictly invariant** (and identically `0` when $v_j \equiv c, u^V = 0$), whereas un-shifted `Eq.(33)` blows up by `43x–370x`!
   - **Exact Fix (`Centered + Q/K-Factorized Jacobian`):**
     - Centered key-variance term: $w_{ij} = a_{ij}^2 u^S_{K,ij}$, $\sum_j w_{ij} (v_j - \mathrm{out}_i)^2 = (w v^{\odot 2}) - 2\,\mathrm{out}_i \odot (w v) + \mathrm{out}_i^{\odot 2} \sum_j w_{ij}$ (exact `0` shift bias, $O(Q \cdot K \cdot D)$!).
     - Exact shared-query covariance term: $J_{Q,i} = d_h^{-1/2} \sum_j a_{ij} (v_j - \mathrm{out}_i) (k_j - \bar{k}_i)^\top = d_h^{-1/2} \mathrm{Cov}_{j \sim a_i}(v_j, k_j)$, contributing $\sum_r (J_{Q,i,d,r})^2 u^Q_{i,r}$ — eliminating BOTH constant-shift blowup AND shared-$q_i$ logit correlation error without $N \times N$ materialization!
     - Value variance propagation: $(a_i^{\odot 2}) u^V$.
3. **`HBRI` Read-Observability Projection:**
   - Project bottleneck representations through the read-observability projector $\Pi_{\text{read}}$ onto $\operatorname{Im}(\Omega_{\text{read}})$ so high-variance read-null nuisance channels $n \in \ker(\Omega_{\text{read}})$ cannot corrupt either the predicted field tendency OR the propagated `ProbFormer` uncertainty variance!

## Scientific & Mathematical Objective
Design, implement, and rigorously benchmark a **Weight-Space-Programmed Spherical Micro-Specialist** (`w3_micro_braid.py`) that braids `NanoCast` weight-space symmetry programming + exact shift-invariant `ProbFormer` `Eq.(33)` variance propagation + `HBRI` read-observability filtering under **`SOP-22b` (explicit destructive-interference check!)**:

1. **Exact-$\mathbb{Q}$ (`fractions.Fraction`) 0-Shared-Code Oracle:**
   - Independently verify in pure `fractions.Fraction` (zero floats, zero shared code):
     - Exact shift invariance of centered + $Q/K$-factorized attention variance: for arbitrary rational $a_i$ with $\sum_j a_{ij} = 1$, arbitrary rational $v_j$, and arbitrary constant shift $c \in \mathbb{Q}$, $\mathrm{Var}_{\text{fixed}}(v + c\mathbf{1}) - \mathrm{Var}_{\text{fixed}}(v) = \text{Fraction}(0)$ identically, AND when $v_j \equiv c, u^V = 0$, $\mathrm{Var}_{\text{fixed}} = \text{Fraction}(0)$ whereas $\mathrm{Var}_{\text{Eq33}} > 0$!
     - Exact `HBRI` read-null invariance of BOTH mean prediction AND propagated variance: injecting any $n \in \ker(\Omega_{\text{read}})$ with arbitrary variance $u^{\text{null}} > 0$ produces `Fraction(0)` change in observable readout mean and variance!
     - Exact spherical-band quadrature sum normalization (`sum(w_lat) / n_lat == Fraction(1)`) and antipodal pole-shift involution (`shift_180(shift_180(x)) == x`).

2. **Weight-Space-Programmed Micro-Specialist Architecture (`<250K` params, CPU PyTorch + NumPy):**
   - Domain task: **Spherical Advection-Diffusion + Exogenous Solar-Forcing Field Forecasting with Calibrated Uncertainty Spread under Value-Offset Shifts and Read-Null Nuisance** on a compact equiangular sphere grid (e.g., `H=16, W=32`, coarsened bottleneck `4x8 = 32` global attention tokens, `C_prog=4` prognostic fields + `C_nuis=4` adversarial read-null nuisance channels + `C_forc=4` analytic exogenous forcing channels).
   - **Weight-Space Programming (Zero Random-Init Blindness!):**
     - Directly program exact spherical discrete derivative / Laplacian stencil kernels (`sphere_pad_v2` positive-index longitude wrap + $180^\circ$ antipodal pole shift) and exact zonal/meridional Fourier-Legendre harmonic basis weights into frozen/initial encoder & stem convolution filters (NO random-init blind learning of spherical geometry!).
     - Directly program exact `diff_std`-scaled persistence residual head (`zero-init` innovation residual so `max |next - cur| == 0.0` at init, plus lightweight closed-form ridge/least-squares or few-step deterministic fine-tuning of residual innovation coefficients on strictly separated train trajectories, evaluated on held-out OOD trajectories!).
     - Directly wire the **fixed shift-invariant centered + $Q/K$-factorized `ProbFormer` shadow variance stream** through the bottleneck attention + linear layers (with exact Monte Carlo verification `>= 10,000` float64 samples verifying mean variance ratio $\approx 1.00$ vs `Eq.(33)`'s massive constant-shift blowup!).
     - Directly wire the **`HBRI` read-observability projector** $\Pi_{\text{read}}$ into the bottleneck attention & variance propagation stream so `C_nuis` read-null nuisance (both mean spikes and huge nuisance variance!) is strictly annihilated!

3. **Full `SOP-22b` Braid & Destructive-Interference Verification Matrix:**
   Evaluate ALL `8` arms on held-out OOD spherical trajectories (multiple held-out seeds, with non-zero field offsets $v + c$ AND injected read-null nuisance + input noise):
   - `B0_random_eq33`: Matched random-init weights + buggy un-shifted `ProbFormer Eq.(33)` + no `HBRI`
   - `A1_ws_nanocast`: Weight-space-programmed spherical/harmonic stencils + persistence init only (buggy Eq.33, no HBRI)
   - `A2_fixed_eq33`: Random-init + fixed shift-invariant `ProbFormer` variance only (no WS stencils, no HBRI)
   - `A3_hbri_obs`: Random-init + `HBRI` read-observability gate only (buggy Eq.33, no WS stencils)
   - `P12_ws_eq33`: `A1 + A2`
   - `P13_ws_hbri`: `A1 + A3`
   - `P23_eq33_hbri`: `A2 + A3`
   - `FULL_BRAID`: `A1 + A2 + A3` (Weight-Space NanoCast + Fixed Eq.(33) + HBRI Read-Observability)
   - Measure across all arms:
     1. **Forecast Skill (Lat-Weighted RMSE on held-out OOD trajectories)**
     2. **Shift-Invariance Variance Error** (`max |Var(V+c) - Var(V)|` at $c = 10.0$ and $c = 50.0$)
     3. **Spread Calibration vs Float64 Monte Carlo** (`mean_ratio`, `max_rel_err`, empirical 1-sigma/2-sigma coverage & NLL)
     4. **Read-Null Nuisance Invariance** (mean & variance drift under `100x` nuisance injection in $\ker(\Omega_{\text{read}})$)
     5. **Explicit `SOP-22b` Destructive-Interference Verdict**: check programmatically whether `FULL_BRAID` matches or beats every single-pillar and pairwise arm across all 4 axes without degradation!

4. **R5 Negative Controls (`>= 6` fail-closed checks with named error codes):**
   1. Smuggling un-shifted `Eq.(33)` under the fixed-variance flag MUST fail shift-invariance gate,
   2. Breaking `sphere_pad_v2` antipodal pole shift (e.g., omitting `180°` roll) MUST fail spherical topology gate,
   3. Non-zero residual persistence head init MUST fail `zero_init_persistence` gate,
   4. Misspecified `Omega_read` (not annihilating `C_nuis`) MUST fail HBRI nuisance-invariance gate,
   5. Unnormalized `lat_weights` (`mean != 1.0`) MUST fail quadrature gate,
   6. Negative input variance `u < 0` or `NaN/Inf` tensor MUST fail closed immediately.

## Verification Before Finishing
1. Run `w3_micro_braid.py --write-json w3_results.json` and `w3_micro_braid.py --check` under all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) using `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, verifying `0 B` stderr and bit-identical SHA-256 across all 3 runs.
2. Run `test_w3_micro_braid.py -v` under all 3 isolated Python modes.
3. Confirm `<5M` params, `<500 MiB` peak RSS, zero `__pycache__`, zero bare `assert`s, zero `/home/` strings, LF-only UTF-8.
4. Output a concise factual summary of exact-$\mathbb{Q}$ oracle results, Monte Carlo calibration, full `SOP-22b` 8-arm braid table, R5 controls, and file SHA-256s.
