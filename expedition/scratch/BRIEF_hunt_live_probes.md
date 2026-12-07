# Brief: Zero-Cost Live Kill-Gate Feasibility Probes (Moonshot Truth Testing)

**Role:** Empirical Falsification & Exact-Math Probe Engineer (`hunt-live-probes`)
**Output:** `$HOME/Projects/expedition/scratch/HUNT_LIVE_PROBES.md`
**Scratch Scripts:** `$HOME/Projects/expedition/scratch/probe_l20_wm_dnu.py` & `$HOME/Projects/expedition/scratch/probe_fp4_cayley_bent4.py`

## Mission
Before betting a single dollar of cloud compute on acquisition-grade moonshots, run **TWO fast, honest, `$0`-cost local-CPU mathematical kill-gate probes** (strict Laws 2, 3, 4, 5 — report FALSIFIED immediately if a hypothesis fails!).

## Probe 1 — `EXP-GAUGESHADOW-WM-DNU` (Real Frozen H200 `Gemma-4-31B-it` Data!)
- Locate the frozen H200 artifacts / receipts / telemetry in `$HOME/Projects/expedition/studies/halo_loom_creative_prime/` (inspect directory first, slice `<=120L`, NO huge dumps).
- Check exactly what raw per-layer / per-head / LoRA / activation / singular-value / cosine data was saved for the benign `L20` anomaly (`signed_cone_cos = -0.087/-0.099`) AND the `3/3` real H200 adversarial adapters (`truss_16x32` handoff failure `cos=-0.479`).
- **If raw update matrices or layer spectra exist on disk:** test cleanly whether:
  1. **Crouzeix-Palencia Numerical Range radius `w(M)` (`C = 1 + sqrt(2)`)** (`P415`) vs spectral norm `||M||_2` (non-normality ratio `w(M)/||M||_2` or numerical-range alignment)
  2. **Local single-place `GL(n)` Plücker wedge ratio `d_∞(ξ)`** (`P416`: scale-/basis-invariant wedge volume ratio across singular subspaces)
  3. **Exact `O(d)`/`GL(n)` gauge-invariant Frobenius/Grassmann principal-angle shadow**
  resolves the benign `L20` false-rejection **while preserving `100%` (`3/3`) real adversarial rejection (`0%` false-accept)** — vs matched random/sign-flipped nulls!
- **If only summary scalars (not raw `L20` matrices) were saved on disk:** report that honestly (`DATA_SCOPE_LIMIT`!), construct an exact synthetic non-normal LoRA/update stress test reproducing `cos=-0.087/-0.099` under exact gauge rotation (`RMSNorm` rescaling + non-normal shear) vs adversarial rank-collapse, and specify the exact 20-line telemetry hook needed on H200/Brev to capture full `L20` update factors!

## Probe 2 — Master-Weight-Free `NVFP4` + `bent_4` + Cayley Orthogonal + `int64` Deterministic Training Oracle (`$0` CPU!)
- Build a clean, deterministic, zero-GPU Python/NumPy (`python3 -I -B`) exact feasibility benchmark (`probe_fp4_cayley_bent4.py`) on a non-trivial synthetic task (e.g. 2-layer MLP / multi-head attention block with heavy-tailed outlier features + `NVFP4` E2M1 block-scaled quantization `block=16` with `FP8 E4M3` scale factors, matching Blackwell `NVFP4` format!).
- Compare 5 arms across multiple seeds (`seeds=0..4`, zero cherry-picking):
  1. `FP32` reference baseline (master weights)
  2. `Naive NVFP4` (no master weights, round-to-nearest)
  3. `NVFP4 + Stochastic Rounding (SR)` (no master weights — standard industry baseline!)
  4. `NVFP4 + bent_4 (RM(1,4) Walsh-Hadamard) + SR` (no master weights — tests pure `bent_4` outlier spreading!)
  5. `NVFP4 + bent_4 + Cayley SO(d)/Stiefel orthogonal update + int64 bounded error-feedback` (tests whether our full `P415`+`cave#38`+`holoemit` stack beats industry `NVFP4+SR` on master-weight-free convergence AND bit-exact reproducibility across batch reduction orders!).
- **Honest Kill Gates:**
  - Does Arm 4 or Arm 5 strictly beat `NVFP4+SR` (Arm 3) across `>=4/5` seeds on final loss AND gradient/weight drift?
  - Does `int64` `O(log|G|)` fixed-point reduction achieve **`0` ULP variance (`exact bit-identical`)** across arbitrary batch/row permutations whereas FP32/BF16 drifts?
  - Measure exact `memory_bytes_per_param` (be 100% honest about any `int64`/EF state overhead: if EF adds 16–32 bits/param, flag immediately whether it actually eliminates master weights or just relocates bits — **ZERO hiding of hidden state!**).

## Constraints
- Strict CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero local GPU touch (`K-06`), `<220K` context, clean scripts passing `python3 -I -B` (`0` bare `assert`s, `0` warnings).
- Compute `sha256sum` of `$HOME/Projects/expedition/scratch/HUNT_LIVE_PROBES.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `[done]` with path, SHA-256, and honest PASS/PARTIAL/FALSIFIED outcomes of Probe 1 & Probe 2) + `swarm_wait(since=6263)` in the same turn.
