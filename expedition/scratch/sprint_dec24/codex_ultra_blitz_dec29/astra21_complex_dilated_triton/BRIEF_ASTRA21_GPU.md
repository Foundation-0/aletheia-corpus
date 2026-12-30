# ASTRA-21 GPU Strike: 1-Launch Complex/Spinor Causal Dilated Resolvent Kernel (E1 x E2 Braid) vs KV-Cached Causal Transformer

**Context & Motivation (SOP-25 Inversion + SOP-22b Braid):**
In `../astra18_triton_lfm3_graph/` (`ASTRA18_GPU_REPORT.md`, `triton_dilated_solve.py`, `e1.py`, `e2.py`), two key empirical facts emerged:
1. **E1:** Dilated Triton causal solves beat a matched causal Transformer on **12/12 test NLL comparisons** on WikiText-2 (`-0.0258` to `-0.0691` nats at `T=64..512`), but lost on wall-clock speed (`19.65` vs `10.41 ms/step`) and energy (`1,599` vs `3,218 tok/J`) **only** because `e1.py` ran **24 outer Crank-Nicolson steps per direction** (96 forward + 96 backward launches/step) AND kept full $O(T^2)$ causal attention alongside it.
2. **E2:** Adding paired $2\times 2$ skew-symmetric coupling ($a_t I + b_t J$, $J^2 = -I$) enabled exact `mod-32` long-range oscillator generalization, and the analytic $2\times 2$ inverse $(aI - bJ)/(a^2+b^2)$ beat iterative adaptive solvers in speed and `tok/J` on 3/3 seeds.

**The Exact Mathematical Unification (1-Launch Complex/Spinor Dilated Resolvent):**
Pair adjacent channels into complex spinors $z_t = x_t + i y_t \in \mathbb{C}^{C/2}$. A damped, rotary causal dilated resolvent at delay $d$:
$$(a_t + i \omega_t) z_t - (b_t e^{i\phi_t}) z_{t-d} = r_t \iff z_t = w_t z_{t-d} + v_t, \quad w_t = \rho_t e^{i\theta_t} \in \mathbb{C}, \; |\rho_t| < 1$$
is **simultaneously**:
- The exact **1-launch** inverse of a causal dilated bidiagonal M-matrix + paired $2\times 2$ skew-symmetric rotary operator (eliminating ALL 24 outer Crank-Nicolson iterations AND keeping exact phase rotation for long-range oscillators!),
- Associative under complex affine composition $(w_2, v_2) \circ (w_1, v_1) = (w_2 w_1, w_2 v_1 + v_2)$ — solvable in **1 single spill-free Triton forward launch + 1 single spill-free Triton VJP launch** (`0` register spills, `0` shared-memory bytes),
- Decodable autoregressively in **$O(1)$ work and $O(d_{\max} C)$ memory per token** via a fixed ring buffer (zero quadratic prefix recomputation, zero growing KV cache!).

## Strict Execution & Host-Guard Protocol
- **GPU Exclusive Lock:** Wrap EVERY GPU script with:
  `time env CUDA_VISIBLE_DEVICES=0 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script.py>`
- **Preregister FIRST:** Before ANY GPU run, inspect `../astra18_triton_lfm3_graph/{triton_dilated_solve.py,e1.py,e2.py}`, then write `PREREGISTRATION.json` (with exact SHA-256 hash recorded in the final report) defining ALL architectures, matched parameter counts, dataset splits, seeds (3 fresh seeds), and falsifiable PASS/FAIL kill gates.
- **No bare `assert` statements anywhere** (use explicit `if not ...: raise RuntimeError(...)`).
- **NVML Telemetry:** Measure real `pynvml` board power/energy (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`), and clean GPU memory (`memory_allocated() == 0`, `nvidia-smi < 50 MiB`) at exit of every GPU worker.

## Required Experiments & Unassailable Baselines
1. **Part A — Exact Spill-Free Complex/Spinor Dilated Scan Triton Kernel (`triton_complex_dilated_scan.py`):**
   - Implement exact forward + exact analytic VJP (with respect to real/imag parts of `v`, `w` — or equivalently `(a, omega, b, phi, r)`) in Triton 3.9.0 using warp-level associative complex affine scan (`1` forward launch, `1` backward launch).
   - Verify against an independent **FP64 dense linear-algebra + autograd reference** AND a **zero-shared-code pure-Python/NumPy CPU replay** across $T \in \{64, 128, 256, 512, 1024\}$ and $d \in \{1, 2, 4, 8, 16, 32\}$.
   - Kill gate: max relative $\infty$-error $< 10^{-5}$ forward, $< 10^{-4}$ on all VJP inputs, AND `0` register spills + `0` shared-memory bytes across ALL compiled forward & backward kernels.
   - Also verify **exact step-by-step equivalence** between the batch parallel Triton scan and the **$O(1)$ ring-buffer autoregressive decode step** (max abs diff $< 10^{-5}$ across full sequence rollout).

2. **Part B — Matched Attention-Replacement & Hybrid Race on WikiText-2 + `mod-32` Oscillators (3 fresh seeds):**
   Compare 4 **strictly parameter-matched** (within $\pm 1\%$) models with identical initializations/embeddings and identical training/val/test batches across context lengths $T \in \{64, 128, 256, 512, 1024\}$:
   - **Arm 1 (`CausalAttn-SDPA`):** Strong standard pre-norm causal Transformer using PyTorch Flash/SDPA attention (`F.scaled_dot_product_attention(..., is_causal=True)`) + RoPE + SiLU MLP, AND **true KV-cached incremental decode** (NO strawman prefix recomputation!).
   - **Arm 2 (`RealDilated-1Step`):** Attention-free (pure dilated resolvent replacing attention!) real-valued 1-launch multi-scale dilated resolvent bank ($d \in \{1, 2, 4, 8, 16, 32\}$ across heads/layers) + SiLU MLP + $O(1)$ ring-buffer decode.
   - **Arm 3 (`ComplexSpinor-1Step`):** Attention-free (pure complex/spinor dilated resolvent replacing attention!) 1-launch multi-scale complex rotary dilated resolvent bank ($w_t = \rho_t e^{i\theta_t}$, $|\rho_t| < 1$, $d \in \{1, 2, 4, 8, 16, 32\}$) + SiLU MLP + $O(1)$ ring-buffer decode.
   - **Arm 4 (`Hybrid-Spinor+LocalAttn`):** 3 layers of `ComplexSpinor-1Step` + 1 layer of causal SDPA (or 2+2 hybrid) at identical parameter budget, with $O(1)$ ring buffer on spinor layers + KV cache on the single attention layer.
   - Evaluate on BOTH:
     * **WikiText-2 byte LM** (`T = 64, 128, 256, 512, 1024`, test NLL, training `ms/step`, training `tok/J`, **KV-cached vs ring-buffer decode `ms/byte` and decode `tok/J`** at `T=512` and `T=1024`), AND
     * **Joint WikiText-2 + `mod-32` long-range oscillator task** (train at `T=64`, test length-extrapolation at `T=64, 128, 256, 512`, testing whether `ComplexSpinor-1Step` unlocks `mod-32` extrapolation that `RealDilated-1Step` and `CausalAttn-SDPA` fail on!).

3. **Part C — Independent CPU Audit, `3x R4` Parity & Negative-Control Mutation Suite:**
   - Write an independent CPU verification script `verify_astra21_audit.py` (zero shared code with training scripts) that checks all preregistered SHA-256 hashes, raw per-seed CSVs, exact complex-scan recurrence replay, ring-buffer parity, and unrounded decision verdicts.
   - Run `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_astra21_audit.py` AND a negative-control mutation suite (at least 100 targeted mutations covering kernel sign/conjugation flips, ring-buffer off-by-one, verdict inversions, CSV perturbations, and preregistration tampering — target `100%` kill rate, `0` survivors).

## Deliverables in Working Directory
- `PREREGISTRATION.json`
- `triton_complex_dilated_scan.py`
- Experiment scripts + raw per-seed CSVs/JSONs (`NUM.json`, `E_WIKI.csv`, `E_OSC.csv`, `DECODE.csv`, `NVML.json`, `VERDICTS.json`)
- `verify_astra21_audit.py`
- `ASTRA21_GPU_REPORT.md` (strictly honest verdicts — if `CausalAttn-SDPA` still wins on any metric or length, state it plainly without spin; report exact crossover length $T^*$ if one exists, exact NVML energy numbers, and exact pass/fail table against `PREREGISTRATION.json`).
