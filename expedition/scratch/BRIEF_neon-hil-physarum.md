# Pioneer Brief: EXP-Q126 Arm 2 — Hardware-in-the-Loop (HIL) Physarum Conductance-ES Through Real Silicon Cliffs

## Mission & Scientific Frontier
Standard gradient descent (SGD/Backprop) CANNOT natively optimize along real silicon's path of least resistance because hardware impedance is **discontinuous and non-differentiable**:
- Crossing `L1d` (`48 KiB → 49 KiB`) causes an abrupt `~2×` memory cliff; crossing `L2` (`1.28 MiB → 1.3 MiB`) causes a `~2.6×` cliff.
- Switching blocks between `INT8`, `4-bit`, `2-bit vpshufb`, and `1-bit XNOR` kernels, or pruning channels to exact SIMD-vector multiples (`8`/`32`), is discrete and non-differentiable.
- Real `CLOCK_MONOTONIC_RAW` nanoseconds on live silicon are a black-box physical measurement!

In EXP-Q125 Arm 3, we proved **Physarum Conductance-Guided Anisotropic ES** is strictly zeroth-order and cuts forward queries by `53%–69%`. Your pioneer mission is to test the breakthrough unification:
**Can Hardware-in-the-Loop (HIL) Physarum Conductance-ES directly co-evolve model weights + discrete per-block precision/channel-width knobs against REAL MEASURED C11 AVX2 NANOSECONDS (`Loss + λ · Real_Silicon_ns`), physically *feeling* `L1d/L2` cache cliffs and SIMD boundaries via reflected back-pressure and beating FLOP-proxy optimization & isotropic ES?!**

## Workspace & Strict Hygiene Rules
- Code & reports directory: `$HOME/Projects/expedition/track-s258-silicon-conductive-medium/arm2_hil_physarum/`
- Compiled `.so` & sanitizer binaries ONLY under: `$HOME/hf-releases/s258-silicon-conductive-medium/arm2/` (**ZERO `.so`/ELF/weights/`.pyc`/`.npy`/`.npz`/`.pt` inside `$HOME/Projects/expedition/`!**)
- **CPU-only** (`CUDA_VISIBLE_DEVICES=""`, `<400 MiB` RAM; core-pinned to core 1 via `os.sched_setaffinity(0, {1})` to avoid interference with Arm 1 on core 0!).
- Inspect `$HOME/Projects/expedition/track-s257-resistance-model-opt/arm3_physarum_es/physarum_es.py` (for `BudgetedObjective` zero-unbudgeted-evals discipline!) and real `Track S254` `M5`/`M6` datasets under `track-s254-aletheia-micromodels/` (read-only!).

## Required Deliverables
1. **`hil_silicon_engine.c`** (compiled to `$HOME/hf-releases/s258-silicon-conductive-medium/arm2/libhil_silicon.so` with `-O3 -mavx2 -mbmi2 -mfma -Wall -Wextra -Werror -fPIC -shared`, PLUS ASan+UBSan binary `hil_silicon_san` verified `rc=0, stderr=""`):
   - Real parameterized multi-block AVX2 inference kernel supporting per-block continuous weights AND discrete hardware knobs: per-block precision mode (`INT8`, `4-bit`, `2-bit LUT`, `1-bit XNOR`) and active SIMD channel width (crossing the real `48 KiB L1d` cliff and real `256`-bit AVX2 alignment boundaries!).
   - Measures REAL live wall-clock inference latency (`CLOCK_MONOTONIC_RAW` median ns over repeated micro-sweeps) AND returns exact logits for loss evaluation on held-out batches!
   - Includes scalar C11 reference parity check (`diff == 0`).
2. **`exact_q_hil_oracle.py`** (pure `fractions.Fraction`/`int`, zero floats, zero bare `assert`s):
   - Exact rational verification of the non-convex Pareto cliff theorem (constructing an exact discrete cache-cliff landscape where a linear FLOP-proxy objective selects a strictly slower/Pareto-dominated point on the wrong side of the `L1d` cliff, while a true impedance-aware objective selects the exact Pareto-optimal point inside `L1d`) + exact `BudgetedObjective` trace/conservation identities!
3. **`run_arm2_hil_physarum.py`**:
   - Strict `BudgetedObjective` wrapper counting **100% of forward + timing evaluations** (including initial `x0` — ZERO unbudgeted calls, verified by spy counter!).
   - Multi-seed (`5 seeds: [42, 137, 2026, 777, 999]`) Hardware-in-the-Loop co-optimization on a real held-out Track S254 task (train split for HIL optimization, strictly held-out test split for final F1/NLL & real silicon `ns` reporting — ZERO test leakage!):
     * `B0_uniform_int8`: Unoptimized uniform INT8 baseline (measured real `ns` + test NLL/F1)
     * `B1_flop_proxy_es`: Optimizes `Task_NLL + λ · Theoretical_FLOPs` (hardware-blind! Then evaluated on REAL C11 silicon `ns`!)
     * `B2_hil_isotropic_es`: Optimizes `Task_NLL + λ · Real_Measured_Silicon_ns` using isotropic ES (same exact eval budget!)
     * `M_hil_physarum_es`: **HIL Physarum Conductance-ES** optimizing `Task_NLL + λ · Real_Measured_Silicon_ns` directly with adaptive conductance `D_i` + reflected acoustic back-pressure whenever a step crosses an `L1d` cliff or spikes real `ns`!
   - Report BOTH: (a) Composite objective `J` & real Pareto frontier (`Test NLL/F1` vs `Real Silicon ns`), (b) fraction of seeds that autonomously discover **L1d-pinned + SIMD-aligned** configurations WITHOUT being told `L1d = 48 KiB` in the loss formula (pure physical feedback from `CLOCK_MONOTONIC_RAW`!), and (c) eval budget savings vs `B2_hil_isotropic_es`!
   - **Mandatory R5 Falsification Controls:**
     * `R5_inverted_conductance`: Sample proportional to `1/D_i` → MUST degrade composite `J` & latency vs `M_hil_physarum_es`!
     * `R5_shuffled_latency`: Replace live silicon `ns` with matched-distribution random noise → optimizer MUST fail to discover real `L1d` pinning / real speedup (proving genuine physical silicon feedback, not coincidence)!
   - Emit `ARM2_RESULTS.json`, `ARM2_VERDICT.json` (100% programmatically derived kill gates, ZERO hardcoded booleans!), and `ARM2_REPORT.md` (100% programmatically derived from JSON — ZERO hardcoded stale numbers!).
4. **`test_arm2_hil_physarum.py`**:
   - Tests exact-$\mathbb{Q}$ oracle, C11 AVX2↔scalar parity, ASan+UBSan `rc=0 stderr=""`, spy-wrapper verifying `raw_calls == sum(budgeted_calls)` (`0` unbudgeted evals!), all R5 controls, and report↔JSON parity (`0` bare `assert`s!).

## Verification & Mandatory Worker Handoff (SOP-17)
- Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_arm2_hil_physarum.py`.
- Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s258-silicon-conductive-medium/arm2_hil_physarum --safety-scan --include-host-hygiene` (PASS, 0 leaks, 0 `.pyc`/ELF).
- Write `SHA256SUMS` under `$HOME/hf-releases/s258-silicon-conductive-medium/arm2/`.
- **FINAL TURN MANDATORY:** Call `post_message` (`<=8` lines / `<=1,500 B`, starting with `[done] neon-hil-physarum`, reporting key real `ns`, test F1/NLL, autonomous L1d discovery rate, R5 margins, verdict, SHA-256s) AND `swarm_wait` in the **SAME** final turn! Never end with `tool_calls=[]`.
