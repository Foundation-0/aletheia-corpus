# RTX 3080 (`sm_86`) GPU Strike 2: `WD-CSD v5.1` Sparse KV Gather with Paper 7 Adaptive-Erasure SRAM Width & Bronze Dial `(23,31)` Bank Map

You are building an honest, reproducible, publication-grade CUDA (`sm_86`) kernel + exact Lean 4.37.1 proof deliverable for `Moissanite-Labs/kernels` (`studies/wd-csd-v5-1-banked-sram-gather/`), combining three verified components from our codebase on the local NVIDIA GeForce RTX 3080 Laptop GPU (8 GiB VRAM):
1. `WD-CSD v5.1` zero-matmul GQA-union sparse KV gather;
2. Paper 7 adaptive-erasure SRAM width & survivor-tile sizing threshold;
3. Bronze Dial `(23,31)` coprime bank permutation map for 32-bank `sm_86` shared memory.

## Primary Inputs (Read Before Designing!)
1. WD-CSD v5.1 / v6 local code:
   - `$HOME/Projects/expedition/scratch/sprint_dec24/wd_csd_triton_decode/` (especially `v5_1_gqa_union/`, `v5_gqa_union/`)
   - `$HOME/Projects/expedition/scratch/sprint_dec24/org_prs_wd_csd_v6/`
   - `$HOME/Projects/expedition/scratch/sprint_dec24/wd_csd_kernels_pr_stage/`
2. Paper 7 SRAM width & adaptive-erasure threshold:
   - `$HOME/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/paper7_adaptive_erasure_strike/deliverable/PAPER7_ADAPTIVE_ERASURE_REPORT.md`
   - `$HOME/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/paper7_adaptive_erasure_strike/deliverable/Paper7Seam.lean`
3. Bronze Dial `(23,31)` bank map on `sm_86`:
   - `$HOME/Projects/expedition/scratch/sprint_dec24/kernels_pr_bd21_stage/studies/sm86-bronze-dial-v21/`
   - `$HOME/Projects/expedition/scratch/sprint_dec24/eim1_bare_chip_binary/PR_KERNELS_BANK_MAPS_BODY.md`
4. Real NVML power/energy logger:
   - `$HOME/Projects/expedition/scratch/brev_sm120_stage/nvml_power_logger.py`
   - Also check `$HOME/Projects/expedition/scratch/sprint_dec24/strike1_ridge_rls/verify.py` for exact NVML telemetry field conventions (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`).
5. External writing discipline (MANDATORY — read before writing `README.md`, `FINDINGS.md`, `REPORT.md`):
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Strict Host Safety & `K-06` Rules
- **ZERO GPU + Lean Overlap:** Execute Lean (`lake build --wfail` + `$HOME/.local/bin/leanchecker --fresh` + `#print axioms`) FIRST while GPU is completely idle (`CUDA_VISIBLE_DEVICES=""`), verify Lean completes cleanly and remove `.lake/` from the deliverable, and ONLY THEN compile and run CUDA/GPU benchmarks!
- **Host Guard on Every GPU Run:** Wrap GPU compilation/execution in:
  ```bash
  python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- <cmd>
  ```
- **Build Binaries in SSD Temp Dir ONLY:** Put all compiled `.out`/`.so`/`.o`/`.lake` build artifacts inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/gpu_wdcsd_v51/` and delete that temp dir after saving results. NEVER leave `.lake/`, `__pycache__/`, `.pyc`, binaries, weights, or `.html` inside `deliverable/`!
- **Post-Run GPU Check:** Confirm `nvidia-smi --query-gpu=memory.used,utilization.gpu --format=csv,noheader` shows `< 50 MiB` and `0%` util at the end.
- **No Unbounded Processes:** Cap CPU threads (`OMP_NUM_THREADS=4`), NEVER use `pkill -f`, `killall`, or `leanchecker --help`.
- **Python Environment:** Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `PYTHONDONTWRITEBYTECODE=1`) for PyTorch/CUDA/NVML/NumPy, and verify all exact verification/analysis scripts in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s!).

## Exact Deliverable Layout
Create `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike2_wdcsd_v51_banked_sram/deliverable/` containing:
1. **`lean/` (`Init`-only Lean 4.37.1, zero Mathlib, zero `sorry`/`axiom`):**
   - Formalize and prove exact integer theorems for:
     - Bronze Dial `(23,31)` coprime bank-map bijectivity modulo 32, exact conflict-free warp-lane access under stride families, and exact comparison against naive unswizzled power-of-2 stride bank conflicts (e.g., 32-way / 16-way / 8-way conflict multiplicity vs 1-way conflict-free under coprime stride map);
     - Exact Paper 7 adaptive-erasure SRAM tile-width & survivor-budget bound connecting SRAM capacity, head dimension, bank count (32), and active survivor set size `k`;
     - Exact address-bijection preservation of sparse KV gather (proving every gathered row under the swizzled Bronze Dial bank map equals the exact reference unswizzled row).
   - Provide `lean/check.sh` (executable) that builds with `lake build --wfail`, runs `$HOME/.local/bin/leanchecker --fresh` on the compiled `.olean`s, and verifies `#print axioms` contains only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` — count axiom-free theorems too!).
   - Run `lean/check.sh` inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/gpu_wdcsd_v51/lean_test` (or clean `.lake/` completely afterwards so `0` `.lake/` remains in `deliverable/`).
2. **`cuda/wd_csd_v51_banked_gather.cu` & `bench/run_rtx3080_bench.py`:**
   - Real, self-contained CUDA C++ (`-arch=sm_86`, `-O3`) implementation of the `WD-CSD v5.1` sparse KV gather + attention-accumulation microkernel/kernel with **4 controlled shared-memory gather arms** compiled in the same binary/harness so comparisons are strictly apples-to-apples:
     - `naive`: unswizzled row-major shared-memory KV staging (standard `v5.1` gather)
     - `pad1`: `+1`-column padded shared-memory KV staging
     - `xor_swizzle`: power-of-2 XOR bank swizzle (`col ^ row`)
     - `bronze_dial_23_31`: Bronze Dial `(23,31)` coprime bank-mapped staging + Paper 7 adaptive-erasure SRAM tile-width sizing (also ablate `bronze_dial_only` vs `bronze_dial_plus_paper7` so we isolate the contribution of each component!).
   - **Controlled Workload Matrix (designed to expose BOTH wins AND honest crossover/failure boundaries!):**
     - Multiple sequence lengths / survivor budgets `k` (e.g., `k in {32, 64, 128, 256, 512, 1024}` across GQA group sizes & head dims `D in {64, 128}`),
     - Multiple sparse index distributions:
       1. Power-of-2 / strided survivor indices (bank-conflict stress test),
       2. Clustered / heavy-hitter GQA-union survivor patterns matching `WD-CSD v5.1` pruning traces,
       3. Uniform random survivor indices (null/unstructured regime),
       4. Full contiguous prefix (coalesced control where swizzling adds pure overhead — honest negative/crossover control!).
   - **Exact Numerical & Index Verification (Law 3):**
     - Compare EVERY arm's gathered tensor & attention output on RTX 3080 against an exact CPU FP64 reference (plus exact integer bit-identity check on an integer-payload gather mode = `0` mismatches across all lanes, tiles, and seeds!).
     - Record exact max abs diff, max relative diff, and exact integer mismatch count (`0`).
   - **Real Hardware Timing & NVML Energy Telemetry:**
     - Use CUDA events with warmup + `>= 16` paired seeds/trials per regime; compute exact paired medians, IQRs, exact two-sided sign-test / Wilcoxon p-values with Holm-Bonferroni correction across regimes!
     - Sample real NVML power during sustained steady-state kernel windows via `pynvml` / `nvidia-smi` (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, plus explicit disclaimer that whole-board NVML readings include idle/VRAM/display overhead on a laptop RTX 3080).
     - Also run an exact software 32-bank conflict counter (integer oracle computing exact per-warp shared-memory bank replay count for every arm and pattern!) so hardware wall-time gains/losses are explained mechanistically by exact bank-conflict counts + SRAM occupancy!
3. **`bench/verify_exact_oracle.py` & `bench/replay_analysis.py`:**
   - Pure Python stdlib (`0` bare `assert`s!) scripts that re-verify all bank-conflict counts, Paper 7 SRAM width formulas, Holm-corrected statistics, and summary CSVs directly from raw `results/*.csv` / `results/*.json`.
   - Must execute identically in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and produce byte-identical `mode_checks.json`.
4. **Honest Documentation (`README.md`, `FINDINGS.md`, `REPORT.md`):**
   - Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` strictly!
   - **STRICTLY CLEAN:** Zero internal IDs (`LPI-`, `SOP-`, `V19`, `V20`, `Track S`, `CS-`, `K-06`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), zero `/home/` paths, zero em-dashes (`—`), zero model/vendor/CLI names!
   - Report BOTH where Bronze Dial `(23,31)` + Paper 7 SRAM width wins AND where `pad1` / `xor_swizzle` / `naive` beats or ties it (explicit crossover regime, overhead cost, occupancy trade-off, honest `N0`/`N1` scope limited to standalone RTX 3080 `sm_86` microbenchmarks, not claiming end-to-end LLM throughput unless measured!).
   - Verify ALL THREE docs (`README.md`, `FINDINGS.md`, `REPORT.md`) pass:
     ```bash
     python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <file> --dupes --strict
     ```
     with **`0 failure(s), 0 warning(s)`**!
5. **Seal `SHA256SUMS` & Write Worker Receipt:**
   - Inside `deliverable/`, generate `SHA256SUMS` covering every file except `SHA256SUMS`, verify `sha256sum -c SHA256SUMS` `100% OK`, confirm `0` `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.out`, or `.html`.
   - Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/gpu_wdcsd_v51/` and verify `nvidia-smi` `< 50 MiB` and `0%` util.
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike2_wdcsd_v51_banked_sram/ASTRA_GPU_STRIKE2_RECEIPT.md` summarizing Lean theorem count, `leanchecker --fresh` + `#print axioms` verdict, RTX 3080 hardware + NVML exact metrics (wins, ties, losses, exact crossover, bank-conflict counts, exact FP64/int error), 3-mode Python determinism, `apros 0/0` counts, `SHA256SUMS` count, and post-run `nvidia-smi` VRAM.
   - **Do NOT push or open a PR.** A blinded cross-family auditor will inspect `deliverable/` first.
