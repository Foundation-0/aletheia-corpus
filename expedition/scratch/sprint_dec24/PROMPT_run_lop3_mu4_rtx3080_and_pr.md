# RTX 3080 GPU Strike A: `SiliKernels -> SiliSense` `LOP3 mu_4` 4-Bin Quadrature + Deterministic `relu^2` Tie-Margin Fix & PR

Context:
- Pre-verified CPU reference & SM 8.6 CUDA kernel draft live at `$HOME/Projects/expedition/scratch/sprint_dec24/wave2_prep/lop3_mu4_prep/` (`134,608` exact CPU checks passed `3x -I`, `lop3_mu4_kernel.cu` compiled cleanly offline for SM 8.6 with 24 registers & 0 spills).
- Companion existing PR: `Moissanite-Labs/kernels#43` (and `DORY_STAGE1B_PR_SHIP_RECEIPT.md` noted warp `atomicAdd` can flip zero-margin BF16 ties in sparse `relu^2`!).

Hard Rules:
- Wrap ALL GPU executions in `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --max-gpu-mib 50` using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`.
- ZERO Lean builds. Verify clean GPU teardown (`PyTorch 0 B`, `nvidia-smi < 50 MiB`, `0` compute processes) after GPU benchmarks.
- ZERO bare `assert`s anywhere in code or tests.

Steps:
1. Read `$HOME/Projects/expedition/scratch/sprint_dec24/wave2_prep/lop3_mu4_prep/README.md`, `ref_lop3_mu4.py`, `verify_cpu_ref.py`, and `lop3_mu4_kernel.cu`.
2. **RTX 3080 Exact Parity & Throughput Benchmark (wrapped in `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle`):**
   - Emit exact CPU fixture (`verify_cpu_ref.py --emit-fixture`), compile `lop3_mu4_kernel.cu` for `sm_86` (`--ftz=false`), and run GPU exact parity test against the arbitrary-precision CPU `int` oracle (`0` mismatches across all fixtures + adversarial edge cases!).
   - Benchmark on RTX 3080 (`CUDA_VISIBLE_DEVICES=0`, warmups + timed repeats + NVML telemetry):
     - (a) `LOP3 mu_4` 4-bin quadrature kernel throughput vs standard unpack+int8/int32 baseline (check `> 1.2x` gate honestly — report exact measured ratio regardless of pass/fail!),
     - (b) Shadow-logging overhead (`p50`/`p95` overhead with vs without 4-bin shadow accumulation; check `< 1%` p95 gate honestly!),
     - (c) Deterministic `relu^2` fixed-order reduction / stable sparse compaction vs warp `atomicAdd` on zero-margin BF16 tie torture inputs (prove `0` nondeterministic flips across 100 repeated GPU launches vs flip count for `atomicAdd`, plus latency overhead!).
   - Save reproducible benchmark JSON + NVML telemetry to `$HOME/Projects/expedition/scratch/sprint_dec24/wave2_prep/lop3_mu4_prep/rtx3080_bench_results.json`.
   - Verify GPU teardown (`nvidia-smi < 50 MiB`, `0` compute processes).
3. **Ship Clean PR to `Moissanite-Labs/kernels` (CPU-only `CUDA_VISIBLE_DEVICES=""`):**
   - Create a fresh isolated clone of `https://github.com/Moissanite-Labs/kernels.git` inside `$HOME/Projects/expedition/scratch/sprint_dec24/ship_lop3_mu4_kernels_wt/` (`origin/main` base; check `gh pr list --repo Moissanite-Labs/kernels --state all --head feat/lop3-mu4-and-deterministic-relu2` for duplicates first).
   - Add clean self-contained package under `lop3_mu4_shadow/` (CUDA source `lop3_mu4_kernel.cu`, CPU exact oracle `ref_lop3_mu4.py`, `verify_cpu_ref.py`, GPU bench runner, `rtx3080_bench_results.json`, `README.md`, `SHA256SUMS`; ZERO `.build/` binaries, ZERO `__pycache__/`, `WEIGHTS=0`).
   - Run `3x -I` CPU verification (`-I -B`, `-I -O -B`, `-I -B -W error`) and `sha256sum -c --strict SHA256SUMS` inside the committed tree.
   - Read `$HOME/.agents/skills/apros/SKILL.md` + `references/source-examples.md`; gate `README.md`, commit message, PR title, and PR body via `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --check-code <file>` (and `--dupes` on PR body) until **exit 0, 0 errors, 0 warnings** (honest reporting of EVERY kill gate pass/fail, NVML disclaimer, ZERO internal IDs/model names/host paths, closing oversight footnote).
   - Commit, push, open PR on `Moissanite-Labs/kernels` targeting `main`, verify live PR readback passes `verify_apros_gate.py --dupes` (`exit 0`), confirm remote head SHA matches local commit SHA.
4. Write concise receipt (`<=35L`) to `$HOME/Projects/expedition/scratch/sprint_dec24/LOP3_MU4_RTX3080_PR_RECEIPT.md` with PR URL, head SHA, exact GPU parity (mismatches), speedup ratio, shadow p95 overhead, deterministic `relu^2` flip counts (0/100 vs `atomicAdd`), NVML readings, `3x -I` counts, `SHA256SUMS`, and final GPU teardown bytes.
