You are cleanly finishing `GPU_STRIKE9` after the previous Codex run hit its 3600s wall-clock cap RIGHT as the final `ssclv-36` GPU benchmark (`pid=2061897`) was nearing completion!

FIRST: Read the original specification in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/PROMPT_GPU_STRIKE9.md`

CRITICAL SAFETY & CONTINUITY INSTRUCTIONS:
1. **DO NOT KILL `pid=2061897`!** Check if `pid=2061897` is still running (`ps -p 2061897`). It is running the final `ssclv-36` benchmark (`ssclv-36.log`) on the RTX 3080 (`SM 86`, 8 GiB VRAM). Do NOT launch any GPU job while `pid=2061897` is alive (`host_resource_guard.py --require-gpu-idle` enforces this). Let `pid=2061897` exit cleanly (it was already at `04:38` of ~`08:00`) and verify `ssclv-36.log` finishes with `post-exit` and `nvidia-smi` drops to `< 50 MiB` / `0%` utilization.
2. **INSPECT ALL COMPLETED ARTIFACTS ON DISK** in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/` and `deliverable/`:
   - Already completed on disk: `quality-diagnostic`, `quality-dev`, `quality-final`, `columns-bf16`, `columns-aligned`, `decode-hybrid`, `distill-heads`, `language-11/22/33`, `lang.json`, `ssclv-24`, `ssclv-34`, `ssclv-26`, and `ssclv-36` (just finishing!).
   - Inspect `PROMPT_GPU_STRIKE9.md` carefully: verify whether EVERY required experiment (Exp 1 Delta-Pass + Skip-Tail Bit-Exact `SSCLV` + `chunk_gemv_bf16.cu`, Exp 2 `SphereMap v5.1` KL-vs-PPL sweep, Exp 3 128-token causal WikiText-2 Equilibrium Looped LM + Static Two-Graph Batch-1 C++/CUDA dispatcher) is already complete on disk. Only run a new GPU command (strictly wrapped in `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle`, `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, peak VRAM `<= 5.8 GiB`) if a required experiment/control from `PROMPT_GPU_STRIKE9.md` is genuinely incomplete!
3. **CHECK `deliverable/results/language-{11,22,33}.json.gz` (`19M` each, `57M` total!)**:
   - Inspect what is inside those `19M` `.json.gz` files! Verify `WEIGHTS=0` (ZERO model weight arrays/checkpoints in `deliverable/` or `expedition/`!). If those `19M` files are model weights or unneeded giant per-token raw dumps that would bloat the GitHub PR (`Moissanite-Labs/kernels`), replace or remove them while ensuring `reproduce_cpu.sh` and `verify.py` reproduce 100% of every headline metric and figure from compact JSON/CSV telemetry cleanly (total `deliverable/` ideally `< 15 MiB`!).
4. **COMPLETE DELIVERABLE PACKAGING & VERIFICATION:**
   - Run `report.py` / `verify.py` / `reproduce_cpu.sh` across ALL THREE Python modes (`PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm 100% PASS and byte-identical CPU outputs.
   - Check ALL `.py` files in `deliverable/src/` for ZERO bare `assert`s and ZERO shadowed nested loop variables (CodeQL clean!), and ALL `.cu` / `.cpp` files for clean `nvcc -Wall -Wextra -Werror -Wconversion` (explicit casts, zero warnings, NO experimental `cuGraphInstantiateWithFlags` conditional nodes).
   - **MANDATORY NVML DISCLAIMER IN BOTH `deliverable/README.md` AND `deliverable/RESULTS.md`:** Include the explicit uncontrolled-laptop board-only NVML power/energy disclaimer in BOTH `README.md` AND `RESULTS.md` (alongside all raw telemetry JSONs).
   - **MANDATORY `apros` PROSE GATE:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, then write/polish `deliverable/README.md` and `deliverable/RESULTS.md` in Raz's crisp, direct voice (ZERO em dashes `—`, ZERO internal IDs like `GPU_STRIKE9`/`EXP-Q*`/`SOP-*`/`LPI-*`/`CS-*`/`Track S*`, ZERO `/home/` host paths, ZERO model/vendor/agent names, ZERO `.log` files in `SHA256SUMS`). Verify BOTH files pass:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md deliverable/RESULTS.md --dupes --strict` with `0/0`!
   - Delete any `__pycache__/`, `*.pyc`, `*.so` build caches if not reproducible or keep clean source tree, regenerate `deliverable/SHA256SUMS` (sorted relative paths, ZERO `.log` files), and verify `sha256sum -c SHA256SUMS` exits 0 with 100% OK.
   - Verify live `nvidia-smi` shows `< 50 MiB` VRAM and `0%` GPU utilization at teardown.
5. **WRITE FINAL RECEIPT:**
   Write a thorough, honest, exact summary receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/GPU_STRIKE9_RECEIPT.md`
   covering:
   - Exact numbers & PASS/FAIL verdicts for Exp 1 (Delta-Pass + Skip-Tail `SSCLV` across `24/34/26/36`, exact token parity, cache hash parity, `tok/s` & `tok/J` vs fixed baseline, `chunk_gemv_bf16.cu` timing/parity),
   - Exact numbers & PASS/FAIL verdicts for Exp 2 (`SphereMap v5.1` vs `v4` & `NF4` on KL, Top-1, raw PPL, fitted PPL, speed & `tok/J` — explicitly noting whether it achieves strict 4-way dominance or honest trade-offs!),
   - Exact numbers & PASS/FAIL verdicts for Exp 3 (128-token causal WikiText-2 Equilibrium Looped LM across 3 seeds + Static Two-Graph Batch-1 C++/CUDA dispatcher speedup, flips, PPL vs fixed depth),
   - Peak VRAM (`MiB`), teardown VRAM (`MiB`), NVML telemetry summary + disclaimer presence in BOTH `README.md` & `RESULTS.md`, `WEIGHTS=0`, `reproduce_cpu.sh` 3-mode SHA-256 parity, `SHA256SUMS` count, and `apros 0/0`.
