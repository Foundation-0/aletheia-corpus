You are performing an independent blinded 7-gate verification audit and `SOP-27` Why-Peel of `GPU_STRIKE5` in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike5_equilibrium_loops_and_v4_sweep`

### Strict CPU-Only Blinded Audit Rules
- Run strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`). Do NOT touch the GPU (another worker will use the GPU).
- Read `GPU_STRIKE5_RECEIPT.md` and inspect `deliverable/` completely.

### 7-Gate Audit Checklist
1. **Gate 1 — Hygiene, Privacy, `WEIGHTS=0`, Licenses & `apros`:**
   - Verify ZERO weight files (`.safetensors`, `.bin`, `.pt`, `.pth`, `.ckpt`, `.gguf`), ZERO `.o`/`.so`/ELF, ZERO `__pycache__/` anywhere inside `deliverable/` or `gpu_strike5_equilibrium_loops_and_v4_sweep/`.
   - Scan ALL files in `deliverable/` for internal IDs (`GPU_STRIKE*`, `LPI-*`, `SOP-*`, `Track S*`, `AUDIT-*`, `EXP-Q*`, `CS-*`, `#45xx`), internal env vars (`ALETHEIA_*`), `/home/<user>` paths, `$HOME/.gemini/`, `$HOME/.venvs/aletheia-gpu`, secrets, `Co-Authored-By`, and agent/model/vendor names (excluding legitimate upstream model/library names like `Qwen`, `Gemma`, `Dory`, `PyTorch`, `CUDA`, `NVIDIA`). List EVERY single hit with `file:line` and severity!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <doc> --dupes --strict` on `deliverable/README.md` and any other `.md` docs in `deliverable/` (confirm `0/0`!).
   - Verify real 100 Hz NVML telemetry + uncontrolled-laptop disclaimer present in both `GPU_STRIKE5_RECEIPT.md` and `deliverable/README.md`.
2. **Gate 2 — Raw JSON/CSV vs Claim Reconciliation (Zero Fabrication):**
   - Independently parse raw JSON/CSV results inside `deliverable/` (and `run_logs/`) and verify EVERY headline number in `GPU_STRIKE5_RECEIPT.md` and `deliverable/README.md`:
     - Frozen Dory bridge (`identity` `5.273%` vs `orthogonal` `21.875%` vs `ridge64` `64.648%` vs `ridge256` `67.773%`, PPL `8094.334 -> 16.349`, oracle `1.758% -> 48.730%`).
     - Looped LM Arms A/B/C (`test 4 / test 8 PPL`, `mean ratios`, `certified 30.811% / 27.344%`, `exploratory C 844/1024`, `+3.66% tok/s`, `+2.65% tok/J`, `1024/1024` match).
     - `Qwen2.5-1.5B` & `Gemma-4-E2B` (`FP16/BF16`, `NF4`, `adaptive`, `v3`, `v4`, `protected` PPL, KL, Top-1, Top-5, tok/s, tok/J, honest kill-gate failure!).
     - All 7 GPU stages `Live B = 0` & `Exit MiB = 2`!
3. **Gate 3 — Independent Zero-Shared-Code CPU Replay & 3-Mode Python Parity:**
   - AST-check ALL `.py` files in `deliverable/` for ZERO bare `assert` statements.
   - Re-run any CPU replay/verification script in `deliverable/` across all three Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical stdout & exit code 0!
4. **Gate 4 — C++ / CUDA CodeQL Static Safety Check:**
   - Inspect EVERY `.cu`, `.cuh`, `.cpp`, `.hpp` file in `deliverable/` for BOTH signed AND unsigned `int*int -> size_t` widening hazards, implicit `size_t -> unsigned int` grid-dim narrowing in `<<<>>>`, shift-amount overflow, and compiler warnings (`g++ -fsyntax-only -Wall -Wextra -Werror` on `.cpp`, static inspection + `nvcc` syntax check if safe CPU-only!).
5. **Gate 5 — `SHA256SUMS` Integrity:**
   - Run `(cd deliverable && sha256sum -c SHA256SUMS)` -> confirm 100% OK, zero missing/untracked files.
6. **Gate 6 — Honest Novelty & Scope (`Law 4`):**
   - Check that all caveats are stated plainly (single-seed Arm A/B/C bundled interventions, Arm A already contracted on average, Qwen PPL kill gate failed, Dory bridge estimate excludes prefix feedback & repeated output layers, Gemma BF16 PPL `185.37` higher than quantized `172.39`!).
7. **Gate 7 — `SOP-27` Recursive Why-Peel + T1–T4 False-Bedrock Sieve (`SOP27_WHY_PEEL_GPU_STRIKE5.md`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike5_equilibrium_loops_and_v4_sweep/SOP27_WHY_PEEL_GPU_STRIKE5.md` rigorously peeling ALL THREE surprises from `GPU_STRIKE5` through T1–T4:
     1. **Why `Gemma-4-E2B` `NF4` (`172.39`) & `v4` (`175.36`) beat the `BF16` teacher (`185.37`) on raw PPL while `v4` beats `NF4` on KL/Top-1/Top-5 (and same split on `Qwen2.5-1.5B-Instruct`)!** Analyze the exact information-theoretic decomposition `H(P_true, P_quant) - H(P_true, P_teacher)` vs `KL(P_teacher || P_quant)` and instruction-tuned overconfidence / logit-variance damping!
     2. **Why `ridge256` jumped `Dory-2.0-4B` Loop-3 agreement `5.27% -> 67.77%` while orthogonal `O(d)` Procrustes only hit `21.88%`!** (Non-orthogonal `GL(d)` anisotropic scaling + subspace transport between loops!)
     3. **Why Equilibrium Arm B (`30.81%` certified savings, zero `K=8` blowup vs `499.9` in Arm A!) slowed decode `-4.09%` at pass 2 while Spherical Arm C sped up `+3.66%` at pass 3!** (`lm_head` check overhead vs recurrent block cost, motivating zero-`lm_head` hidden-state contraction certificates!)

### Required Output Files
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike5_equilibrium_loops_and_v4_sweep/AUDIT_FLASH_GPU_STRIKE5_VERDICT.md` (complete 7-gate table, exact remediation list if `CONDITIONAL_PASS`, PR #106 readiness checklist, and `VERDICT: PASS` or `CONDITIONAL_PASS`).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike5_equilibrium_loops_and_v4_sweep/SOP27_WHY_PEEL_GPU_STRIKE5.md` (with explicit `T1`, `T2`, `T3`, `T4` sieve verdicts).
