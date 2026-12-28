You are remediating the 3 tiny mechanical items (`R1`, `R2`, `R3`) flagged in `AUDIT_FLASH_GPU_STRIKE5_VERDICT.md` and shipping **PR #106** to **`Moissanite-Labs/kernels`** (`experiments/dory_bridge_equilibrium_loops_and_v4_sweep/`, STRICTLY `WEIGHTS=0`!) from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike5_equilibrium_loops_and_v4_sweep/deliverable`

First read:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike5_equilibrium_loops_and_v4_sweep/AUDIT_FLASH_GPU_STRIKE5_VERDICT.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

### Required Mechanical Fixes (R1–R3, inside the target repo copy!)
1. **R1 (`src/launch.py:35`):** Replace `ALETHEIA_RESOURCE_GUARD_ACTIVE` with neutral `RESOURCE_GUARD_ACTIVE` (tolerating unset for direct runs).
2. **R2 (`stage.sh:7-8`, `reproduce_cpu.sh:5`, `README.md:23`):**
   - Replace `$HOME/.venvs/aletheia-gpu/bin/python3` with `${PYTHON:-python3}` (and neutral `python3` in `README.md:23`!).
   - Replace `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py` with an optional generic `RESOURCE_GUARD_SCRIPT` env var fallback (if unset, invoke `${PYTHON:-python3}` directly).
   - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md --dupes --strict` AND `BENCHMARK.md --dupes --strict` BOTH pass `0/0`!
3. **R3 (`src/project.cu:105,109,148` and `src/fit.cu:99`):** Add explicit `static_cast<unsigned int>(...)` on all 4 guarded grid-dim expressions (check `-Wconversion` / `nvcc -arch=sm_86 -std=c++17 -O3 -Xcompiler=-Wall,-Wextra,-Werror` compiles cleanly!).
4. **Recompute `SHA256SUMS`:** Regenerate `SHA256SUMS` covering 100% of files in `experiments/dory_bridge_equilibrium_loops_and_v4_sweep/` and verify `sha256sum -c SHA256SUMS` = **100% OK**!
5. **Zero Bloat / Strict `WEIGHTS=0`:** Confirm ZERO `.safetensors`/`.bin`/`.pt`/`.pth`/`.ckpt`/`.gguf`, ZERO `.o`/`.so`/ELF, ZERO `__pycache__/`, ZERO bare `assert`s (AST check), ZERO internal IDs (`GPU_STRIKE*`, `LPI-*`, `SOP-*`, `Track S*`, `AUDIT-*`, `EXP-Q*`, `CS-*`, `#45xx`), ZERO `/home/` host paths, and ZERO agent/vendor names.

### Git, PR & CI Verification (`Moissanite-Labs/kernels`)
- Work in a clean clone `/tmp/ship_kernels_pr106` off `origin/main` (delete `/tmp/ship_kernels_pr106` on finish!).
- Branch: `feat/dory-bridge-equilibrium-loops-and-v4-sweep`.
- Author & committer: `shahid arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By`.
- Draft PR title & body per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (zero em dashes, zero internal IDs/host paths/agent names, honest caveats including single-seed bundled A/B/C interventions and Qwen PPL kill-gate result), ending with:
  `> Automated posting by agentic team with human oversight.`
- Verify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr106_body.md --dupes --strict` passes `0/0` BEFORE creating PR AND on the live read-back via `gh pr view`.
- Wait for ALL GitHub Actions CI + CodeQL checks on `Moissanite-Labs/kernels` to finish **100% GREEN** (fix cleanly on the same branch if any check fails!).
- Delete `/tmp/ship_kernels_pr106`, `/tmp/pr106_body.md`, `/tmp/pr106_live.md`.
- Write receipt to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike5_equilibrium_loops_and_v4_sweep/NANO_SHIP_GPU_STRIKE5_PR106_RECEIPT.md`
  with PR URL, PR number, commit SHA, `SHA256SUMS` count & status, live `apros 0/0` read-back, all CI + CodeQL check conclusions, and `Status: SHIPPED_100PCT_GREEN`.
