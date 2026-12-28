You are remediating the 2 minor/critical audit hygiene findings and shipping **PR #103** to **`Moissanite-Labs/kernels`** (`experiments/dory2_4b_spheremap_v4_lut4_and_loop_clockgate/`, STRICTLY `WEIGHTS=0`!) from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike4_dory2_4b_spheremap_v4/deliverable`

First read:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike4_dory2_4b_spheremap_v4/AUDIT_FLASH_GPU_STRIKE4_VERDICT.md` (exact list of items to fix!)
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (mandatory external writing gate!)

### Required Fixes Before Committing (in the target repo copy ONLY, and/or cleanly updated in `deliverable/` too)
Apply ALL items flagged in `AUDIT_FLASH_GPU_STRIKE4_VERDICT.md`:
1. **`src/launch.py:34`:** Replace `ALETHEIA_RESOURCE_GUARD_ACTIVE` with a generic, neutral env var name (e.g. `RESOURCE_GUARD_ACTIVE`) and check the rest of `deliverable/` for any other internal env vars.
2. **`stage.sh:11`:** Remove the hardcoded `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py` path and replace it with an optional generic `RESOURCE_GUARD_SCRIPT` env var fallback (if unset, run the Python command directly) — ZERO `gemini`, ZERO `aletheia-research`, ZERO `/home/` paths!
3. **`README.md`:** Add the missing `"Adaptive loops: Ineligible"` note/row in the decode table so it matches all other receipts cleanly, then re-verify `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" README.md --dupes --strict` passes `0/0`!
4. **CUDA CodeQL Guard (`project.cu` and any `.cu`/`.cuh`/`.cpp`):** Check ALL grid dimension calculations and ALL `int * int -> size_t` (signed AND unsigned) multiplications in `src/*.cu` and `src/*.cuh`; cast explicitly (`static_cast<unsigned int>(...)` for grid dims where validated, `static_cast<size_t>(...)` for pointer/index products) so CodeQL C++ passes 100% on the first push!
5. **Recompute `SHA256SUMS`:** After applying the fixes cleanly, regenerate `SHA256SUMS` for all files in `experiments/dory2_4b_spheremap_v4_lut4_and_loop_clockgate/` and verify `sha256sum -c SHA256SUMS` = 100% OK!
6. **Strict `WEIGHTS=0` & Cleanliness:** Confirm ZERO `.safetensors`/`.bin`/`.pt`/`.pth`/`.ckpt`/`.gguf`, ZERO `.o`/`.so`/ELF, ZERO `__pycache__/`, ZERO bare `assert`s in `.py`, ZERO internal IDs (`GPU_STRIKE*`, `LPI-*`, `SOP-*`, `Track S*`, `AUDIT-*`, `EXP-Q*`, `CS-*`, `#45xx`), ZERO `/home/` host paths, and ZERO agent/vendor names.

### Git, PR & CI Verification (`Moissanite-Labs/kernels`)
- Work in a clean clone `/tmp/ship_kernels_pr103` off `origin/main` (delete `/tmp/ship_kernels_pr103` on finish!).
- Branch: `feat/dory2-4b-spheremap-v4-lut4-and-loop-clockgate`.
- Author & committer: `shahid arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By`.
- Draft PR title & body per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, zero em dashes, zero internal IDs/host paths/agent names, include the live HF model link (`https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4`) if helpful or clean reference, end with:
  `> Automated posting by agentic team with human oversight.`
- Verify `verify_apros_gate.py /tmp/pr103_body.md --dupes --strict` passes `0/0` BEFORE creating PR AND on the live read-back via `gh pr view`.
- Wait for ALL GitHub Actions CI + CodeQL checks on `Moissanite-Labs/kernels` to finish **100% GREEN** (fix any check failure cleanly on the same branch, update `SHA256SUMS`, push, and re-wait!).
- Delete `/tmp/ship_kernels_pr103`, `/tmp/pr103_body.md`, `/tmp/pr103_live.md`.
- Write receipt to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike4_dory2_4b_spheremap_v4/NANO_SHIP_GPU_STRIKE4_PR103_RECEIPT.md`
  with PR URL, PR number, commit SHA, `SHA256SUMS` count & status, live `apros 0/0` read-back, all CI + CodeQL check conclusions, and final status (`SHIPPED_100PCT_GREEN`).
