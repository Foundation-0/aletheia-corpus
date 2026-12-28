You are a careful release engineer shipping a verified GPU systems & quantization package (`GPU Strike 8` deliverable, blinded clean-room tree) to `Moissanite-Labs/kernels` as a clean Draft PR (matching `#71`, `#72`, and `#73`).

STRICT RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- NEVER edit `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native/deliverable/` directly (read-only source). Apply the single minor R3 README disclaimer fix ONLY inside the cloned repo copy, then update the single `README.md` SHA-256 entry in `SHA256SUMS` and re-verify!
- Author MUST be `shahid arifuddin <shahid@askaconsult.com>` with ZERO `Co-Authored-By` trailers.
- ZERO internal IDs (`GPU_STRIKE*`, `STRIKE*`, `Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`), ZERO model/vendor/CLI/agent names, ZERO `/home/` host paths, ZERO em dashes (`—`), ZERO weights, ZERO ELF binaries/shared objects, ZERO `__pycache__`/`*.pyc`.
- MUST follow `apros` skill (`[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`): read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first, check BOTH `README.md` & `RESULTS.md` AND the PR body with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0` errors, `0` warnings), AND verify live read-back via `gh pr view` AFTER creating the PR!

SOURCE DELIVERABLE:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native/deliverable/`
- Independent blinded 7-gate audit PASSED (`VERDICT: PASS`, 0 R1 blockers, 0 R2 majors, 101/101 `SHA256SUMS`, 3-mode byte-identical CPU replay `0fb873ea...`, all 3 `.cu` files compile cleanly for `sm_86` with `-Wall -Wextra -Werror -Wconversion`, 19 `.py` files 0 bare asserts & 0 shadowed nested loops, `apros 0/0`).
- **One minor R3 fix to apply in the staged PR copy:** Add a concise sentence to `README.md` matching `RESULTS.md` explicitly noting that NVML power readings cover the uncontrolled laptop GPU board only and exclude CPU (including polling cost) and system memory. Then re-run `verify_apros_gate.py README.md --dupes --strict` (`0/0`), update ONLY the `README.md` line in `SHA256SUMS`, verify `sha256sum -c --status SHA256SUMS` (`101/101` OK), and confirm `reproduce_cpu.sh` still passes cleanly!

TARGET REPO & PATH:
- Repo: `Moissanite-Labs/kernels` (check recent draft PRs `#72` & `#73` via `gh pr list --repo Moissanite-Labs/kernels --limit 5` to match exact conventions!).
- Fresh clone into `/tmp/ship_g8_kernels_pr` (DELETE `/tmp/ship_g8_kernels_pr` after PR is created and CI+CodeQL pass!).
- Branch: `experiments/ssclv-b1-equilibrium-v5-native` (off `origin/main`).
- Destination directory inside repo: `experiments/ssclv_b1_equilibrium_and_v5_native/`

STEPS:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
2. Clone `Moissanite-Labs/kernels` into `/tmp/ship_g8_kernels_pr` and create branch `experiments/ssclv-b1-equilibrium-v5-native` from `origin/main`.
3. Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native/deliverable/.` into `/tmp/ship_g8_kernels_pr/experiments/ssclv_b1_equilibrium_and_v5_native/`.
4. Apply the one-line R3 uncontrolled-laptop board-only NVML disclaimer cleanly to `README.md` (zero em dashes, Raz voice), verify `verify_apros_gate.py --dupes --strict` reports `0/0` on BOTH `README.md` and `RESULTS.md`, update the `README.md` hash in `SHA256SUMS`, verify `sha256sum -c --status SHA256SUMS` (`101/101` OK), and confirm 3-mode CPU replay (`reproduce_cpu.sh`) exits 0 with zero `__pycache__` left behind.
5. Check `git status`: make sure ALL 102 files (`101` hashed + `SHA256SUMS`) are staged cleanly (use `git add -f` if any `.log` or `.gz` is ignored by root `.gitignore`, verify zero untracked files!).
6. Commit cleanly with `git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit -m "Add single-stream equilibrium dispatch, chunked loop verification and v5 fusion benchmarks"` (ZERO `Co-Authored-By`), and push branch `experiments/ssclv-b1-equilibrium-v5-native` to `origin`.
7. Write PR body to `/tmp/pr_body_g8_kernels.md` in Raz's voice with exact honest PASS/FAIL numbers from `RESULTS.md`:
   - Single-stream batch-1 static two-graph C++/CUDA equilibrium dispatcher: PASS (`1.256-1.259x` speed, `1.255-1.261x` `tok/J`, `0/6,144` flips, `15/15` warmed paired rounds PASS; batch-2048 `1.317-1.319x` PASS; batch-64 `~1.20x` FAIL; 8-token language transfer FAIL).
   - Hybrid 4B lossless speculative chunk verification (`384/384` greedy tokens, `72/72` final cache hashes bit-identical across all conv/recurrent/attention tensors; `0.895x` speed FAIL due to serial uncompressed adapters + single-token state updates + full-pass verify).
   - Four-bit `v5` fusion on hybrid 4B: PASS on KL (`0.02940`) and Top-1 (`90.53%`) across all 8 fresh windows at `99.67%` matched speed (`100.60%` original-loader `tok/J`), with honest raw/fitted PPL increase (`28.425 -> 28.825`) documented; dense 8B causal PASS (`KL 0.06512`, `88.09%` Top-1) and bidirectional native decisions best KL (`0.02390`, `122/128` vs `123/128` controls).
   - Peak sampled VRAM `5.26 GiB`, zero live CUDA bytes / `2 MiB` exit on every stage, uncontrolled-laptop board-only 100 Hz NVML disclaimer, `101/101 SHA256SUMS`, 3-mode byte-identical CPU replay, `nvcc -Wall -Wextra -Werror -Wconversion` 0 warnings.
   Run `verify_apros_gate.py /tmp/pr_body_g8_kernels.md --dupes --strict` until `0` errors & `0` warnings!
8. Open a **DRAFT** PR (`--draft`, matching `#71`, `#72`, `#73`) via `gh pr create --repo Moissanite-Labs/kernels --draft --base main --head experiments/ssclv-b1-equilibrium-v5-native --title "..." --body-file /tmp/pr_body_g8_kernels.md`.
9. Read back live PR body (`gh pr view <PR_NUM> --repo Moissanite-Labs/kernels --json body -q .body > /tmp/pr_live_g8_kernels.md`) and confirm `verify_apros_gate.py /tmp/pr_live_g8_kernels.md --dupes --strict` reports `0/0`!
10. Poll `gh pr checks <PR_NUM> --repo Moissanite-Labs/kernels` until ALL CI + CodeQL checks complete (timeout 600s). Confirm 100% PASS!
11. Clean up `/tmp/ship_g8_kernels_pr`, `/tmp/pr_body_g8_kernels.md`, `/tmp/pr_live_g8_kernels.md`, and write a concise receipt (`<= 35` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native/NANO_SHIP_GPU_STRIKE8_RECEIPT.md` with PR URL, PR number, commit SHA, file count, updated `SHA256SUMS` status, live `apros` score, and exact CI+CodeQL status.
