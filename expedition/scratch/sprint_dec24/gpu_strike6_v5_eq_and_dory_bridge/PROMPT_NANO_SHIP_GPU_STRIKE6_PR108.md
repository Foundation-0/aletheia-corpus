You are shipping a verified, blinded-audit-PASS research deliverable to our public org repository `Moissanite-Labs/kernels` via a clean pull request.

STRICT RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- BEFORE drafting the PR title or body, read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` in full and follow Raz's voice strictly (British spelling where natural, zero em dashes, zero stock intros/LLM fluff, zero internal IDs like `GPU_STRIKE*`/`SOP-*`/`LPI-*`/`Track S*`/`EXP-Q*`/`AUDIT-*`/`CS-*`/`#45xx`, zero `[REDACTED_SECRET:unix_home_path]` host paths, zero agent/model/vendor names, exact once-per-thread attribution footer matching Raz's style).
- Check `gh pr view 71 --repo Moissanite-Labs/kernels --json title,body` to match the exact repo conventions and attribution footer style used on `Moissanite-Labs/kernels#71`.
- Author & committer MUST be `shahid arifuddin <shahid@askaconsult.com>` with ZERO `Co-Authored-By` trailers.
- NEVER modify any files inside the source `deliverable/` directory — copy it verbatim so all `75/75` `SHA256SUMS` match bit-for-bit!
- NEVER push to `main` directly; push ONLY to a fresh feature branch off `origin/main` and open a draft PR (`gh pr create --draft`).

SOURCE DELIVERABLE (read-only):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike6_v5_eq_and_dory_bridge/deliverable/`
- Reference receipt (for accurate numbers ONLY — do not leak any internal IDs from it): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike6_v5_eq_and_dory_bridge/GPU_STRIKE6_RECEIPT.md`
- Blinded audit verdict (`7/7 PASS`, 0 blockers): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike6_v5_eq_and_dory_bridge/AUDIT_FLASH_GPU_STRIKE6_VERDICT.md`

TARGET REPO & PATH:
- Repo: `Moissanite-Labs/kernels`
- Branch: `feat/spheremap-v5-equilibrium-and-dory-state-probe` (branched cleanly from latest `origin/main` in a fresh temporary workdir `/tmp/ship_kernels_spheremap_v5_$$`, cleaned up after push)
- Target directory inside repo: `experiments/spheremap_v5_equilibrium_and_dory_state_probe/`

STEPS:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and inspect `Moissanite-Labs/kernels#71` (`gh pr view 71 --repo Moissanite-Labs/kernels --json title,body`) for conventions.
2. Clone `Moissanite-Labs/kernels` cleanly into a temp directory (`mktemp -d`), create branch `feat/spheremap-v5-equilibrium-and-dory-state-probe` off `origin/main`, and copy `deliverable/.` into `experiments/spheremap_v5_equilibrium_and_dory_state_probe/`.
3. Verify inside the staged repo directory BEFORE committing:
   - `(cd experiments/spheremap_v5_equilibrium_and_dory_state_probe && sha256sum -c --status SHA256SUMS)` -> exit 0 (`75/75` files).
   - Check `git status --ignored` to ensure NO tracked/hashed files in `SHA256SUMS` were dropped by `.gitignore` (use `git add -f` only if a hashed file in `SHA256SUMS` was ignored, and verify `git ls-files` matches all 75+1 files cleanly).
   - Verify 0 `.pyc`, 0 `__pycache__`, 0 weights (`.safetensors`/`.bin`/`.pt`/`.gguf`), 0 ELF binaries, 0 `/home/` paths, 0 internal IDs.
   - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py experiments/spheremap_v5_equilibrium_and_dory_state_probe/README.md --dupes --strict` and on `RESULTS.md` both exit 0 (`0 failure(s), 0 warning(s)`).
   - Verify CPU-only replay runs cleanly in 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) without creating `__pycache__`.
4. Commit as `shahid arifuddin <shahid@askaconsult.com>` (`GIT_AUTHOR_NAME="shahid arifuddin" GIT_AUTHOR_EMAIL="shahid@askaconsult.com" GIT_COMMITTER_NAME="shahid arifuddin" GIT_COMMITTER_EMAIL="shahid@askaconsult.com"`) with a crisp, neutral commit message (zero `Co-Authored-By`, zero internal IDs).
5. Draft PR body in a temp file summarizing all three verified findings honestly (including honest Law-4 caveats: strong damping vs `K=2` shallow control, Arm C strict FAIL, live Dory exit FAIL + surgical dynamic-state perturbation table showing Conv1D+DeltaNet `10/64` vs KV `1/64`, and uncontrolled laptop power telemetry disclaimer). Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <pr_body.md> --dupes --strict` until `0 failure(s), 0 warning(s)`.
6. Push branch to `origin`, open draft PR with `gh pr create --repo Moissanite-Labs/kernels --base main --head feat/spheremap-v5-equilibrium-and-dory-state-probe --draft --title "..." --body-file ...`.
7. Live read-back check: fetch the live PR body via `gh pr view <num> --repo Moissanite-Labs/kernels --json body --jq .body > /tmp/pr_live_body.md` and run `verify_apros_gate.py /tmp/pr_live_body.md --dupes --strict` (`0 failure(s), 0 warning(s)`).
8. Poll `gh pr checks <num> --repo Moissanite-Labs/kernels` until ALL CI and CodeQL checks finish (do NOT stop while checks are pending/in_progress; allow up to 6 minutes). If any check fails, diagnose and report clearly (or fix only PR metadata/formatting without breaking verified hashes; if code fix is needed, report blocker).
9. Clean up the temp clone and write a concise receipt (`<= 45` lines) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike6_v5_eq_and_dory_bridge/NANO_SHIP_GPU_STRIKE6_PR108_RECEIPT.md`
   including exact PR number, URL, branch, commit SHA, `SHA256SUMS` status, `apros` live read-back status, exact CI + CodeQL check counts/results, and final status (`SHIPPED_CI_GREEN` or `BLOCKED`).
