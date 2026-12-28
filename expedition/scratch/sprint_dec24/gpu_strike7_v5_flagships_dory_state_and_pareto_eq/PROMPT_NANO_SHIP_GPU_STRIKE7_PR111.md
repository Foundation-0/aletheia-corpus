You are shipping a verified, blinded-audit-CONDITIONAL_PASS (1 tiny CodeQL loop-shadow fix `R1`) real-silicon RTX 3080 ML/CUDA deliverable to our public org repository `Moissanite-Labs/kernels` via a clean draft pull request.

STRICT RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- BEFORE drafting the PR title or body, read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` in full and follow Raz's voice strictly (British spelling where natural, zero em dashes, zero stock intros/LLM fluff, zero internal IDs like `GPU_STRIKE*`/`SOP-*`/`LPI-*`/`Track S*`/`EXP-Q*`/`AUDIT-*`/`CS-*`/`#45xx`/`ALETHEIA_*`, zero `[REDACTED_SECRET:unix_home_path]` host paths, zero agent/model/vendor names, exact once-per-thread attribution footer matching `Moissanite-Labs/kernels#72`).
- Check `gh pr view 72 --repo Moissanite-Labs/kernels --json title,body` to match the exact repo conventions and attribution footer style used on `Moissanite-Labs/kernels#72`.
- Author & committer MUST be `shahid arifuddin <shahid@askaconsult.com>` with ZERO `Co-Authored-By` trailers.
- NEVER modify any files inside the source `deliverable/` directory — copy it to a fresh temporary clone and apply `R1` ONLY inside the staged repo copy!
- NEVER push to `main` directly; push ONLY to a fresh feature branch off `origin/main` and open a draft PR (`gh pr create --draft`).

SOURCE DELIVERABLE (read-only):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike7_v5_flagships_dory_state_and_pareto_eq/deliverable/`
- Executive receipt (for accurate numbers ONLY — do not leak any internal IDs): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike7_v5_flagships_dory_state_and_pareto_eq/GPU_STRIKE7_RECEIPT.md`
- Blinded audit verdict (detailing `R1`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike7_v5_flagships_dory_state_and_pareto_eq/AUDIT_FLASH_GPU_STRIKE7_VERDICT.md`

TARGET REPO & PATH:
- Repo: `Moissanite-Labs/kernels`
- Branch: `feat/v5-flagships-dory-state-and-pareto-eq` (branched cleanly from latest `origin/main` in a fresh temporary workdir `mktemp -d`, cleaned up after push)
- Target directory inside repo: `experiments/v5_flagships_dory_state_and_pareto_eq/`

STEPS:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and inspect `Moissanite-Labs/kernels#72` (`gh pr view 72 --repo Moissanite-Labs/kernels --json title,body`).
2. Clone `Moissanite-Labs/kernels` cleanly into a temp directory (`mktemp -d`), create branch `feat/v5-flagships-dory-state-and-pareto-eq` off `origin/main`, and copy `deliverable/.` into `experiments/v5_flagships_dory_state_and_pareto_eq/`.
3. **Apply `R1` cleanly inside the staged copy ONLY:**
   - Inspect `experiments/v5_flagships_dory_state_and_pareto_eq/src/bridge.py` around lines 410–455 where outer `for i, t in enumerate(seq):` at `:414` is shadowed by inner `for t, ...` loops at `:441` and `:444`.
   - Rename the inner loop variable `t` at `:441` and `:444` (and its references inside those two inner loops ONLY!) to a clear non-shadowing name like `state_tensor` (or `tensor_buf`).
   - Run an AST scan across ALL `.py` files under `experiments/v5_flagships_dory_state_and_pareto_eq/` confirming ZERO shadowed nested loop variables AND ZERO bare `assert`s!
   - Update ONLY `src/bridge.py`'s SHA-256 entry in `experiments/v5_flagships_dory_state_and_pareto_eq/SHA256SUMS` (and check whether `RESULTS.md` or any receipt embeds `src/bridge.py`'s hash — if NOT, leave all other 86 files byte-for-byte untouched!).
   - Verify `(cd experiments/v5_flagships_dory_state_and_pareto_eq && sha256sum -c --status SHA256SUMS)` exits 0 (`87/87 OK`)!
4. Run full pre-commit verification inside the staged repo:
   - Check `git check-ignore` on all 87 hashed files + `SHA256SUMS` -> confirm all 88 files tracked cleanly (`git ls-files`).
   - Confirm 0 `.pyc`, 0 `__pycache__`, 0 weights (`.safetensors`/`.bin`/`.pt`/`.gguf`), 0 ELF binaries, 0 `/home/` paths, 0 internal IDs, 0 agent/vendor names.
   - Run `nvcc -arch=sm_86 -std=c++17 -O3 -Xcompiler=-Wall,-Wextra,-Werror,-Wconversion -c` on all `.cu` files to `/tmp/nano_g7_*.o` -> exit 0, 0 warnings, delete `.o` files.
   - Run `reproduce_cpu.sh` (or 3-mode CPU replay `-I -B`, `-I -O -B`, `-I -B -W error` with `PYTHONDONTWRITEBYTECODE=1`) -> exit 0, byte-identical output, 0 `__pycache__` created!
   - Run `verify_apros_gate.py --dupes --strict` on `README.md` and `RESULTS.md` -> both `0 failure(s), 0 warning(s)`.
5. Commit as `shahid arifuddin <shahid@askaconsult.com>` with zero `Co-Authored-By` trailers and a crisp neutral commit message.
6. Draft the PR body in a temp file honestly summarizing all three experiments (Pareto-dominating Equilibrium Looped LM across 3 seeds: `1,024/1,024` hard multi-hop vs `52/53/47` matched fixed-`K=2` shallow controls, `1.313-1.319x` speed & `1.313-1.322x` tok/J at fused batch 2,048 with `0/6,144` flips, `1.210-1.215x` at batch 1; Nemotron-3.5-Decision-8B v5 `KL 0.03243` vs `0.04042` v3 & `0.03846` NF4, `926/1,024` Top-1, causal diagnostic caveat; Dory-2.0-4B 65/65 FAIL vs release-layout follow-up `KL 0.06278`, `88.13%` Top-1, `19.500 tok/s`; Dory live early-exit FAIL with surgical perturbation table `freeze-ring-delta 10/64 KL 0.10522` vs `transfer-all KL 0.03244`, `short-read 16/64`; interrupted conditional-graph attempt and uncontrolled laptop board-only NVML telemetry disclaimer). Run `verify_apros_gate.py <pr_body.md> --dupes --strict` until `0 failure(s), 0 warning(s)`.
7. Push branch to `origin`, open draft PR with `gh pr create --repo Moissanite-Labs/kernels --base main --head feat/v5-flagships-dory-state-and-pareto-eq --draft --title "..." --body-file ...`.
8. Live read-back check: fetch live PR body via `gh pr view <num> --repo Moissanite-Labs/kernels --json body --jq .body > /tmp/pr_g7_live.md` and run `verify_apros_gate.py /tmp/pr_g7_live.md --dupes --strict` (`0 failure(s), 0 warning(s)`).
9. Poll `gh pr checks <num> --repo Moissanite-Labs/kernels` until ALL CI and CodeQL checks finish (allow up to 6 minutes; verify 25/25 PASS, 0 failures).
10. Clean up temp directories and write a concise receipt (`<= 45` lines) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike7_v5_flagships_dory_state_and_pareto_eq/NANO_SHIP_GPU_STRIKE7_PR111_RECEIPT.md`
    including exact PR number, URL, branch, commit SHA, R1 fix details, `SHA256SUMS` status (`87/87 OK`), `apros` live read-back status, exact CI + CodeQL check results, and final status (`SHIPPED_CI_GREEN` or `BLOCKED`).
