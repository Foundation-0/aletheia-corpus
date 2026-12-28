# Ship PR #100 to `Moissanite-Labs/kernels`: `experiments/sm86_lut4_v2_real_llm_and_gauge/`

Ship the verified, blinded-audited (`306/306` claim-to-data match, `84/84` SHA256SUMS, `0` bare asserts, `apros 0/0`) deliverable from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/deliverable`
as a clean Pull Request to `Moissanite-Labs/kernels` under `experiments/sm86_lut4_v2_real_llm_and_gauge/`.

Write your shipping receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/NANO_SHIP_GPU_STRIKE3_PR100_RECEIPT.md`

## Mandatory Reading & Rules
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before drafting the PR title, PR body, or editing any markdown.
- Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/AUDIT_FLASH_GPU_STRIKE3_VERDICT.md` (especially Gates 1, 6, and 7) so you apply EVERY remediation item cleanly in the PR copy!
- Do NOT modify any file under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/` (only write your receipt there). Make all PR-copy fixes inside `/tmp/kernels_pr100_lut4_v2/`.
- Zero em dashes, zero internal IDs (`GPU_STRIKE*`, `LPI-*`, `SOP-*`, `Track S*`, `AUDIT-*`, `EXP-Q*`, `CS-*`, `LOCAL4*`, `CLOUD*`), zero agent/CLI/LLM vendor names (`claude`, `codex`, `gpt`, `gemini`, `mistral`, `vibe`, `opencode`), zero `/home/<user>` paths, zero `Co-Authored-By` trailers, `WEIGHTS=0`.
- Git author MUST be `shahid arifuddin <shahid@askaconsult.com>`.
- Footer rule: include `> Automated posting by agentic team with human oversight.` ONCE at the bottom of the PR body.

## Exact Execution Steps
1. **Fresh Clone into `/tmp/kernels_pr100_lut4_v2`:**
   - Clone `Moissanite-Labs/kernels` (`gh repo clone Moissanite-Labs/kernels /tmp/kernels_pr100_lut4_v2 -- --depth 1`), checkout clean branch `feat/sm86-lut4-v2-real-llm-and-gauge` from `origin/main`.
   - Inspect `experiments/README.md` (and recent PR `#68` layout `experiments/sm86_packed_lut4_and_triad_gauge/`) to match repo conventions.
2. **Copy `deliverable/` ONLY (NEVER working-tree files like `guard.sh`, `GPU_STRIKE3_RECEIPT.md`, `runner.py`, etc.!) & Apply ALL Blinded Audit Remediations:**
   - Copy all files from `deliverable/` into `/tmp/kernels_pr100_lut4_v2/experiments/sm86_lut4_v2_real_llm_and_gauge/`.
   - **Gate 1 Scrubs:** Rename `SMALL_CACHE` -> `SMALL_CKPT_DIR` in `src/decoder.py:203` & `src/states.py:119`, and `LARGE_CACHE` -> `LARGE_CKPT_DIR` in `src/audit.py:73` (and update any matching references inside `deliverable/` such as `README.md`/`reproduce*.sh` if any mention them). Verify zero occurrences of `SMALL_CACHE`, `LARGE_CACHE`, `ALETHEIA_`, `/home/`, `GPU_STRIKE`, `sprint_dec` across the entire copied folder!
   - **Gate 6 CodeQL C++/CUDA Hardening:** Read Gate 6 of `AUDIT_FLASH_GPU_STRIKE3_VERDICT.md` carefully and apply ALL 4 explicit casts (`project.cu:171`, `project.cu:176`, `project.cu:199-201`, `fit.cu:98`) PLUS double-check ALL `.cu`/`.cuh`/`.cpp`/`.hpp` files for ANY signed or unsigned 32-bit `a * b` widened to `size_t`/`int64_t`! Run syntax/compiler check on C++ files (and `nvcc -c` syntax check into `/tmp/` if available, deleting any `.o` immediately afterwards — ZERO `.o` or binaries in repo!).
   - **Gate 4 & Manifest Re-Verification:** Run `reproduce_cpu.sh` (CPU-only, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`) and verify AST `0` bare asserts across all `.py` files and `-I -B`, `-I -O -B`, `-I -B -W error` parity. Regenerate `SHA256SUMS` inside `experiments/sm86_lut4_v2_real_llm_and_gauge/` and verify `sha256sum -c SHA256SUMS` passes 100%!
   - Update `experiments/README.md` (if present and listing experiments like `#68`) with a crisp 1-line index entry, and run `verify_apros_gate.py --dupes --strict` on every added/edited markdown file (`0/0 PASS`).
3. **Commit, Push, Open PR, Wait for ALL CI + CodeQL Checks GREEN, and Verify Live Read-Back:**
   - Verify `git archive HEAD experiments/sm86_lut4_v2_real_llm_and_gauge` extracts cleanly with `0` binaries, `0` `__pycache__`, `WEIGHTS=0`, and `sha256sum -c SHA256SUMS` `100% OK`.
   - Draft `/tmp/pr100_body.md` in Raz's voice (`apros`), truthfully summarizing ALL headline wins AND honest falsifications (Design A `132.93 tok/s` / `2.294 tok/J` vs FP16 `85.58 tok/s` / `1.119 tok/J` under CUDA Graph replay, `LUT-4` winning KL `0.06645` vs NF4 `0.07353` while NF4 won raw PPL `8.643` vs `8.721`, `64/65` Dory matrices on embedding proxies, `ClockGate 0/512` flips / `0%` saved, `TRIAD-GAUGE` `PR=2.776` vs `r_99=894` -> `N*=1024`, NVML board-power disclaimer). Verify `verify_apros_gate.py /tmp/pr100_body.md --dupes --strict` -> `0/0 PASS`!
   - Commit with `git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit ...` (zero `Co-Authored-By`).
   - Push branch and open PR with `gh pr create --repo Moissanite-Labs/kernels --base main ...`.
   - Poll `gh pr checks <PR_NUM> --repo Moissanite-Labs/kernels` cleanly (sleep 20s, max 25 iterations) until ALL CI + CodeQL checks complete. If ANY check fails (including CodeQL or C++/Python lint), fix cleanly in the branch, re-verify `SHA256SUMS` & `apros`, push, and re-verify ALL GREEN!
   - Fetch live PR body via `gh pr view <PR_NUM> --repo Moissanite-Labs/kernels --json body -q .body` and run `verify_apros_gate.py --dupes --strict` -> MUST be `0/0 PASS`!
4. **Cleanup & Receipt:**
   - Delete `/tmp/kernels_pr100_lut4_v2` and `/tmp/pr100_body.md` once 100% GREEN.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/NANO_SHIP_GPU_STRIKE3_PR100_RECEIPT.md` with PR URL, PR number, commit SHA, `git archive` + `SHA256SUMS` counts, live `apros` `0/0`, and exact `gh pr checks` table.
