You are shipping an independently audited real-RTX-3080 inference-architecture & `SphereMap v4` real-weight quantization benchmark study to `Moissanite-Labs/weft-loom`, applying the exact Gate-1 hygiene scrubs inside the isolated PR copy BEFORE pushing!

### Source Deliverable (READ-ONLY — NEVER mutate source!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike1_inference_arch_rtx3080/deliverable`
- Verified Gates 2–7 PASS (`1,152/1,152` Meridian bridge vs `1/1,152` neural; `300,473/497,664` ClockGate saved with `0` flips; `39/40` real weight tiles `0.079198` Mixed-4 vs `0.090441` v3, `W80` `36/39`; all 9 SM 86 kernel cells + NVML energy; `0/0` `apros` on `README.md` & `RESULTS.md`; `WEIGHTS=0`).

### Target Repo & Branch
- Repo: `Moissanite-Labs/weft-loom`
- Branch: `feat/rtx3080-inference-arch-spheremap-v4-study` (fresh off `origin/main`)
- Path in repo: `experiments/rtx3080-inference-arch-spheremap-v4-study/`
- **CRITICAL CI REQUIREMENT (`indexes` job):** Add a matching row in `experiments/README.md` (status `` `pilot` ``) and run `python3 -I -B scripts/check_index.py` (must exit 0!) before committing!

### Exact Protocol
1. Clone `Moissanite-Labs/weft-loom` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr93_weft_loom_rtx3080_study`.
2. Verify source baseline `sha256sum -c SHA256SUMS` is `38/38 OK`.
3. Copy ONLY the 39 files (38 hashed + `SHA256SUMS`) from `deliverable/` into `experiments/rtx3080-inference-arch-spheremap-v4-study/` inside the clone.
4. **Apply the exact Gate-1 hygiene scrubs IN THE PR COPY ONLY:**
   - `run.sh:6-7`: replace absolute `/home/<user>/...` paths and internal venv/project paths with clean portable environment variables with sensible defaults (e.g. `PYTHON_BIN="${PYTHON_BIN:-python3}"` and optional `GUARD_CMD="${GUARD_CMD:-}"`).
   - `README.md:12` and `runtime.py:49`: scrub any internal project/worker identifier (`aletheia` / `gpu_strike` / internal slug) cleanly.
   - `weights.py`: keep public upstream Hugging Face model repo IDs (`Qwen/...`, etc.) as standard public benchmark references, ensure zero `/home/<user>` paths (use `os.environ.get("HF_HOME", ...)` / `~/.cache/huggingface`), and check zero internal identifiers.
   - `verify.py`: extend its leak check across all text files in the directory (excluding its own regex pattern line, or construct regex dynamically so no literal forbidden token appears!).
5. **Clean CPU Verification Inside PR Copy (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`):**
   - Run `python3 -I -B verify.py`, `python3 -I -O -B verify.py`, `python3 -I -B -W error verify.py`, `python3 -I -B fixtures.py`, and `python3 -I -B summarize.py` — confirm ALL pass exit 0 and `summary.json` matches identically!
   - Remove any `__pycache__` created during verification.
   - Recompute `SHA256SUMS` over the exact 38 deliverable files and verify `sha256sum -c SHA256SUMS` passes `38/38 OK`.
6. **Hygiene & Prose Gates:**
   - Case-insensitive grep across all added files for `/home/|sprint_dec|local4[0-9]|local5[0-9]|lpi-|exp-q|sop-|cs-|track s|\.html|co-authored-by|gpu_strike`: must be **0 matches**!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on `README.md` and `RESULTS.md` (`0` failures, `0` warnings!).
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly and draft a crisp, honest PR body `/tmp/pr93_body.md` in Raz's voice reporting BOTH wins (`1,152/1,152` Meridian bridge, `300,473` ClockGate iterations saved with `0` flips, `SphereMap v4` Mixed-4 `0.0792` vs v3 `0.0904`, `W80` `36/39`, zero FP32/BF16 birth shock) AND honest nulls (graph reachability near chance, Fold80 lost `40/40`, no confirmed kurtosis crossover, naive per-batch Triton LUT-4 lost all 9 cells to FP16 because weights were not reused across batch members, NVML board-power disclaimer). End with exactly one footer line:
     `> Automated posting by agentic team with human oversight.`
   - Verify `verify_apros_gate.py /tmp/pr93_body.md --dupes --strict` passes `0/0`!
7. **Index, Commit, Archive Check, Push & Open PR:**
   - Update `experiments/README.md` with the matching row (`pilot`) and confirm `python3 -I -B scripts/check_index.py` exits 0!
   - Stage via `git add -f`, commit with `--author="shahid arifuddin <shahid@askaconsult.com>"` (NO `Co-Authored-By`).
   - Verify `git archive HEAD:experiments/rtx3080-inference-arch-spheremap-v4-study | tar -x -C /tmp/pr93_check && (cd /tmp/pr93_check && sha256sum -c SHA256SUMS)` passes `38/38 OK`!
   - Push `git push -u origin feat/rtx3080-inference-arch-spheremap-v4-study` and open PR against `Moissanite-Labs/weft-loom:main`.
   - Re-fetch live PR body (`gh pr view <PR_NUM> --repo Moissanite-Labs/weft-loom --json body -q .body > /tmp/pr93_live.md`) and verify `verify_apros_gate.py /tmp/pr93_live.md --dupes --strict` passes `0/0`!
8. **Watch ALL CI & CodeQL Checks:**
   - Run `gh pr checks <PR_NUM> --repo Moissanite-Labs/weft-loom --watch` (up to 6 min). Confirm ALL Actions CI (`indexes` included) AND CodeQL pass 100% GREEN!
9. **Clean Teardown & Receipt (`<=35` lines):**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr93_weft_loom_rtx3080_study` (`chmod -R u+w` first), `/tmp/pr93_*`.
   - Verify source deliverable `sha256sum -c SHA256SUMS` is still `38/38 OK` untouched!
   - Write receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike1_inference_arch_rtx3080/NANO_SHIP_GPU_STRIKE1_RECEIPT.md`
     with PR URL, commit SHA, Gate-1 fixes applied, `38/38` `git archive` OK, `0/0` live `apros`, and 100% GREEN CI status.
