You have two connected tasks in `$HOME/Projects/expedition/scratch/sprint_dec24/portal_dec26_tensorxray_llkv`:

### Task 1 — Seal `EXP-1` Findings (`FINDINGS_EXP1_BBP.md` + `SHA256SUMS_EXP1`)
1. Inspect `EXP1_FULL_DIRECT.log`, `EXP1_SUPP_DIRECT.log`, and the generated JSON receipts (`exp1_*.json`) in `$HOME/Projects/expedition/scratch/sprint_dec24/portal_dec26_tensorxray_llkv`.
2. Verify all JSON receipts are complete (180 `Spark-X2.6-4B` matrices + 154 `Nanbeige4.3-3B` matrices, both main cliff check and supplement `k95` + rounded-vs-unrounded BBP comparison).
3. Run a quick read-only Python check (`PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" python3 -I -B`) verifying:
   - Exact Spearman $\rho$, p-values, permutation-null bounds, and top-cliff rankings for `BBP` (exact vs 5-decimal rounded), `PR` (participation ratio), `k95`, `kurtosis`, `max/rms`, and any other measured metric vs `LUT4` quantization cliffs (`Spark-X2.6-4B` and `Nanbeige4.3-3B`, explicitly highlighting `Spark L35.down_proj`!).
   - Exact discrepancy count / max delta caused by `tensor-xray`'s 5-decimal rounding of the BBP threshold (honest result — report exact numbers whether large or small!).
4. Generate sorted `SHA256SUMS_EXP1` covering `exp1_bbp_cliff_check.py`, `exp1_bbp_supplement.py`, the `exp1_*.json` receipts, `EXP1_FULL_DIRECT.log`, `EXP1_SUPP_DIRECT.log`, and `FINDINGS_EXP1_BBP.md` (write `FINDINGS_EXP1_BBP.md` FIRST, then hash, then verify `sha256sum -c SHA256SUMS_EXP1`).
5. Write `FINDINGS_EXP1_BBP.md` (`<=35` lines) with exact tables, honest verdicts (distinguishing what predicts `LUT4` cliffs strongly vs what fails!), exact upstream bug-fix PR URL (from Task 2), and `SHA256SUMS_EXP1` verification status.

### Task 2 — Clean Minimal Upstream Bug-Fix PR to `jacksonjp0311-gif/tensor-xray` (Approved Third-Party Contribution)
1. Check `gh api repos/jacksonjp0311-gif/tensor-xray` (archived?, license?, default branch?) and `gh pr list --repo jacksonjp0311-gif/tensor-xray --state all --limit 20` + `gh issue list --repo jacksonjp0311-gif/tensor-xray --state open --limit 20` so we NEVER duplicate an existing PR or violate repo rules. Check for `CONTRIBUTING.md` if present.
2. Clone `jacksonjp0311-gif/tensor-xray` cleanly into `$HOME/Projects/expedition/scratch/sprint_dec24/portal_dec26_tensorxray_llkv/tensor_xray_pr_work` (fresh clone of upstream `main`).
3. Verify each suspected upstream bug DIRECTLY against upstream `main` source code BEFORE patching:
   - Bug A: `E4M3FN_LUT` `NameError` in FP8 dequantization path (confirm exact file:line & reproducing test that fails on `main`!).
   - Bug B: FP8 scale key mismatch (`.scale` vs `_scale_inv` or whatever exact bug exists in `main` — confirm exact file:line & reproducing test that fails on `main`!).
   - Bug C: 5-decimal BBP rounding (`round(..., 5)` or precision loss on BBP threshold — ONLY include if it is genuinely a clear bug/precision defect in upstream `main` with a clean minimal fix; if harmless display formatting, leave it out or note honestly!).
4. Keep the patch **razor-minimal, surgical, and zero-fluff**:
   - Touch ONLY the exact buggy lines + add a concise, self-contained stdlib/numpy regression test file (matching the repo's test layout & conventions) that **FAILS before our patch and PASSES after our patch**!
   - Run the repo's full existing test suite + our new regression tests in 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, using `$HOME/.venvs/aletheia-gpu/bin/python3` if torch/numpy needed). Zero bare `assert`s in any new non-pytest helper; zero `/home/` paths; zero internal workflow IDs (`Track S*`/`EXP-Q*`/`SOP-*`/`CS-*`/`LPI-*`); zero model/vendor/CLI names; zero weight files; zero unrelated formatting diffs!
5. Fork (`gh repo fork jacksonjp0311-gif/tensor-xray --remote=true` or use existing fork under `ahrazzle`), push a clean descriptive branch (e.g. `fix/fp8-dequant-bugs`), draft `PR_BODY_TENSOR_XRAY.md` following `$HOME/.agents/skills/apros/SKILL.md` (concise, direct, Raz's voice, zero em-dashes, zero stock praise/fluff, exact file:line root causes + before/after test output, ending with `> Automated posting by agentic team with human oversight.`).
6. Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" PR_BODY_TENSOR_XRAY.md --dupes --strict` (`0/0` mandatory!).
7. Open the PR via `gh pr create --repo jacksonjp0311-gif/tensor-xray --body-file PR_BODY_TENSOR_XRAY.md ...`, read back the LIVE PR body via `gh pr view <num> --repo jacksonjp0311-gif/tensor-xray --json body -q .body > live_pr_body.md`, and run `verify_apros_gate.py live_pr_body.md --dupes --strict` (`0/0`!).
8. Record the exact live PR URL, commit SHA, diffstat, test results, and live read-back `apros 0/0` result inside `FINDINGS_EXP1_BBP.md`!
