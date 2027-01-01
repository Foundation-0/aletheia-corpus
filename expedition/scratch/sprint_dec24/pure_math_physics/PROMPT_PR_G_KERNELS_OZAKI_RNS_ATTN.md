# PR G Packaging Task — `Moissanite-Labs/kernels` (Ozaki/RNS Exact-Mantissa Attention Benchmark + SOP-27 Why-Peel on `SM_86`)

## Source Artifacts (Verified `6/6 OK` via `SHA256SUMS.txt`)
Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave3_ozaki_rns_attention_sm86/`
Files to check & include cleanly under a dedicated study folder in `Moissanite-Labs/kernels` (check existing folder naming convention in `Moissanite-Labs/kernels`, e.g. `studies/ozaki_rns_attention_sm86/` or alongside the recent `kernels#123` study directory — inspect `git log -n 5` / `ls` of `Moissanite-Labs/kernels` first!):
- `ozaki_rns_attention_sm86.py`
- `RTX3080_OZAKI_RNS_ATTENTION_RECEIPT.json`
- `verify_ozaki_rns_attention.py`
- `OZAKI_RNS_ATTENTION_REPORT.md`
- `SOP27_WHY_PEEL_OZAKI_RNS_ATTENTION.md`
- `README.md` (write a crisp, clear study README!)
- `SHA256SUMS.txt` (re-sealed over the committed study directory files!)

## Strict Pre-Push Hygiene & Verification Rules
1. **MANDATORY `apros` Skill Gate (`SOP-24`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - ALL Markdown prose (`README.md`, sanitized copies of `OZAKI_RNS_ATTENTION_REPORT.md` and `SOP27_WHY_PEEL_OZAKI_RNS_ATTENTION.md`, and the PR title + body) MUST pass:
     ```bash
     python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>
     ```
     with **0 errors and 0 warnings (`0/0`)**!
   - British English (`normalised`, `generalises`, `optimisation`, `behaviour`), ZERO em-dashes (`—`), ZERO en-dashes (`–`), ZERO curly quotes (`“”‘’`), ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `K-06`, `EXP-Q*`, `Track S*`, `Wave 3*`, `#8896`, `#8900`), ZERO `[REDACTED_SECRET:unix_home_path]` unix host paths, ZERO model/vendor/CLI names!
   - Strip any internal IDs (`SOP-25`, `SOP-27`, `K-06`, `Wave 3B`, `#8896`, `[REDACTED_SECRET:unix_home_path]/...`) from the committed Markdown copies (replace with plain mathematical/technical terms like `roofline inversion analysis`, `false-bedrock audit`, `hardware resource guard`, `RTX 3080 SM_86`), and also strip `[REDACTED_SECRET:unix_home_path]/...` paths from JSON metadata if present (recomputing `SHA256SUMS.txt` cleanly without altering numerical measurements!).
   - Keep `UNCONTROLLED_LAPTOP_NOT_CLAIMED` thermal/power telemetry disclaimer explicit and honest (laptop RTX 3080 `SM_86`, 55.19 W mean NVML power over 104.4 s, peak 1444 MiB, teardown 0 B; G1 PASS, G2 FALSIFIED on eager PyTorch prototype, G3 PASS; false-bedrock audit showing why `48.8x/21` is not the true fused Tensor-Core ceiling and isolating `~8.5-10.5x` fused Tensor-Core headroom vs the `72 N^2` CRT bandwidth floor).
   - Include the standard automated-posting attribution blockquote at the top of the PR body, and verify ZERO duplicate URLs (`--dupes`).
2. **R4 3-Mode Verification on Committed Verifier:**
   - Run `verify_ozaki_rns_attention.py` in all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) or system `python3` (whichever has no missing deps — test pure stdlib first) and confirm byte-identical stdout + `0` bare `assert`s + `0` secrets!
3. **Git Workflow (Branch-Protected PR-First `SOP-11b`):**
   - Check out a fresh branch from `origin/main` in a clean worktree/clone of `Moissanite-Labs/kernels` (check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/` or clone cleanly into `/tmp/pr_g_kernels_ozaki_rns` — do NOT disturb any dirty working trees!).
   - Check `gh api repos/Moissanite-Labs/kernels/code-scanning/default-setup --jq .state 2>/dev/null` (do NOT touch workflows).
   - Commit cleanly on branch `feat/ozaki-rns-attention-sm86-study`, push standalone (`git push -u origin feat/ozaki-rns-attention-sm86-study`), and open PR via `gh pr create --repo Moissanite-Labs/kernels ...`.
   - **LIVE READ-BACK CHECK:** Fetch the live PR body via `gh pr view <num> --repo Moissanite-Labs/kernels --json body --jq .body > /tmp/pr_g_live_body.md` and run `verify_apros_gate.py --dupes --strict /tmp/pr_g_live_body.md` -> MUST pass `0/0`! (If any issue, `gh pr edit` and re-verify!)
4. **Receipt:**
   - Write a compact receipt (`<=25` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PR_G_KERNELS_OZAKI_RNS_RECEIPT.md` with PR URL, commit SHA, committed file SHA-256s, R4 3-mode stdout hash, and live `apros --dupes --strict 0/0` confirmation.
