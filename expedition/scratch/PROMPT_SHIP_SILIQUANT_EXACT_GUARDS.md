# Ship Verified Exact Quantization & Conditioning Guards PR to `Moissanite-Labs/siliquant`

An earlier non-Claude engineering run already implemented and verified `siliquant/exact_guards.py`, `tests/test_exact_guards.py`, and its standalone verifier inside `$HOME/.cache/aletheia-work/siliquant_exact_guards` (on `Moissanite-Labs/siliquant@016bb3bc`, branch `feat/exact-quantization-guards`, `55/55` pytest PASS, `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS`). It stopped before committing/pushing only because the previous prompt named `siliconcordat/siliquant` (404) instead of our canonical org repo **`Moissanite-Labs/siliquant`**.

## Your Concise Shipping Checklist (100% Non-Claude `H4`-Safe, CPU-Only, `$0` Spend)
1. **Verify Repo & Cleanliness:**
   - `cd "$HOME/.cache/aletheia-work/siliquant_exact_guards"`
   - Confirm `git remote -v` points to `https://github.com/Moissanite-Labs/siliquant.git`, confirm `gh repo view Moissanite-Labs/siliquant --json isPrivate,defaultBranchRef` (`isPrivate: false`), and check `gh pr list --repo Moissanite-Labs/siliquant --state open` + `gh issue list --repo Moissanite-Labs/siliquant --state open`.
   - Inspect `git status` and `git diff --stat`. Ensure NO stray scratch/cache/bytecode files (`__pycache__`, `.pytest_cache`) are staged.
2. **Hygiene & Re-Verification Gate (Fast):**
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan siliquant/exact_guards.py` and `$HOME/.local/bin/aletheia audit-check --safety-scan tests/test_exact_guards.py` (plus any other new/modified files in `git status`) -> confirm `PASS` & `0` findings.
   - Grep staged/new files for any internal IDs (`M2ML-`, `LPI-`, `SOP-`, `EXP-`, `CS-`, `Track S`, `AUDIT-`), `/home/`, or AI vendor/model names (`Claude`, `Gemini`, `Codex`, `Devin`, `OpenAI`, `Anthropic`, `Google`) -> if ANY appear, clean them cleanly without changing math logic and re-run `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B -m pytest tests/test_exact_guards.py` + the standalone verifier under `-I -B`, `-I -O -B`, `-I -B -W error`.
   - Confirm `git branch --show-current` is `feat/exact-quantization-guards`.
3. **Commit, Push & Open PR (`apros` Mandatory!):**
   - First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`.
   - Set local git identity: `git config user.name "Ahraz Arifuddin"` and `git config user.email "shahid@askaconsult.com"`.
   - Stage only the intended repo files (`git add siliquant/exact_guards.py tests/test_exact_guards.py ...` — inspect `git diff --cached --stat` first!) and commit cleanly (`0` `Co-Authored-By` trailers, `0` internal IDs).
   - Push cleanly: `git push -u origin feat/exact-quantization-guards`.
   - Open PR on `Moissanite-Labs/siliquant` using `gh pr create --repo Moissanite-Labs/siliquant --base main --head feat/exact-quantization-guards --title "..." --body-file - <<'EOF' ... EOF` in crisp `apros` prose documenting the 4 exact guard families (bit-aware optimal PC-WSC damping $a^*(b) = A_{\max}^2 / (3 \cdot 4^b s)$ & exact block-anisotropic regime boundary $u(m+t) < \ell(L+t)$; 7-format+INT Wilkinson PSD ejection-radius guard & sharp per-rival logit-margin box; exact weighted simplex DP mixed-precision allocator with `0` overflow; exact aligned fixed-point/microscaled accumulator bit-width $B = \operatorname{bit\_length}((2^b-1)\sum 2^{d_i})$ & SNF input-precision guard), test counts (`46` new + `9` existing = `55/55` pytest PASS, `622` exact checks/mode, `3x -I` parity), and explicit scope limits.
   - Check hosted CI (`gh pr checks <PR_URL> --repo Moissanite-Labs/siliquant`, wait briefly if workflows are running; if a trivial lint/CI issue occurs, fix and push!).
   - If `Moissanite-Labs/siliquant` has an open Breakthrough Tracker issue, post a brief `apros` comment linking the PR via `--body-file - <<'EOF'`.
4. **Cleanup & Final Receipt:**
   - Only AFTER push & PR creation succeed, remove `$HOME/.cache/aletheia-work/siliquant_exact_guards` (`rm -rf`) so `CLEANUP_OK=YES`.
   - DO NOT touch shared expedition ledgers (`cartography/*.md`, `verification/AUDIT_LOG.md`, `crystals/*.md`).
   - Overwrite `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_exact_guards_receipt.txt` (`<=22` lines) with: `VERDICT=PASS_SHIPPED`, `REPO=Moissanite-Labs/siliquant`, `PR_URL`, `COMMIT_SHA`, `TRACKER_URL`, `MODULE_PATH`, `TEST_COUNTS`, `PYTEST_STATUS`, `VERIFY_3X_I`, `CI_STATUS`, `AUDIT_CHECK`, `SAFETY_SCAN`, `H4_ZERO_CLAUDE=OK`, `THIRD_PARTY_PRS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`.
