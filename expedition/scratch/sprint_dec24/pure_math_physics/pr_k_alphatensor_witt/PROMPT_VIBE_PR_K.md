You are packaging and opening **PR K** (our 2026 Crown-Jewel study on AlphaTensor mod-4 Witt-1 lifting, Farkas impossibility certificates, flip-graph non-invariance, and Strassen² integer ghost resurrection) in **`Foundation-0/math0`**.

Source bundle (ALL files ALREADY formally proved in Lean 4.37.1 + `leanchecker --fresh` + dual R4 3-mode verified + `sha256sum -c` 12/12 OK):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/pr_k_alphatensor_witt/`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST! Mandatory external writing rules:
- British English where relevant, crisp Raz prose, ZERO em dashes (`—`), ZERO en dashes (`–`), ZERO curly quotes (`“` `”` `’`), ZERO internal IDs (`LPI-*`, `SOP-*`, `EXP-*`, `PR K`, `PR-K`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO vendor/model/CLI names (`Grok`, `Astra`, `Mistral`, `Gemini`, `Claude`, `Codex`, `OpenAI`, `vibe`, `Carbon`, `Neon`), unique URLs only, automated-posting blockquote ONCE.
- Gate command: `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <file>` -> MUST print `PASS` with `0 failure(s), 0 warning(s)`.

Exact steps:
1. Create a clean git worktree from `[REDACTED_SECRET:unix_home_path]/Projects/math0` on latest `origin/main`:
   `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 fetch origin main`
   `rm -rf /tmp/wt_pr_k_math0 && git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree add -B feat/alphatensor-witt1-mod4-census /tmp/wt_pr_k_math0 origin/main`
2. Create folder `/tmp/wt_pr_k_math0/studies/alphatensor-witt1-mod4-census/` and copy ALL source files (`AlphaTensorWittLiftingEngine.lean`, `verify_alphatensor_witt_lifting.py`, `independent_oracle_alphatensor_witt.py`, `certs/`), copying `README_PR_K.md` -> `README.md`.
   - Do NOT alter the verified `.lean`, `.py`, or `certs/` files!
   - Check `README.md` with `verify_apros_gate.py --dupes --strict README.md` and forbidden-string grep (`/home/|LPI-|SOP-|grok|astra|mistral|gemini|claude|codex|openai|vibe|PR K|PR-K`). Only touch `README.md` if it has any gate issue or mentions `README_PR_K.md` instead of `README.md`.
3. Re-run quick sanity inside `/tmp/wt_pr_k_math0/studies/alphatensor-witt1-mod4-census/`:
   - R4 3-mode check on BOTH `verify_alphatensor_witt_lifting.py` and `independent_oracle_alphatensor_witt.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) confirming byte-identical stdout SHA-256 and `rc=0`!
   - Generate fresh `SHA256SUMS.txt` covering `README.md`, `AlphaTensorWittLiftingEngine.lean`, both `.py` scripts, and all `certs/*` files, and verify `sha256sum -c SHA256SUMS.txt` passes 100% with zero `__pycache__`!
4. Commit cleanly (`git add studies/alphatensor-witt1-mod4-census && git commit`) and push (`git push -u origin feat/alphatensor-witt1-mod4-census`).
5. Draft PR body in `/tmp/pr_k_body.md` (concise, crystal-clear technical summary of all 5 certified theorem families, exact Lean 4.37.1 `leanchecker --fresh` + dual R4 3-mode SHA-256 receipts, automated-posting blockquote ONCE), pass `verify_apros_gate.py --dupes --strict /tmp/pr_k_body.md` (**0/0 PASS**) + forbidden-string grep (0 hits).
6. Open PR via `gh pr create -R Foundation-0/math0 --base main --head feat/alphatensor-witt1-mod4-census --title "Add study: AlphaTensor mod-4 Witt-1 lifting census, flip-graph non-invariance, and Strassen-squared integer ghost resurrection" --body-file /tmp/pr_k_body.md`.
7. Live read-back verification:
   `gh pr view <NUM> -R Foundation-0/math0 --json body --jq '.body' > /tmp/pr_k_live_body.md`
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict /tmp/pr_k_live_body.md` -> MUST be **0/0 PASS**!
8. Clean up worktree (`git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree remove /tmp/wt_pr_k_math0 --force`) and write a concise receipt (PR URL, commit SHA, `sha256sum -c`, R4 SHA-256s, local + live `apros 0/0` output) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/pr_k_alphatensor_witt/PR_K_MATH0_RECEIPT.md`.
