# Ship 2027 Trophy PR #2 to Foundation-0/math0: SignedSplitShiftFlow

Stage directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/math0_pr_stage`
Files to ship:
- `studies/signed-split-shift-flow/SignedSplitShiftFlow.lean`
- `studies/signed-split-shift-flow/verify_miracle1_theorem.py`
- `studies/signed-split-shift-flow/README.md`
- `studies/signed-split-shift-flow/PROOF.md`
- `studies/signed-split-shift-flow/SHA256SUMS.txt`
PR body file: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/math0_pr_stage/PR_BODY.md`

Steps (run cleanly, zero shortcuts):
1. Pre-flight check on staged files:
   - Run `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/math0_pr_stage/studies/signed-split-shift-flow && sha256sum -c SHA256SUMS.txt)` -> must be `4/4 OK`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `PROOF.md`, and `PR_BODY.md` -> must be `0/0 PASS`!
   - Confirm ZERO `/home/` host paths, ZERO `.olean` binaries, ZERO internal IDs (`LPI-`, `SOP-`, `Phase-0`, `Pilot`, `Miracle 1`, `Wave-`), ZERO AI vendor/model names (`Gemini`, `Codex`, `Claude`, `Astra`, `Neon`, `Mistral`, `Grok`) across ALL 5 files + `PR_BODY.md`!
2. Clone `Foundation-0/math0` freshly into a temp dir `/tmp/math0_ship_miracle1_$$` (`gh repo clone Foundation-0/math0 ... -- --depth 1`), create branch `feat/signed-split-shift-flow` from `main`.
3. Copy ONLY the 5 verified files into `studies/signed-split-shift-flow/` inside the clone. Verify `(cd studies/signed-split-shift-flow && sha256sum -c SHA256SUMS.txt)` and `git status` shows ONLY those 5 new files.
4. Commit cleanly (conventional commit message, e.g., `feat(studies): formalise signed split-shift flow periodicity and irrational boundary`) and `git push -u origin feat/signed-split-shift-flow`.
5. Open the PR on `Foundation-0/math0` targeting `main` using `gh pr create --repo Foundation-0/math0 --base main --head feat/signed-split-shift-flow --title "Signed split-shift flow: rational periodicity and quadratic non-periodicity" --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/math0_pr_stage/PR_BODY.md`.
6. LIVE READ-BACK GATE (SOP-24 MANDATORY!):
   - Run `gh pr view <PR_URL> --json title,body,url,headRefName,files` and save the live `body` to `/tmp/live_pr_miracle1_body.md`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /tmp/live_pr_miracle1_body.md` -> MUST PASS `0/0`!
7. Clean up `/tmp/math0_ship_miracle1_$$` and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/math0_pr_stage/MATH0_PR_RECEIPT.md` (<=25 lines) with: PR URL, branch, commit SHA, `sha256sum -c` 4/4 OK, staged & live read-back `apros --dupes --strict` 0/0 PASS, leak scan = 0.
