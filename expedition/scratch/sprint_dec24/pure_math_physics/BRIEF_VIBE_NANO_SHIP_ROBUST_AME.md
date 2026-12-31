# Ship `studies/qec_terwilliger_robust_ame_purity_gaps/` PR to `Foundation-0/math0`

## Source Bundle (Already Sealed, Blinded-Audited P0:0 | P1:0, ALL 4 P2s Closed & Re-Verified)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/qec_terwilliger_robust_ame_purity_gaps/`
(9 files: `README.md`, `MANUSCRIPT.md`, `verify_robust_ame.py`, `independent_oracle.py`, `mutate_robust_ame.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).

## Steps (Execute Cleanly Using `/dev/shm` Isolated Worktree)
1. **Fetch latest `origin/main` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`:**
   - Do NOT touch the working tree or branch checked out at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`!
   - Run `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 fetch origin main`
2. **Create isolated worktree in `/dev/shm`:**
   - Remove any stale `/dev/shm/wt-math0-robust-ame` first if present (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-robust-ame 2>/dev/null || rm -rf /dev/shm/wt-math0-robust-ame`).
   - Run `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree add -b feat/qec-terwilliger-robust-ame-purity-gaps /dev/shm/wt-math0-robust-ame origin/main`
   - Never run `git checkout` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`!
3. **Stage and verify inside worktree:**
   - Copy all 9 files from `qec_terwilliger_robust_ame_purity_gaps/` cleanly (preserving exact filenames so `SHA256SUMS.txt` stays 100% intact!) into:
     `/dev/shm/wt-math0-robust-ame/studies/qec_terwilliger_robust_ame_purity_gaps/`
   - Inside `/dev/shm/wt-math0-robust-ame/studies/qec_terwilliger_robust_ame_purity_gaps/`, re-run:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check`
     - Confirm all 3 exit `0` with identical stdout SHA-256 and empty stderr!
     - `sha256sum -c SHA256SUMS.txt` (`8/8` OK)
     - `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` (`0/0`)
   - Confirm zero secrets, zero `/home/` paths in tracked files, zero internal tracking IDs (`LPI-`, `SOL-`, `OPUS-`, `ASTRA-`, `VIBE-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`) in `.md` files.
4. **Commit, push, and open PR (with strict `apros` gate on staged AND live PR body!):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND read `README.md` and `MANUSCRIPT.md` inside the bundle first so every mathematical claim in the PR title and body is 100% grounded!
   - Ground the PR title and body strictly in `README.md` and `MANUSCRIPT.md`:
     - Exact rational quantitative lower bounds on marginal excess purity relative to maximal mixing across 28 AME swap-contradiction parameter triples (`t = 4*floor(n/4)` for `12 <= n <= 25`, `D in {2,3,4}`), ranging from `1461/5671021969408` to `9/14752`, including `80/248589` for 12 qutrits (`(12, 3, 12)`), plus the rank-3 signed projector moment control (`-1/486`, 12 terms of `-1/27` among 216 ordered pairs).
     - Independent exact-arithmetic verification (primary builds polynomials from linear factors, oracle evaluates Krawtchouk/binomial sums independently; `32/32` paired source mutants rejected mathematically, `16` altered certificates refused in both engines, certificate-stage crash separation + `12`+ crash controls with `crash_as_kill=0`, hardened AST exactness scan + guard controls, 3-mode byte-identical stdout parity, `0444/0555` RO copy pass, `8/8` SHA-256).
     - Zero internal IDs, zero model/CLI names, zero em/en dashes or spaced `--`, zero internal `R4` jargon in PR title or body prose!
   - Commit inside `/dev/shm/wt-math0-robust-ame` with a clean grounded commit message.
   - Push branch `feat/qec-terwilliger-robust-ame-purity-gaps` to `origin`.
   - Draft the PR body to `/dev/shm/pr_robust_ame_body.md` in Raz's concise prose (`apros`).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_robust_ame_body.md` -> MUST pass `0` failures, `0` warnings!
   - Open PR: `gh pr create --repo Foundation-0/math0 --base main --head feat/qec-terwilliger-robust-ame-purity-gaps --title "..." --body-file /dev/shm/pr_robust_ame_body.md`
   - Fetch the LIVE PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > /dev/shm/pr_robust_ame_live.md` and run `verify_apros_gate.py --dupes --strict /dev/shm/pr_robust_ame_live.md` -> MUST pass `0/0`! (If not, `gh pr edit` until `0/0`.)
5. **Cleanup & Receipt:**
   - Remove the temporary worktree: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-robust-ame` and remove `/dev/shm/pr_robust_ame_*.md`.
   - Write a concise `<= 18`-line receipt containing the PR URL, branch, commit SHA, file count, 3-mode stdout SHA256, `SHA256SUMS.txt` count, staged+live `apros 0/0`, and `PYCACHE=0` to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_ROBUST_AME_PR_RECEIPT.md`
