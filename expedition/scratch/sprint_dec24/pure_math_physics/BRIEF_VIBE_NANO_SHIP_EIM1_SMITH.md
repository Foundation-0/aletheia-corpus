# Ship `studies/eim1_metallic_clock_smith_factors/` PR to `Foundation-0/math0`

## Source Bundle (Already Sealed, Blinded-Audited P0:0 | P1:0, ALL 11 P2s Closed & Re-Verified)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/eim1_metallic_clock_smith_factors/`
(9 files: `README.md`, `MANUSCRIPT.md`, `verify_eim1_smith.py`, `independent_oracle.py`, `mutate_eim1_smith.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).

## Steps (Execute Cleanly Using `/dev/shm` Isolated Worktree)
1. **Fetch latest `origin/main` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`:**
   - Do NOT touch the working tree or branch checked out at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`!
   - Run `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 fetch origin main`
2. **Create isolated worktree in `/dev/shm`:**
   - Remove any stale `/dev/shm/wt-math0-eim1-smith` first if present (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-eim1-smith 2>/dev/null || rm -rf /dev/shm/wt-math0-eim1-smith`).
   - Run `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree add -b feat/eim1-metallic-clock-smith-factors /dev/shm/wt-math0-eim1-smith origin/main`
   - Never run `git checkout` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`!
3. **Stage and verify inside worktree:**
   - Copy all 9 files from `eim1_metallic_clock_smith_factors/` cleanly (preserving exact filenames so `SHA256SUMS.txt` stays 100% intact!) into:
     `/dev/shm/wt-math0-eim1-smith/studies/eim1_metallic_clock_smith_factors/`
   - Inside `/dev/shm/wt-math0-eim1-smith/studies/eim1_metallic_clock_smith_factors/`, re-run:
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
     - Exact invariant-factor / Smith normal form classification of periodic return counts for the greedy metallic clock ($\beta^2 = m\beta + 1$): $q^2$ periodic points in $q^{-1}\mathbb{Z}[\beta] \cap [0,1)$, exact return count $\gcd(q,\delta_1)\gcd(q,\delta_2)$ after $n$ steps with $\delta_1 = \gcd(U_n, U_{n-1}-1)$ and $\delta_2 = |\det(M^n - I)|/\delta_1$, unifying and generalizing the earlier return-grid spacing formula across all positive integers $m$ and moduli $q$, with confirmed prior-art context (Schmidt 1980, Hama and Imahashi 1997, Ito and Rao 2005).
     - Exact verification summary (independent primary and oracle exact-arithmetic engines, full $q^2$ residue-pair enumeration probes at $q = 180, 240, 720, 1440$, `34/34` paired semantic mutants, `15/15` certificate mutants, `6/6` crash controls rejected in both engines, 3-mode byte-identical stdout parity, `0444/0555` read-only copy pass, `8/8` SHA-256).
     - Zero internal IDs, zero model/CLI names, zero em/en dashes or spaced `--`, zero internal `R4` jargon in PR title or body prose!
   - Commit inside `/dev/shm/wt-math0-eim1-smith` with a clean grounded commit message.
   - Push branch `feat/eim1-metallic-clock-smith-factors` to `origin`.
   - Draft the PR body to `/dev/shm/pr_eim1_smith_body.md` in Raz's concise prose (`apros`).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_eim1_smith_body.md` -> MUST pass `0` failures, `0` warnings!
   - Open PR: `gh pr create --repo Foundation-0/math0 --base main --head feat/eim1-metallic-clock-smith-factors --title "..." --body-file /dev/shm/pr_eim1_smith_body.md`
   - Fetch the LIVE PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > /dev/shm/pr_eim1_smith_live.md` and run `verify_apros_gate.py --dupes --strict /dev/shm/pr_eim1_smith_live.md` -> MUST pass `0/0`! (If not, `gh pr edit` until `0/0`.)
5. **Cleanup & Receipt:**
   - Remove the temporary worktree: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-eim1-smith` and remove `/dev/shm/pr_eim1_smith_*.md`.
   - Write a concise `<= 18`-line receipt containing the PR URL, branch, commit SHA, file count, 3-mode stdout SHA256, `SHA256SUMS.txt` count, staged+live `apros 0/0`, and `PYCACHE=0` to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_EIM1_SMITH_PR_RECEIPT.md`
