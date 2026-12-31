# Ship `studies/ore_strong_double_cover_classification/` PR to `Foundation-0/math0`

## Source Bundle (Already Sealed, Blinded-Audited P0:0 | P1:0, ALL 10 P2s Closed & Re-Verified)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ore_strong_double_cover_classification/`
(9 files: `README.md`, `MANUSCRIPT.md`, `verify_ore_strong.py`, `independent_oracle.py`, `mutate_ore_strong.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).

## Steps (Execute Cleanly Using `/dev/shm` Isolated Worktree)
1. **Fetch latest `origin/main` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`:**
   - Do NOT touch the working tree or branch checked out at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`!
   - Run `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 fetch origin main`
2. **Create isolated worktree in `/dev/shm`:**
   - Remove any stale `/dev/shm/wt-math0-orestrong` first if present (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-orestrong 2>/dev/null || rm -rf /dev/shm/wt-math0-orestrong`).
   - Run `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree add -b feat/ore-strong-double-cover-classification /dev/shm/wt-math0-orestrong origin/main`
   - Never run `git checkout` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`!
3. **Stage and verify inside worktree:**
   - Copy all 9 files from `ore_strong_double_cover_classification/` cleanly (preserving exact filenames so `SHA256SUMS.txt` stays 100% intact!) into:
     `/dev/shm/wt-math0-orestrong/studies/ore_strong_double_cover_classification/`
   - Inside `/dev/shm/wt-math0-orestrong/studies/ore_strong_double_cover_classification/`, re-run:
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
     - Exact classification of strong chromatic index for double covers of complete bipartite graphs $K_{p,q}$: $\chi'_s = pq$ if and only if the normalized binary sign matrix $S$ has $\mathbb{F}_2$-rank at most $1$; whenever $\operatorname{rank}_{\mathbb{F}_2}(S) \ge 2$, $\chi'_s \le pq - 1$ via line-graph distance $\ge 3$ color sharing, plus the diagonal-triple packing upper bound $\chi'_s \le pq - t$ (explicitly noting it uses only diagonal triples, need not be tight, and claims no exact value at rank $\ge 2$).
     - Exact verification summary (exhaustive check of all 597 normalized matrices, 87 at rank $\le 1$ and 510 at rank $\ge 2$, 8 structured examples, switched non-bipartite $C_5$ lift test, `34` paired semantic math mutants, `10` certificate tamper cases, `48` live crash injections across 6 exception classes, 3-mode byte-identical stdout parity, `0444/0555` read-only copy pass, `8/8` SHA-256).
     - Zero internal IDs, zero model/CLI names, zero em/en dashes or spaced `--`, zero internal `R4` jargon in PR title or body prose!
   - Commit inside `/dev/shm/wt-math0-orestrong` with a clean grounded commit message.
   - Push branch `feat/ore-strong-double-cover-classification` to `origin`.
   - Draft the PR body to `/dev/shm/pr_orestrong_body.md` in Raz's concise prose (`apros`).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_orestrong_body.md` -> MUST pass `0` failures, `0` warnings!
   - Open PR: `gh pr create --repo Foundation-0/math0 --base main --head feat/ore-strong-double-cover-classification --title "..." --body-file /dev/shm/pr_orestrong_body.md`
   - Fetch the LIVE PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > /dev/shm/pr_orestrong_live.md` and run `verify_apros_gate.py --dupes --strict /dev/shm/pr_orestrong_live.md` -> MUST pass `0/0`! (If not, `gh pr edit` until `0/0`.)
5. **Cleanup & Receipt:**
   - Remove the temporary worktree: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-orestrong` and remove `/dev/shm/pr_orestrong_*.md`.
   - Write a concise `<= 18`-line receipt containing the PR URL, branch, commit SHA, file count, 3-mode stdout SHA256, `SHA256SUMS.txt` count, staged+live `apros 0/0`, and `PYCACHE=0` to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_ORESTRONG_PR_RECEIPT.md`
