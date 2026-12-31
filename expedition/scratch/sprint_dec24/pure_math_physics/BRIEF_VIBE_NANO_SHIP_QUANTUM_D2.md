# VIBE-NANO-SHIP-QUANTUM-D2 · Ship Verified Distance-Two Quantum & Classical A(18,6) Upper-Bound Bundle to `Foundation-0/math0`

## Verified Source Bundle (Blinded Cross-Family Audit: `P0:0`, all `2 P1 + 4 P2` closed)
Source directory (contains top-level files + `certificates/` subdirectory; `17` entries in `SHA256SUMS.txt`):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/quantum_d4_and_a18_6_records/`

## Mission (Strict Isolation via `/dev/shm` Git Worktree)
1. **Fresh local replay in source dir (read-only):**
   Inside `quantum_d4_and_a18_6_records/`, under `PYTHONDONTWRITEBYTECODE=1`, verify:
   - `python3 -I -B run_r4.py --check`, `python3 -I -O -B run_r4.py --check`, and `python3 -I -B -W error run_r4.py --check` all exit 0 with byte-identical stdout and empty stderr.
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK (`17/17`).
   - `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0` failures, `0` warnings.
2. **Prepare isolated git worktree on `Foundation-0/math0`:**
   - Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`, run `git fetch origin` and check `git ls-remote --heads origin feat/quantum-d2-fourth-moment-a18-6` and `ls studies/`.
   - Remove any stale `/dev/shm/wt-math0-quantum-d2` first (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-quantum-d2 2>/dev/null || rm -rf /dev/shm/wt-math0-quantum-d2`).
   - Create an isolated worktree:
     `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree add -b feat/quantum-d2-fourth-moment-a18-6 /dev/shm/wt-math0-quantum-d2 origin/main`
   - Do NOT touch the main working directory of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`!
3. **Stage and verify inside worktree:**
   - Copy the entire sealed directory contents (preserving `certificates/` and all 17 files + `SHA256SUMS.txt`, do NOT rename any internal files!) into:
     `/dev/shm/wt-math0-quantum-d2/studies/quantum_d2_fourth_moment_and_a18_6/`
   - Inside `/dev/shm/wt-math0-quantum-d2/studies/quantum_d2_fourth_moment_and_a18_6/`, re-run:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B run_r4.py --check`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error run_r4.py --check`
     - `sha256sum -c SHA256SUMS.txt` (`17/17` OK)
     - `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` (`0/0`)
   - Confirm zero secrets, zero `/home/` paths in tracked files, zero internal tracking IDs (`LPI-`, `SOL-`, `OPUS-`, `ASTRA-`, `VIBE-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`) in `.md` files.
4. **Commit, push, and open PR (with strict `apros` gate on staged AND live PR body!):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - **CRITICAL SCIENTIFIC ACCURACY:** The quantum bounds are for **distance-two** qubit error-detecting codes (where `D = 4` is the fourth-moment norm constant, NOT distance four!). State the exact verified upper bounds from `README.md`:
     - Distance-2 qubit codes: `n=19 <= 121735`, `n=21 <= 490504`, `n=23 <= 1973810`, `n=25 <= 7934893` (excluding `121736`, `490505`, `1973811`, `7934894` with exact scaled gaps `10468718`, `1849697`, `611144`, `42876`).
     - Classical binary distance-6 codes: `A(17, 6) <= 340` and `A(18, 6) <= 680`.
     - Zero internal IDs, zero model/CLI names, zero em/en dashes or spaced `--`, zero internal `R4` jargon in the PR title/body!
   - Commit inside `/dev/shm/wt-math0-quantum-d2` with a clean grounded commit message.
   - Push branch `feat/quantum-d2-fourth-moment-a18-6` to `origin`.
   - Draft the PR body to `/dev/shm/pr_quantum_d2_body.md` in Raz's concise prose (`apros`).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_quantum_d2_body.md` -> MUST pass `0` failures, `0` warnings!
   - Open PR: `gh pr create --repo Foundation-0/math0 --base main --head feat/quantum-d2-fourth-moment-a18-6 --title "..." --body-file /dev/shm/pr_quantum_d2_body.md`
   - Fetch the LIVE PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > /dev/shm/pr_quantum_d2_live.md` and run `verify_apros_gate.py --dupes --strict /dev/shm/pr_quantum_d2_live.md` -> MUST pass `0/0`! (If not, `gh pr edit` until `0/0`.)
5. **Cleanup & Receipt:**
   - Remove the temporary worktree: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-quantum-d2` and remove `/dev/shm/pr_quantum_d2_*.md`.
   - Write a concise `<= 18`-line receipt containing the PR URL, branch, commit SHA, file count, 3-mode stdout SHA256, `SHA256SUMS.txt` count, staged+live `apros 0/0`, and `PYCACHE=0` to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_QUANTUM_D2_PR_RECEIPT.md`
