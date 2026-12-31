# VIBE-NANO-SHIP-QEC-G1-QUTRIT · Ship Verified Direct G1 Tensor-Compression & Qutrit Relaxation Bundle to `Foundation-0/math0`

## Verified Source Bundle (Pure Blinded Cross-Family Audit: `P0:0`, all `4 P1 + 8 P2` closed)
Source directory (`10` files: 9 manifest entries + `SHA256SUMS.txt`):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/qec_g1_compression_and_qutrit/`

## Mission (Strict Isolation via `/dev/shm` Git Worktree)
1. **Fresh local replay in source dir (read-only):**
   Inside `qec_g1_compression_and_qutrit/`, under `PYTHONDONTWRITEBYTECODE=1`, verify:
   - `python3 -I -B verify_bundle.py --check`, `python3 -I -O -B verify_bundle.py --check`, and `python3 -I -B -W error verify_bundle.py --check` all exit 0 with byte-identical stdout and empty stderr.
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK (`9/9`).
   - `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0` failures, `0` warnings.
2. **Prepare isolated git worktree on `Foundation-0/math0`:**
   - Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`, run `git fetch origin` and check `git ls-remote --heads origin feat/qec-g1-tensor-compression-qutrit` and `ls studies/`.
   - Remove any stale `/dev/shm/wt-math0-qec-g1-qutrit` first (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-qec-g1-qutrit 2>/dev/null || rm -rf /dev/shm/wt-math0-qec-g1-qutrit`).
   - Create an isolated worktree:
     `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree add -b feat/qec-g1-tensor-compression-qutrit /dev/shm/wt-math0-qec-g1-qutrit origin/main`
   - Do NOT touch the main working directory of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`!
3. **Stage and verify inside worktree:**
   - Copy all 10 files from `qec_g1_compression_and_qutrit/` cleanly (preserving exact filenames so `SHA256SUMS.txt` stays 100% intact!) into:
     `/dev/shm/wt-math0-qec-g1-qutrit/studies/qec_g1_tensor_compression_qutrit/`
   - Inside `/dev/shm/wt-math0-qec-g1-qutrit/studies/qec_g1_tensor_compression_qutrit/`, re-run:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check`
     - `sha256sum -c SHA256SUMS.txt` (`9/9` OK)
     - `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` (`0/0`)
   - Confirm zero secrets, zero `/home/` paths in tracked files, zero internal tracking IDs (`LPI-`, `SOL-`, `OPUS-`, `ASTRA-`, `VIBE-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`) in `.md` files.
4. **Commit, push, and open PR (with strict `apros` gate on staged AND live PR body!):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Ground the PR title and body strictly in `README.md` and `MANUSCRIPT.md`:
     - Direct G1 tensor-compression proof of a necessary positive semidefinite condition for quantum codes over qubits and qutrits (follow-up to PR `#509`), deriving moment identities, orbit symmetries, block coefficients, exact Bloch / qutrit-plus / complex entangled non-diagonal projector checks, and verifying three exact binary duals alongside the new qutrit G1 relaxation.
     - Independent exact arithmetic verification (`34/34` paired source-logic mutations killed by live mathematical checks in BOTH engines, `59` certificate tamper refusals, `28` crash controls with `crash_as_kill=0`, `9/9` SHA-256).
     - Zero internal IDs, zero model/CLI names, zero em/en dashes or spaced `--`, zero internal `R4` jargon in PR title or body prose!
   - Commit inside `/dev/shm/wt-math0-qec-g1-qutrit` with a clean grounded commit message.
   - Push branch `feat/qec-g1-tensor-compression-qutrit` to `origin`.
   - Draft the PR body to `/dev/shm/pr_qec_g1_qutrit_body.md` in Raz's concise prose (`apros`).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_qec_g1_qutrit_body.md` -> MUST pass `0` failures, `0` warnings!
   - Open PR: `gh pr create --repo Foundation-0/math0 --base main --head feat/qec-g1-tensor-compression-qutrit --title "..." --body-file /dev/shm/pr_qec_g1_qutrit_body.md`
   - Fetch the LIVE PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > /dev/shm/pr_qec_g1_qutrit_live.md` and run `verify_apros_gate.py --dupes --strict /dev/shm/pr_qec_g1_qutrit_live.md` -> MUST pass `0/0`! (If not, `gh pr edit` until `0/0`.)
5. **Cleanup & Receipt:**
   - Remove the temporary worktree: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-qec-g1-qutrit` and remove `/dev/shm/pr_qec_g1_qutrit_*.md`.
   - Write a concise `<= 18`-line receipt containing the PR URL, branch, commit SHA, file count, 3-mode stdout SHA256, `SHA256SUMS.txt` count, staged+live `apros 0/0`, and `PYCACHE=0` to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_QEC_G1_QUTRIT_PR_RECEIPT.md`
