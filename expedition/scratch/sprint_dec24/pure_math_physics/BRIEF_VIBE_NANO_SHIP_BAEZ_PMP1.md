# Ship Sealed Study PR: `studies/baez_pmp1_minimal_trace_weil_purity/` -> `Foundation-0/math0`

## Authoritative Inputs
1. Sealed 9-file bundle directory:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/baez_pmp1_minimal_trace_weil_purity/`
2. Mandatory external writing skill (READ BEFORE drafting the PR title/body):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Mission (Execute Cleanly & Completely)
1. Clone `Foundation-0/math0` shallowly into `/dev/shm/ship_baez_pmp1_math0` (`git clone --depth 1 https://github.com/Foundation-0/math0.git /dev/shm/ship_baez_pmp1_math0`).
2. Create branch `feat/baez-pmp1-minimal-trace-weil-purity` off `origin/main`.
3. Copy the EXACT 9 sealed files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/baez_pmp1_minimal_trace_weil_purity/` into `studies/baez_pmp1_minimal_trace_weil_purity/` (verify `ls -1` == `9`, `PYCACHE=0`, and `(cd studies/baez_pmp1_minimal_trace_weil_purity && sha256sum -c SHA256SUMS.txt)` == `8/8 OK`).
4. Run 3-mode verification inside the clone (`-I -B`, `-I -O -B`, `-I -B -W error`) on:
   `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B studies/baez_pmp1_minimal_trace_weil_purity/verify_bundle.py --root studies/baez_pmp1_minimal_trace_weil_purity`
   Confirm exit `0`, empty stderr, byte-identical stdout matching prefix `65c0247b48b3`, and `PYCACHE=0`.
5. Check hygiene across all 9 staged files: ZERO `/home/` paths, ZERO internal IDs (`Track S*`/`LPI-*`/`ASTRA-*`/`OPUS-*`/`SOL-*`/`EXP-Q*`), ZERO model/vendor/CLI names, ZERO repo/org names inside bundle files.
6. Draft a concise, natural, Raz-voice PR title and body in `/dev/shm/pr_body_baez_pmp1.md` following `apros` (zero em/en dashes, zero internal IDs, zero model/vendor names, zero `/home/` paths; honest scope & classical weighted Hermite form attribution; clear exact verification summary).
7. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_body_baez_pmp1.md` — MUST pass `0` failures and `0` warnings!
8. Stage `studies/baez_pmp1_minimal_trace_weil_purity/`, commit cleanly, push branch `feat/baez-pmp1-minimal-trace-weil-purity` to `origin`, and open the PR on `Foundation-0/math0` using `gh pr create --repo Foundation-0/math0 --base main --head feat/baez-pmp1-minimal-trace-weil-purity --title "..." --body-file /dev/shm/pr_body_baez_pmp1.md`.
9. Re-fetch the LIVE PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body --jq .body > /dev/shm/live_pr_body_baez_pmp1.md` and pass `verify_apros_gate.py --dupes --strict /dev/shm/live_pr_body_baez_pmp1.md` (`0` failures, `0` warnings)!
10. Clean up `/dev/shm/ship_baez_pmp1_math0`, `/dev/shm/pr_body_baez_pmp1.md`, and `/dev/shm/live_pr_body_baez_pmp1.md`.
11. Write a concise `<= 16`-line receipt (PR URL, PR number, commit SHA, branch, 9 files, 3-mode stdout SHA `65c0247b48b3`, `8/8` SHA, staged+live `apros 0/0`, `PYCACHE=0`) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_BAEZ_PMP1_PR_RECEIPT.md`
