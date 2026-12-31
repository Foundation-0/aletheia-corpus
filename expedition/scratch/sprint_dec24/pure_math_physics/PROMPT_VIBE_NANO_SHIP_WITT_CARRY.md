# Ship Verified Study #38 (`studies/binary_and_ternary_witt_carry_thresholds/`) to `Foundation-0/math0`

You are a lightweight shipping worker executing a routine PR push to our public org repo `Foundation-0/math0`.

## Source Bundle (Already 4-mode verified & cross-family audited `P0: 0`!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/binary_and_ternary_witt_carry_thresholds`
- Verified 4-mode stdout SHA-256: `7ce46addeac8bcb5cdfc109fe6823ee354f9fbe14d7cd9ce2288c1166f04bb3e` (`0 B` stderr, `8/8 OK`, `apros 0/0`, `PYCACHE=0`, `FILES=9`, `LEAKS=0`).
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting the PR title/body!

## Exact Steps
1. Create a clean temporary clone in `/dev/shm/ship_math0_witt_carry`:
   `rm -rf /dev/shm/ship_math0_witt_carry && git clone --depth 1 https://github.com/Foundation-0/math0.git /dev/shm/ship_math0_witt_carry`
   (or via `gh repo clone Foundation-0/math0 /dev/shm/ship_math0_witt_carry -- --depth 1`).
2. Inside `/dev/shm/ship_math0_witt_carry`:
   - `git checkout -b feat/binary-and-ternary-witt-carry-thresholds`
   - `mkdir -p studies/binary_and_ternary_witt_carry_thresholds`
   - Copy ALL 9 files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/binary_and_ternary_witt_carry_thresholds/` into `studies/binary_and_ternary_witt_carry_thresholds/`.
3. Verify inside `studies/binary_and_ternary_witt_carry_thresholds/`:
   - `sha256sum -c SHA256SUMS.txt` -> `8/8 OK`
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0 failure(s), 0 warning(s)`
   - `TMPDIR=/dev/shm PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --root . --check` -> confirm stdout SHA-256 matches `7ce46addeac8bcb5cdfc109fe6823ee354f9fbe14d7cd9ce2288c1166f04bb3e` and stderr is `0 B`!
   - Confirm `PYCACHE=0`, `FILES=9`, and ZERO leaks (`rg -i -l '/home/|ASTRA|OPUS|SOL-|QWEN|LPI-|SOP-|claude|anthropic|openai|mistral|qwen|gemini|codex|vibe' .` -> 0 files).
4. Draft PR body into `/dev/shm/pr_body_witt_carry.md` following `apros` strictly:
   - British spelling, natural concise technical prose, NO em-dashes (`—`) or en-dashes (`–`), NO internal IDs (`SOL-*`, `QWEN-*`, `LPI-*`, `SOP-*`, `ASTRA-*`, `Track S*`), NO model/CLI/vendor names, NO `/home/` paths!
   - Include exact key results from `README.md` (`16 <= L_2^* <= 28`, `12 <= L_3^* <= 32`, `4 x 4 x k` binary obstruction-free proof, `17` paired semantic mutants, `34` kills in both modes, `crash_as_kill=0`, wrong-scorer negative control, exact verification command & stdout SHA-256).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_body_witt_carry.md` -> MUST exit `0` (`0 failure(s), 0 warning(s)`)!
   - Confirm ZERO forbidden strings in `/dev/shm/pr_body_witt_carry.md`!
5. Commit (`git add studies/binary_and_ternary_witt_carry_thresholds && git commit -m "Add binary and ternary Witt carry thresholds study"`), push (`git push -u origin feat/binary-and-ternary-witt-carry-thresholds`), and open PR (`gh pr create --repo Foundation-0/math0 --base main --head feat/binary-and-ternary-witt-carry-thresholds --title "Add binary and ternary Witt carry thresholds study" --body-file /dev/shm/pr_body_witt_carry.md`).
6. Verify live PR body (`gh pr view <num> --repo Foundation-0/math0 --json body -q .body > /dev/shm/live_pr_body.md && python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/live_pr_body.md`), clean up `/dev/shm/ship_math0_witt_carry` and temp files, and write a concise `<=15`-line receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_WITT_CARRY_PR_RECEIPT.md` with PR URL, PR number, branch, commit SHA, live stdout SHA, `apros` pass, and file count `9`.
