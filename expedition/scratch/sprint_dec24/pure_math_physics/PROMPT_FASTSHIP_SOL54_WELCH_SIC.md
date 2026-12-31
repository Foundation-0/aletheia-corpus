# Fast-Ship Audited Study Directly to `Foundation-0/math0` PR: Welch / d=6 SIC Schmidt Elimination & Tao Mod-11 / Butson Obstructions

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
Source bundle (ALL 9 files ALREADY pass `8/8 OK`, `apros --dupes --strict 0/0` on `README.md` + `MANUSCRIPT.md`, `verify_welch_sic_butson.py PASS`, `independent_oracle.py ORACLE PASS`):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/welch_sic_d6_schmidt_and_tao_mod11_butson_obstructions`

## Fast-Ship Steps (V0 mechanical gates — ship straight to PR!)
1. Clone `Foundation-0/math0` (`main`) into `/dev/shm/ship_math0_sol54_welch_sic` and create branch `feat/welch-sic-d6-schmidt-and-tao-mod11-butson-obstructions`.
2. Copy all 9 files into `studies/welch_sic_d6_schmidt_and_tao_mod11_butson_obstructions/`.
3. IMPORTANT TINY CLEANUP in `verify_bundle.py` inside the clone: lines 30-40 contain literal internal strings in its own leak-check list (`LPI-`, `SOP-`, `/home/`, `LOCAL11D`, `QWEN`, `CODEX`, `codex_cloud`). Replace those internal-only entries cleanly with generic non-leaking checks (e.g. only check for absolute paths using `"/" + "home/"` or `"/" + "Users/"` and zero raw vendor/campaign strings in source), regenerate `SHA256SUMS.txt` (`8/8 OK`), and confirm `verify_welch_sic_butson.py`, `independent_oracle.py`, and `verify_bundle.py --root . --check` (or `sha256sum -c SHA256SUMS.txt`) pass cleanly with `0 B` stderr, `PYCACHE=0`, and `LEAKS=0`.
4. Draft PR body in `/dev/shm/pr_body_sol54.md` (`apros --dupes --strict 0/0`, British spelling, zero em/en dashes, zero internal IDs/host paths/model names), commit, push, open PR against `Foundation-0/math0` `main`, verify live PR body passes `apros 0/0`, clean up `/dev/shm/ship_math0_sol54_welch_sic` & `/dev/shm/pr_body_sol54.md`.
5. Write <=8-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SOL54_WELCH_SIC_PR_RECEIPT.md`.
