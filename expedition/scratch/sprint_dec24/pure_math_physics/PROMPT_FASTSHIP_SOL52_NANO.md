# Fast-Ship Sealed `SOL-52` (Sharp CMI Constants, Golden Ratio & Dales-Zelazko) to `Foundation-0/math0` PR

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
Source directory (9 files ALREADY ready, `apros 0/0` on `README.md` + `MANUSCRIPT.md`, `PYCACHE=0`, `LEAKS=0`; only `README.md` was updated at 16:09 so `SHA256SUMS.txt` + `BUNDLE_RECEIPT.json` need refreshing):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/sharp_cmi_constants_golden_ratio_and_dales_zelazko`

## Exact Fast-Ship Steps
1. In the source directory, check if `verify_bundle.py --root . --write-manifest` or `sha256sum` regenerates `SHA256SUMS.txt` (and `BUNDLE_RECEIPT.json` if it hashes `README.md`) cleanly, then run `sha256sum -c SHA256SUMS.txt` (`8/8 OK`) and `python3 -I -B verify_bundle.py --root . --check` (`rc=0`, `0 B` stderr, `PYCACHE=0`).
2. Clone `Foundation-0/math0` shallowly into `/tmp/ship_math0_sol52` (`gh repo clone Foundation-0/math0 /tmp/ship_math0_sol52 -- --depth 1`) and create branch `feat/sharp-cmi-constants-golden-ratio-and-dales-zelazko`.
3. Copy all 9 verified files into `studies/sharp-cmi-constants-golden-ratio-and-dales-zelazko/` (`chmod 644 *`), re-verify `sha256sum -c SHA256SUMS.txt` (`8/8 OK`), `python3 -I -B verify_bundle.py --root . --check` (`rc=0`, `0 B` stderr, `PYCACHE=0`), `LEAKS=0`, and `apros --dupes --strict README.md MANUSCRIPT.md` (`0/0`).
4. Draft PR body in `/tmp/pr_body_sol52.md` in clean `apros` voice (`verify_apros_gate.py --dupes --strict` -> `0/0`; British spelling, zero em/en dashes, zero internal IDs/model names/host paths; cite exact verified theorems & check counts from `README.md` / `BUNDLE_RECEIPT.json`).
5. Commit, push branch, open PR via `gh pr create --repo Foundation-0/math0 ...`, and verify the LIVE PR body passes `apros --dupes --strict` (`0/0`).
6. Write <=10-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SOL52_CMI_DZ_PR_RECEIPT.md` with PR URL, commit SHA, target path, `8/8 OK`, `verify_bundle.py` stdout SHA-256, `apros 0/0` live, and `LEAKS=0`. Clean up `/tmp/ship_math0_sol52` and `/tmp/pr_body_sol52.md`.
