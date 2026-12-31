# Ship Verified Study #39 (`studies/three_ap_folded_seam_rate_580733_bound_2504481/`) to `Foundation-0/math0`

Source bundle (already 4-mode verified & cross-family audited `P0: 0`):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/three_ap_folded_seam_rate_580733_bound_2504481`
- Verified 4-mode stdout SHA-256: `133dbe1a5d65fb5b3ac3e7811703db36987bf57ce7f0db604c348fd45c714c0e` (`0 B` stderr, `8/8 OK`, `apros 0/0`, `PYCACHE=0`, `FILES=9`, `LEAKS=0`).
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting PR prose!

## Steps
1. `rm -rf /dev/shm/ship_math0_erdos142 && gh repo clone Foundation-0/math0 /dev/shm/ship_math0_erdos142 -- --depth 1`
2. Inside `/dev/shm/ship_math0_erdos142`: `git checkout -b feat/three-ap-folded-seam-rate-580733-bound-2504481`, copy all 9 files into `studies/three_ap_folded_seam_rate_580733_bound_2504481/`.
3. Verify inside that study dir: `sha256sum -c SHA256SUMS.txt` (`8/8 OK`), `verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` (`0/0`), `TMPDIR=/dev/shm PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --root . --check` matches `133dbe1a5d65fb5b3ac3e7811703db36987bf57ce7f0db604c348fd45c714c0e` with `0 B` stderr, `PYCACHE=0`, `FILES=9`, `LEAKS=0`.
4. Draft PR body to `/dev/shm/pr_body_erdos142.md` following `apros` strictly (British spelling, NO em/en dashes, NO internal IDs `SOL-*`/`LPI-*`/`SOP-*`/`ASTRA-*`/`OPUS-*`, NO model/vendor names, NO `/home/` paths). Highlight key exact results from `README.md` (`rho = 580733/1000000`, `C <= 2.504481`, `1,168` intervals, `28` exact rational polygons, switch-point invariance, four 5-coordinate memory traces, `18` paired mutants / `36` kills, `crash_as_kill=0`, verification command & stdout SHA-256). Pass `verify_apros_gate.py --dupes --strict /dev/shm/pr_body_erdos142.md` (`0/0`).
5. Commit, push branch, open PR via `gh pr create --repo Foundation-0/math0 --base main --head feat/three-ap-folded-seam-rate-580733-bound-2504481 --title "Add three-AP folded-seam rate 580733/1000000 bound study" --body-file /dev/shm/pr_body_erdos142.md`.
6. Verify live PR body passes `verify_apros_gate.py --dupes --strict`, clean `/dev/shm/ship_math0_erdos142` and temp files, and write `<=12`-line receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_ERDOS142_PR_RECEIPT.md`.
