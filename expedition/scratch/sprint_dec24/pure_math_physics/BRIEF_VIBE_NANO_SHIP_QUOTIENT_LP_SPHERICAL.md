# Ship Verified Bundle to `Foundation-0/quotient-lp-bounds` PR (`studies/spherical_codes_lp_separation_and_dim5_cap/`)

## Source Bundle (Read-Only Source — Do NOT Modify Source Files!)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/quotient_lp_spherical_tightenings/`
(Contains 9 sealed files; `8/8` SHA-256 verified, 3-mode + RO PASS `8723932b3e21`, `apros 0/0`, `PYCACHE=0`.)

## Strict Execution Steps
1. **Clean Isolated Clone in `/dev/shm`:**
   - Remove any stale `/dev/shm/wt-quotient-lp-spherical` (`rm -rf /dev/shm/wt-quotient-lp-spherical`).
   - Run: `gh repo clone Foundation-0/quotient-lp-bounds /dev/shm/wt-quotient-lp-spherical -- --depth=1`
   - Inside `/dev/shm/wt-quotient-lp-spherical`, create and checkout branch `feat/spherical-codes-lp-separation-dim5-cap` from `main`.
2. **Copy Bundle & Verify Inside Clone:**
   - Create `studies/spherical_codes_lp_separation_and_dim5_cap/` and copy ONLY the 9 files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/quotient_lp_spherical_tightenings/`:
     `README.md`, `MANUSCRIPT.md`, `verify_spherical_tightenings.py`, `independent_oracle.py`, `mutate_spherical_tightenings.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`
   - Inside `/dev/shm/wt-quotient-lp-spherical/studies/spherical_codes_lp_separation_and_dim5_cap/`, run:
     - `sha256sum -c SHA256SUMS.txt` (MUST be `8/8` OK)
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check > /dev/shm/qlp_ship_m1.out 2> /dev/shm/qlp_ship_m1.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check > /dev/shm/qlp_ship_m2.out 2> /dev/shm/qlp_ship_m2.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check > /dev/shm/qlp_ship_m3.out 2> /dev/shm/qlp_ship_m3.err`
     - Confirm ALL 3 exit `0`, identical stdout SHA-256 (`8723932b3e21...`), empty stderr, `sha256sum -c SHA256SUMS.txt` still `8/8` OK, and remove `/dev/shm/qlp_ship_m*.{out,err}`.
     - Confirm `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
     - Confirm zero `/home/` paths and zero internal tracking IDs across all 9 files.
3. **Read `apros`, `README.md`, and `MANUSCRIPT.md` Before Drafting PR:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND read `README.md` and `MANUSCRIPT.md` inside `studies/spherical_codes_lp_separation_and_dim5_cap/` so EVERY exact bound, rational cutoff, dimension, and citation in the PR title and body is 100% grounded!
   - Ground the PR title and body strictly in `README.md` and `MANUSCRIPT.md` (exact rational spherical-code 3-point SDP / infinite-degree LP separation tightenings and the dimension-5 cutoff improvement, independent zero-shared-code exact-arithmetic oracle, `26` semantic source mutants + `12` certificate tampers (`24` rejections) + `12` crash controls (`0` misclassified), hardened AST exactness scan + `32` scanner controls + full parent-component `lstat` symlink controls, 3-mode byte-identical stdout parity, `0444/0555` RO copy pass, `8/8` SHA-256).
   - Zero internal tracking IDs (`ASTRA`, `SOL-`, `OPUS`, `LPI`, `SOP`, `AUDIT`, `Track S`, `R4`, `P0`/`P1`/`P2`), zero model/CLI names, zero em/en dashes (`—`/`–`) or spaced `--`, zero host paths!
4. **Commit, Push, Open PR & Verify Live `apros 0/0`:**
   - Commit inside `/dev/shm/wt-quotient-lp-spherical` with a clean grounded commit message.
   - Push branch `feat/spherical-codes-lp-separation-dim5-cap` to `origin`.
   - Draft PR body to `/dev/shm/pr_qlp_spherical_body.md`.
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_qlp_spherical_body.md` -> MUST pass `0` failures, `0` warnings!
   - Open PR: `gh pr create --repo Foundation-0/quotient-lp-bounds --base main --head feat/spherical-codes-lp-separation-dim5-cap --title "..." --body-file /dev/shm/pr_qlp_spherical_body.md`
   - Fetch LIVE PR body: `gh pr view <PR_NUM> --repo Foundation-0/quotient-lp-bounds --json body -q .body > /dev/shm/pr_qlp_spherical_live.md`
   - Run `verify_apros_gate.py --dupes --strict /dev/shm/pr_qlp_spherical_live.md` -> MUST pass `0` failures, `0` warnings! (If not, edit via `gh pr edit` until `0/0`.)
5. **Cleanup & Receipt:**
   - Remove `/dev/shm/wt-quotient-lp-spherical` and `/dev/shm/pr_qlp_spherical_*.md`.
   - Write a concise `<= 18`-line receipt (PR URL, branch, commit SHA, file count, 3-mode stdout SHA-256, `8/8` SHA-256, staged+live `apros 0/0`, `PYCACHE=0`) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_QUOTIENT_LP_SPHERICAL_PR_RECEIPT.md`
