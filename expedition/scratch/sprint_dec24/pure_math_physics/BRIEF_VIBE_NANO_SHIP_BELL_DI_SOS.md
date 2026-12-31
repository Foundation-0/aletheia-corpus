# Ship Verified Bundle to `Foundation-0/physics0` PR (`studies/bell_di_exact_operator_sos_curve/`)

## Source Bundle (Read-Only Source — Do NOT Modify Source Files!)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/physics0_bell_di_operator_sos_curve/`
(Contains 9 sealed files; `8/8` SHA-256 verified, 3-mode + RO PASS `81b20be09909`, `apros 0/0`, `PYCACHE=0`.)

## Strict Execution Steps
1. **Clean Isolated Clone in `/dev/shm`:**
   - Remove any stale `/dev/shm/wt-physics0-bell-sos` (`rm -rf /dev/shm/wt-physics0-bell-sos`).
   - Run: `gh repo clone Foundation-0/physics0 /dev/shm/wt-physics0-bell-sos -- --depth=1`
   - Inside `/dev/shm/wt-physics0-bell-sos`, create and checkout branch `feat/bell-di-exact-operator-sos-curve` from `main`.
2. **Copy Bundle & Verify Inside Clone:**
   - Create `studies/bell_di_exact_operator_sos_curve/` and copy ONLY the 9 files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/physics0_bell_di_operator_sos_curve/`:
     `README.md`, `MANUSCRIPT.md`, `verify_bell_sos.py`, `independent_oracle.py`, `mutate_bell_sos.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`
   - Inside `/dev/shm/wt-physics0-bell-sos/studies/bell_di_exact_operator_sos_curve/`, run:
     - `sha256sum -c SHA256SUMS.txt` (MUST be `8/8` OK)
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check > /dev/shm/bell_ship_m1.out 2> /dev/shm/bell_ship_m1.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check > /dev/shm/bell_ship_m2.out 2> /dev/shm/bell_ship_m2.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check > /dev/shm/bell_ship_m3.out 2> /dev/shm/bell_ship_m3.err`
     - Confirm ALL 3 exit `0`, identical stdout SHA-256 (`81b20be09909...`), empty stderr, `sha256sum -c SHA256SUMS.txt` still `8/8` OK, and remove `/dev/shm/bell_ship_m*.{out,err}`.
     - Confirm `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
     - Confirm zero `/home/` paths and zero internal tracking IDs across all 9 files.
3. **Read `apros`, `README.md`, and `MANUSCRIPT.md` Before Drafting PR:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND read `README.md` and `MANUSCRIPT.md` inside `studies/bell_di_exact_operator_sos_curve/` so EVERY exact operator identity, witness, citation, and verification count in the PR title and body is 100% grounded in those files!
   - Ground the PR title and body strictly in `README.md` and `MANUSCRIPT.md`: single exact noncommutative operator sum-of-squares identity `(1+u)^2 - R^2 = X^2(1-u)^2 + (1-X^2)(Y-u)^2` (`[X,Y]=0`, `1-X^2 = Z^\dagger Z`) proving the full sharp device-independent CHSH guessing curve, two-qubit equality saturation across exact algebraic witnesses, Hardy zero-projector example, independent zero-shared-code exact-arithmetic oracle, `54` semantic mutants + `14` certificate edits (`28` rejections) + `12` crash controls (`0` counted as kills) + allowlist AST exactness scanner & guard controls, 3-mode byte-identical stdout parity, `8/8` SHA-256.
   - Zero internal tracking IDs (`ASTRA`, `SOL-`, `OPUS`, `LPI`, `SOP`, `AUDIT`, `Track S`, `R4`, `P0`/`P1`/`P2`), zero model/CLI names, zero em/en dashes (`—`/`–`) or spaced `--`, zero host paths!
4. **Commit, Push, Open PR & Verify Live `apros 0/0`:**
   - Commit inside `/dev/shm/wt-physics0-bell-sos` with a clean grounded commit message.
   - Push branch `feat/bell-di-exact-operator-sos-curve` to `origin`.
   - Draft PR body to `/dev/shm/pr_bell_sos_body.md`.
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_bell_sos_body.md` -> MUST pass `0` failures, `0` warnings!
   - Open PR: `gh pr create --repo Foundation-0/physics0 --base main --head feat/bell-di-exact-operator-sos-curve --title "..." --body-file /dev/shm/pr_bell_sos_body.md`
   - Fetch LIVE PR body: `gh pr view <PR_NUM> --repo Foundation-0/physics0 --json body -q .body > /dev/shm/pr_bell_sos_live.md`
   - Run `verify_apros_gate.py --dupes --strict /dev/shm/pr_bell_sos_live.md` -> MUST pass `0` failures, `0` warnings! (If not, edit via `gh pr edit` until `0/0`.)
5. **Cleanup & Receipt:**
   - Remove `/dev/shm/wt-physics0-bell-sos` and `/dev/shm/pr_bell_sos_*.md`.
   - Write a concise `<= 18`-line receipt (PR URL, branch, commit SHA, file count, 3-mode stdout SHA-256, `8/8` SHA-256, staged+live `apros 0/0`, `PYCACHE=0`) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_BELL_DI_SOS_PR_RECEIPT.md`
