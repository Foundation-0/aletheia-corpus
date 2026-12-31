# Ship Verified Bundle to `Foundation-0/physics0` PR (`studies/quantum_magnetism_exact_tightenings/`)

## Source Bundle (Read-Only Source — Do NOT Modify Source Files!)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/physics0_quantum_magnetism_tightenings/`
(Contains 9 sealed files; `8/8` SHA-256 verified, `apros 0/0`, `PYCACHE=0`.)

## Strict Execution Steps
1. **Clean Isolated Clone in `/dev/shm`:**
   - Remove any stale `/dev/shm/wt-physics0-qm` first (`rm -rf /dev/shm/wt-physics0-qm`).
   - Run: `gh repo clone Foundation-0/physics0 /dev/shm/wt-physics0-qm -- --depth=1`
   - Inside `/dev/shm/wt-physics0-qm`, create and checkout branch `feat/quantum-magnetism-exact-tightenings` from `main`.
2. **Copy Bundle & Verify Inside Clone:**
   - Create `studies/quantum_magnetism_exact_tightenings/` and copy ONLY the 9 files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/physics0_quantum_magnetism_tightenings/`:
     `README.md`, `MANUSCRIPT.md`, `verify_quantum_magnetism.py`, `independent_oracle.py`, `mutate_quantum_magnetism.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`
   - Inside `/dev/shm/wt-physics0-qm/studies/quantum_magnetism_exact_tightenings/`, run:
     - `sha256sum -c SHA256SUMS.txt` (MUST be `8/8` OK)
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check > /dev/shm/qm_ship_m1.out 2> /dev/shm/qm_ship_m1.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check > /dev/shm/qm_ship_m2.out 2> /dev/shm/qm_ship_m2.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check > /dev/shm/qm_ship_m3.out 2> /dev/shm/qm_ship_m3.err`
     - Confirm all 3 exit `0`, identical stdout SHA-256, empty stderr, `sha256sum -c SHA256SUMS.txt` still `8/8` OK, and remove `/dev/shm/qm_ship_m*.{out,err}`.
     - Confirm `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
     - Confirm zero `/home/` paths and zero internal tracking IDs across all 9 files.
3. **Read `apros`, `README.md`, and `MANUSCRIPT.md` Before Drafting PR:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND read `README.md` and `MANUSCRIPT.md` inside `studies/quantum_magnetism_exact_tightenings/` so EVERY mathematical result, exact rational fraction, formula, and scope caveat in the PR title and body is 100% grounded!
   - Ground the PR title and body in `README.md` and `MANUSCRIPT.md` (including the exact rational tightenings on quantum magnetism / LTI lower bounds, the exact quadratic correction $U(x_*) = (4A^2 - 2A + 1)/(16A)$, Kitaev conditionality / rounding fraction scope stated honestly, independent zero-shared-code exact-arithmetic verification, 38 semantic mutants + 14 certificate + 3 input + 36 crash controls with `crash_as_kill=0`, 3-mode byte-identical stdout parity, `0444/0555` RO copy pass, `8/8` SHA-256).
   - Zero internal tracking IDs (`ASTRA`, `SOL-`, `OPUS`, `LPI`, `SOP`, `AUDIT`, `Track S`, `R4`, `P0`/`P1`/`P2`), zero model/CLI names, zero em/en dashes (`—`/`–`) or spaced `--`, zero host paths!
4. **Commit, Push, Open PR & Verify Live `apros 0/0`:**
   - Commit inside `/dev/shm/wt-physics0-qm` with a clean grounded commit message.
   - Push branch `feat/quantum-magnetism-exact-tightenings` to `origin`.
   - Write PR body to `/dev/shm/pr_physics0_qm_body.md`.
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_physics0_qm_body.md` -> MUST pass `0` failures, `0` warnings!
   - Open PR: `gh pr create --repo Foundation-0/physics0 --base main --head feat/quantum-magnetism-exact-tightenings --title "..." --body-file /dev/shm/pr_physics0_qm_body.md`
   - Fetch the LIVE PR body: `gh pr view <PR_NUM> --repo Foundation-0/physics0 --json body -q .body > /dev/shm/pr_physics0_qm_live.md`
   - Run `verify_apros_gate.py --dupes --strict /dev/shm/pr_physics0_qm_live.md` -> MUST pass `0` failures, `0` warnings! (If not, edit via `gh pr edit` until `0/0`.)
5. **Cleanup & Receipt:**
   - Remove `/dev/shm/wt-physics0-qm` and `/dev/shm/pr_physics0_qm_*.md`.
   - Write a concise `<= 18`-line receipt (PR URL, branch, commit SHA, file count, 3-mode stdout SHA-256, `8/8` SHA-256, staged+live `apros 0/0`, `PYCACHE=0`) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_PHYSICS0_QM_PR_RECEIPT.md`
