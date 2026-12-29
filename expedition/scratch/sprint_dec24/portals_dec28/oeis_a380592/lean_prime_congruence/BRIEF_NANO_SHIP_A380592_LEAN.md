# Ship `A380592Congruence` Lean Formalization onto Open `Foundation-0/math0#443`

**CRITICAL HARNESS RULE:** NEVER call `self.wait`; run synchronous bash commands only (use short `sleep` loops <= 180s only when polling `gh pr checks`).
**GIT AUTHOR:** `shahid arifuddin <shahid@askaconsult.com>` (ZERO `Co-Authored-By` trailers).
**WORKING CLONE PATH:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/lean_prime_congruence/ship_work/math0` (NEVER `/tmp`). Delete `ship_work/` ONLY after PR #443 is pushed, updated, live-verified, and receipt is written.

## Task
Add the blinded-audit-passed (`7/7 PASS`) `Init`-only Lean 4.37.1 proof of the OEIS `A380592` Prime Congruence Theorem from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/lean_prime_congruence/deliverable/` into `studies/oeis-a380592-double-round-robin/lean/` as a clean second commit on open PR **`Foundation-0/math0#443`** (branch `feat/oeis-a380592-double-round-robin`).

## Exact Steps
1. **Clone & Checkout PR #443 Branch:**
   - `rm -rf [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/lean_prime_congruence/ship_work && mkdir -p [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/lean_prime_congruence/ship_work`
   - `gh repo clone Foundation-0/math0 [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/lean_prime_congruence/ship_work/math0`
   - `cd .../ship_work/math0 && git fetch origin feat/oeis-a380592-double-round-robin && git checkout feat/oeis-a380592-double-round-robin`
   - Confirm current HEAD matches `4b43ff45159590327a6f2fafcdba0ad10f6e5f2c` (or log exact pre-commit HEAD if different).
2. **Stage `lean/` Without Modifying Source Deliverable:**
   - Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/lean_prime_congruence/deliverable/` -> `studies/oeis-a380592-double-round-robin/lean/`.
   - Confirm `studies/oeis-a380592-double-round-robin/lean/` has ZERO `.lake/`, ZERO `__pycache__/`, and passes `(cd studies/oeis-a380592-double-round-robin/lean && sha256sum -c SHA256SUMS)` = `14/14 OK`.
3. **Update Study Docs & Checksums:**
   - Update `studies/oeis-a380592-double-round-robin/README.md` cleanly to add a concise section pointing to `lean/` (`A380592Congruence`: unconditional `Init`-only Lean 4.37.1 proof of `prime_congruence` for all primes `p` and `k >= 1`, closed-form `card_fixed`, edge cases `p=2`, `p=3`, `k=1`, non-prime failure at `4`, in-kernel checks `a 0..a 4 = 1, 1, 3, 27, 1083`, `lake build --wfail` + `leanchecker --fresh` clean, `[propext, Quot.sound]` only, zero `Classical.choice`/`sorryAx`/`ofReduceBool`).
   - Also update the existing `oeis-a380592-double-round-robin` entry in root `README.md` if it mentions the study (keep clean, zero em dashes, zero internal IDs, zero duplicate phrases).
   - Inspect the exact format of `studies/oeis-a380592-double-round-robin/SHA256SUMS` before regenerating it so it stays consistent with Commit 1 (either listing all files under the study excluding self, matching the existing convention), and verify `sha256sum -c SHA256SUMS` = 100% OK for BOTH `lean/SHA256SUMS` and `studies/oeis-a380592-double-round-robin/SHA256SUMS`.
4. **Strict Pre-Push Gates (ALL MUST PASS):**
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict studies/oeis-a380592-double-round-robin/README.md` -> `0` failures, `0` warnings!
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict studies/oeis-a380592-double-round-robin/lean/README.md` -> `0` failures, `0` warnings!
   - Leak scan on `git diff` and `studies/oeis-a380592-double-round-robin/lean/`: ZERO hits for `/home/`, `shahid` (outside git author metadata), secrets, `../`, em dashes in new text, or internal IDs (`Track S`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, `PLAY1`, `PLAY2`, `OPUS`, `ASTRA`, `CLAUDE`, `CODEX`).
5. **Commit, Push, Update PR #443 Body, Verify Live & CI:**
   - Commit with author `shahid arifuddin <shahid@askaconsult.com>` (ZERO `Co-Authored-By`).
   - Verify `git archive HEAD studies/oeis-a380592-double-round-robin/` extracts cleanly and passes BOTH `SHA256SUMS` and `lean/SHA256SUMS` 100% OK!
   - `git push origin feat/oeis-a380592-double-round-robin`
   - Fetch current PR #443 body (`gh pr view 443 --repo Foundation-0/math0 --json body -q .body`), extend it cleanly with a concise section documenting the new `lean/` commit (zero em dashes, zero internal IDs, zero duplicates), verify `verify_apros_gate.py --dupes --strict` (`0/0`!), update PR #443 via `gh pr edit 443 --repo Foundation-0/math0 --body-file ...`, then fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (`0/0`!).
   - Poll `gh pr checks 443 --repo Foundation-0/math0` synchronously (up to 180s) until all checks finish and report exact check states.
   - Write concise receipt (`<= 35` lines) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/lean_prime_congruence/NANO_SHIP_A380592_LEAN_RECEIPT.md` with PR URL, Commit 2 SHA, `SHA256SUMS` + `git archive` counts, `apros 0/0` results (staged + live), and CI check states. Then delete `ship_work/`.
