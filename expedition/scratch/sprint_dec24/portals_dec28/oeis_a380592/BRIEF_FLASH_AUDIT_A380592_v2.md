# Blinded 7-Gate Independent Audit (v2 — Tight Budget) — OEIS A380592 Double Round-Robin (`n=9..12`)

IMPORTANT VIBE EXECUTION RULE: NEVER call `self.wait`. Run synchronous bash commands only.

## Strict Time & Hygiene Discipline
- Finish ALL 7 gates and write the report within **`<= 10` minutes** total!
- Cap every single shell command at `<= 90s`. Do NOT write slow pure-Python DPs for `n >= 7`, and do NOT re-run the 14-minute `n = 12` full run!
- Use `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/a380592_audit/` as your ONLY scratch/build directory (NEVER `/tmp/`). Clean it up completely (`chmod -R u+w ... && rm -rf ...`) before finishing.
- Do NOT mutate anything inside `deliverable/`.
- Exact `apros` gate script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py`.

## Target Package
- Report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/ASTRA_A380592_REPORT.md`
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/deliverable/`

## Mandatory 7 Gates
1. **Gate 1 — Manifest & Tree Integrity:**
   - Run `cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/deliverable && sha256sum -c SHA256SUMS` (before AND after audit!).
   - Verify 1:1 file census, zero `__pycache__`, zero `.pyc`, zero binaries, zero bare `assert`s in Python files.

2. **Gate 2 — Leak, Secret, Host-Path & Internal-ID Scan (R1):**
   - Scan all files in `deliverable/` for `/home/`, `shahid`, `hf_`, `ghp_`, `sk-`, `AIza`, em dashes (`—`), `Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `LPI-`, `PLAY1`, `PLAY2`, `PLAY3`, `OPUS`, `ASTRA`, `CLAUDE`, `CODEX`, `sprint_dec24`, `expedition`, `../`. Zero hits allowed.

3. **Gate 3 — Prose Gate (`apros`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on every `.md` file in `deliverable/`. Must report `0` failures, `0` warnings.

4. **Gate 4 — Independent Zero-Shared-Code Mathematical & Computational Verification (R2):**
   - In `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/a380592_audit/check_indep.py`:
     - Directly from the definition of OEIS `A380592` (labelled double round-robin on `n` teams, 3/1/0 points per match, equal final points for all `n` teams):
       - Brute-force exact enumeration for `n = 1, 2, 3, 4` (`1, 9, 729, 531441` assignments).
       - Fast independent exact DP (or small C++ program written from scratch in `< 40` lines) for `n = 5, 6` matching OEIS `A380592` (`a(1)..a(6)`).
     - Independently check the **prime congruence theorem** (`a(pk) ≡ a(k) (mod p)` unless `(-2)^k ≡ 1 (mod p)`, in which case `p | a(pk)`) numerically across ALL valid `(p, k)` pairs with `pk <= 12` (specifically including `p = 2, 3, 5, 7, 11` and `n = 9, 10, 11, 12`!) AND audit the mathematical proof in `deliverable/RESULTS.md` / `BOUND.md` line-by-line for any missing hypothesis or edge case (e.g., `p=2`, `p=3`, `k=1`).
   - Copy `deliverable/` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/a380592_audit/copy/`, compile the C++ solver(s) in `copy/src/`, and run:
     - Both C++ programs (direct + forward 5-prime CRT, if both exist) on `n = 1..10` (`<= 30s` total) verifying exact match on `a(9) = 6939097800033895442470737` and `a(10) = 121040215950296718995771508111153`.
     - Direct C++ solver on `n = 11` (`~18s`) verifying exact match on `a(11) = 16892685077134956432626821285067206614729`.
     - Do NOT re-run full `n = 12`; instead inspect `deliverable/receipts/` for `n = 12` consistency (all 60 rotation checks, prime congruences for `n = 12 = 2*6 = 3*4`, and no-draw/endpoint invariants).

5. **Gate 5 — Adversarial Line-by-Line C++ Audit & Python R4 Parity:**
   - Read every C++ source file in `deliverable/src/` line-by-line: check exact multi-limb / `__uint128_t` / bigint overflow safety for 50-digit `a(12)` (`< 2^168`!), canonical state packing/hashing (zero collisions), symmetry multipliers, thread safety (3 threads), and boundary conditions.
   - Run deliverable Python tests inside `copy/` in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `PYTHONDONTWRITEBYTECODE=1`.

6. **Gate 6 — Independent Lean 4.37.1 Verification:**
   - Check any `.lean` files in `copy/` using `host_resource_guard.py`:
     ```bash
     python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
       --exec --pool lean --pool-wait 600 --min-mem-gib 4 --timeout-seconds 180 -- \
       bash -lc '...'
     ```
   - Verify clean build (`--wfail` / `lean`), `$HOME/.local/bin/leanchecker --fresh` (if Lake package or compiled olean), ZERO `sorryAx`, ZERO `Classical.choice`, ZERO `ofReduceBool`, and non-vacuity of the proved statements.

7. **Gate 7 — Scope Honesty, Cleanup & Final Verdict:**
   - Verify `README.md` / `RESULTS.md` honestly credit the external `a(9)/a(10)` submission, mark `a(11)/a(12)` as newly computed here, and clearly state the verification scope of `a(12)` (deterministic multi-limb C++ + 60 modular rotation checks + prime/endpoint checks, rather than full multi-prime CRT reconstruction).
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/a380592_audit/` (`chmod -R u+w ... && rm -rf ...`).
   - Re-run `cd deliverable && sha256sum -c SHA256SUMS` (100% OK).
   - Write concise blinded report (`<= 70` lines, ZERO model/vendor/tier/CLI names) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/BLINDED_AUDIT_A380592.md`
   - Start with `## VERDICT: PASS`, `## VERDICT: PASS_WITH_CAVEATS`, or `## VERDICT: FAIL` and a compact 7-gate table.
