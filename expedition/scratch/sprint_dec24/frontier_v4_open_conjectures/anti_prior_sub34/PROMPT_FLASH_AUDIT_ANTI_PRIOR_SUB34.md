# Independent Cross-Family Adversarial Audit — Anti-Prior Sub-34 Search & Obstructions (Kalmanovich-Nivasch Problem 5.1)

You are an independent cross-family mathematical & verification auditor.
Audit the sealed deliverable directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/anti_prior_sub34/deliverable/`

## Verification Checklist (Execute Directly — Zero Trust of Prior Claims)
1. **Integrity & Checksums:**
   - Run `sha256sum -c SHA256SUMS` inside `deliverable/` and report exact pass/fail count.
2. **Code Hygiene & 3-Mode Python Parity:**
   - Scan `audit.py` and `verify.py` for bare `assert` statements (must be 0; flag any as a `BLOCKER`).
   - Run `verify.py` and `audit.py` under all three interpreter modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm exit 0 and consistent results.
   - Verify `control34.txt` passes as spanning + line-all-even AND `near12.txt` is rejected (exact 3 failing directions) using your own independent zero-shared-code check (or `verify.py` + independent script in `/tmp`, deleted before exit).
3. **C++ Exact Exclusions Spot-Replay & Mathematical Proof Audit:**
   - Inspect `four.cpp` (`[0,4]^3` exclusion), `box.cpp` (16,769,025 cap pairs uniqueness of 34), `layers.cpp` ($5\times 4$ / $6\times 3$ cap arrays at heights $0,1,h$), and `run.sh`.
   - Compile and run at least the fast exact C++ verifiers (`verify.cpp`, `four.cpp`, and `box.cpp` / `layers.cpp` if runtime <= 60s each; cap threads <= 4) to independently confirm no compiler UB, no silent integer overflow, and exact reproduction of the claimed counts/exclusions.
   - Carefully check the written proof in `ANTI_PRIOR_SUB34_REPORT.md` of the **grid-independent central-symmetry obstruction** (central symmetry outside a plane through the center obstructs line-all-evenness whenever points exist outside that plane) — verify the proof is airtight, non-vacuous, and has no hidden gap or edge-case counterexample (e.g., odd vs even number of points on the central plane, or the center point itself being in/out of the set!).
4. **Law-4 Honesty & `apros` Hygiene Scan:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `FINDINGS.md`, `README.md`, and `ANTI_PRIOR_SUB34_REPORT.md`.
   - Grep the entire `deliverable/` folder for `/home/`, `shahid`, `LPI-*`, `SOP-*`, `Track S*`, or em-dashes (`\u2014`).

## Output
Write your concise, evidence-backed verdict to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/anti_prior_sub34/AUDIT_FLASH_VERDICT.md`
with top-line verdict (`PASS`, `PASS_WITH_MINOR_FIXES`, or `FAIL`), check table, mathematical critique of the central-symmetry proof, and exact pre-ship fixes if any.
