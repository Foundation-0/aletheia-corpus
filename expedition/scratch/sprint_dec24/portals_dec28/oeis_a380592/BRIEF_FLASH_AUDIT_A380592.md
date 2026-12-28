# Blinded 7-Gate Independent Audit — OEIS A380592 Double Round-Robin (`n=9..12`)

You are an independent adversarial mathematical and code verifier performing a blinded pre-PR audit for `Foundation-0/math0`.
**CRITICAL EXECUTION RULES:**
- NEVER call `self.wait`; run synchronous bash commands only.
- Cap every individual command at `<= 120s` (do NOT re-run the 14-minute `n=12` computation; instead audit `count.cpp` line-by-line, independently recompute `n=1..10` and `n=11` [`~18s`], and independently test `n=11` and `n=12` against multiple prime moduli and structural invariants!).
- Clean up any temporary `/tmp/audit_a380592_*` files before finishing.

## Target Package
- Report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/ASTRA_A380592_REPORT.md`
- Deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/deliverable/`

## Mandatory 7 Gates (Read-Only on `deliverable/`, Re-Verify `SHA256SUMS` After!)
1. **Gate 1 — Manifest & Hygiene:**
   - Run `sha256sum -c SHA256SUMS` inside `deliverable/` (must be 100% OK before and after!).
   - Verify 1:1 file census, zero `__pycache__`, zero `.pyc`, zero binaries/weights, zero bare `assert`s in Python files.
2. **Gate 2 — Leak, Secret, Host-Path & Internal-ID Scan (R1):**
   - Recursive case-insensitive scan across ALL files in `deliverable/` for `/home/`, `shahid`, `hf_`, `ghp_`, `sk-`, `AIza`, em dashes (`—`), `Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `LPI-`, `PLAY1`, `PLAY2`, `PLAY3`, `OPUS`, `ASTRA`, `CLAUDE`, `CODEX`, `sprint_dec24`, `expedition`, `../`.
   - Zero hits allowed!
3. **Gate 3 — Prose Gate (`apros`):**
   - Run `python3 -I -B $HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` (check actual script path first if needed: `find $HOME/.agents/skills/apros [REDACTED_SECRET:unix_home_path]/Projects/expedition -name "verify_apros_gate.py" 2>/dev/null | head -n 5`) on every `.md` file in `deliverable/` (`README.md`, `RESULTS.md`, `BOUND.md`, etc.). Must pass `0/0`.
4. **Gate 4 — Independent Zero-Shared-Code Mathematical & Computational Verification (R2):**
   - Write an independent scratch Python script (`/tmp/audit_a380592_check.py`, delete after) directly from the definition of OEIS `A380592` (labelled double round-robin, 3/1/0 points per match, equal final score across all `n` teams):
     - Brute-force exact check for `n = 1, 2, 3, 4` (`1, 9, 729, 531441` assignments).
     - Independent DP / generating-function / CRT check for `n = 5..8` matching published OEIS `A380592` and `n = 9, 10` verifying `6939097800033895442470737` and `121040215950296718995771508111153`.
     - Independently check the claimed **prime congruence theorem** (`a(pk) ≡ a(k) (mod p)` unless `(-2)^k ≡ 1 (mod p)`, in which case `p | a(pk)`) against ALL `n = 1..12` values AND check the mathematical proof in `deliverable/RESULTS.md` / `BOUND.md` line-by-line for any gap or missing hypothesis!
     - Check `a(11) = 16892685077134956432626821285067206614729` and `a(12) = 22118931088839191026886066750466929317175259380715` against all applicable prime congruences (`p=2,3,5,7,11` and divisors of `11, 12`), AND compile & run the deliverable's C++ solver in `/tmp/audit_a380592_build/` on `n = 1..11` (takes `~18s` for `n=11`!) to confirm exact reproduction of `a(1)..a(11)`.
5. **Gate 5 — Adversarial Line-by-Line C++ Audit & Python R4 Parity:**
   - Read `deliverable/src/` C++ solver line by line: verify exact arbitrary-precision / 128-bit / multi-limb arithmetic (zero silent overflow on 50-digit `a(12)`!), canonical sorting/symmetry multipliers, cache keying (zero hash collisions!), thread safety (`3` threads!), and boundary conditions.
   - Run deliverable Python tests in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `PYTHONDONTWRITEBYTECODE=1` on a temp copy.
6. **Gate 6 — Independent Lean 4.37.1 Verification:**
   - Copy any Lean files in `deliverable/` to `/tmp/audit_a380592_lean/`, run clean build (`lake build --wfail` or `lean`) + `$HOME/.local/bin/leanchecker --fresh` under `host_resource_guard.py --pool lean --exec --timeout-seconds 180`, verify `0 sorryAx`, `0 custom axioms`, `0 Classical.choice` (if `Init`-only), and verify exact statement fidelity (non-vacuity!).
7. **Gate 7 — Scope Honesty, Cleanup & Final Verdict:**
   - Verify `README.md` / `RESULTS.md` honestly state that `a(9)` and `a(10)` were independently submitted externally (and verified here), that `a(11)` and `a(12)` are newly computed here, and that the modular rotation checks on `a(11)/a(12)` do not alone reconstruct all 41/50 digits (exactness rests on the audited deterministic C++ solver + independent prime/endpoint/no-draw checks).
   - Remove `/tmp/audit_a380592_*`, re-verify `sha256sum -c SHA256SUMS` inside `deliverable/`, and write the full audit report to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/BLINDED_AUDIT_A380592.md`
   - Put `## VERDICT: PASS` (ONLY if `R1 = 0` and `R2 = 0`) or `## VERDICT: FAIL` at the top with a 7-gate table.
