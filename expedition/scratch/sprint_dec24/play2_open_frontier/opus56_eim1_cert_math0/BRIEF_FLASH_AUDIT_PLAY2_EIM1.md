# Blinded 7-Gate Independent Audit — EIM-1 Exact Lean 4.37.1 Certificates & `math0` Post-05 Upgrade

You are an independent adversarial verifier performing a blinded pre-PR audit for `Foundation-0/math0`.
**CRITICAL EXECUTION RULES:**
- NEVER call `self.wait`; run synchronous bash commands only.
- Cap every non-Lean command at `<= 60s`. For Lean clean build + `leanchecker --fresh`, copy `deliverable/lean/` to `/tmp/audit_eim1_lean/` (clean up any stale `/tmp/audit_eim1_*` first and remove after!), wrap `lake build --wfail` and `$HOME/.local/bin/leanchecker --fresh` in `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec --timeout-seconds 360 -- <cmd>`, and check the root module (plus any unimported leaves; do NOT spawn `xargs -P5`, max 2 parallel jobs!). Aim to finish within `<= 12 minutes`!

## Target Package
- Report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/OPUS56_PLAY2_EIM1_REPORT.md`
- Deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/deliverable/`

## Mandatory 7 Gates (Read-Only on `deliverable/`, Re-Verify `SHA256SUMS` After!)
1. **Gate 1 — Manifest & Hygiene:**
   - Run `sha256sum -c SHA256SUMS` inside `deliverable/` (must be 100% OK before and after!).
   - Verify 1:1 census, zero `.lake/`, zero `__pycache__`, zero `.pyc`, zero weights/binaries, zero bare `assert`s in Python files.
2. **Gate 2 — Leak, Secret, Host-Path & Internal-ID Scan (R1):**
   - Recursive case-insensitive scan across ALL files in `deliverable/` for `/home/`, `shahid`, `hf_`, `ghp_`, `sk-`, `AIza`, em dashes (`—`), `Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `LPI-`, `PLAY1`, `PLAY2`, `PLAY3`, `OPUS`, `ASTRA`, `CLAUDE`, `CODEX`, `sprint_dec24`, `expedition`, `../`.
   - Zero hits allowed!
3. **Gate 3 — Prose Gate (`apros`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on every `.md` file in `deliverable/` (`README.md`, `PR_BODY.md`, `math0_post05_upgrade.md`, etc.). Must pass `0/0`.
4. **Gate 4 — Independent Lean 4.37.1 Clean Build, `leanchecker --fresh`, Axiom Audit & Statement Fidelity (R2):**
   - Copy `deliverable/lean/` to `/tmp/audit_eim1_lean/`.
   - Run clean `lake build --wfail` + `$HOME/.local/bin/leanchecker --fresh` under `--pool lean`. Confirm RC=0!
   - Grep EVERY `.lean` file for `sorry`, `admit`, `axiom `, `unsafe`, `implemented_by`, `extern`, `native_decide`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`.
   - Independently run `#print axioms` on `period_law` and at least 10 headline theorems across the modules (`Q1..Q9`, two-level code mean `9,689.81`, `p=6/25` voice step, etc.) and confirm ONLY `[]`, `[propext]`, `[Quot.sound]`.
   - **CRITICAL ANTI-VACUITY AUDIT:** Read the exact Lean statement and definitions of `period_law` (`m >= 1`, `p/q` lowest terms, `n >= 1`, `q | gcd(U_n, U_{n-1} - 1)`) and verify mathematically that it is completely non-vacuous and genuinely answers Open Question 1 of `math0` post-05! Also spot-check 5 other key theorems across the 29 modules for non-vacuity.
5. **Gate 5 — Independent Python Verifier R4 Parity & Tamper Check:**
   - Copy `deliverable/verify/` to `/tmp/audit_eim1_py/` and run in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`), verifying byte-identical output and matching hash `12c3e9a5d9e1d42d2bb413da63a913911a9f34c0e7bd4ee27aa72bb48468b285`.
   - Independently write a tiny 20-line zero-shared-code Python check for `period_law` on `m ∈ {1, 2, 3, 5}`, `q ∈ {1..30}`, `n ∈ {1..24}` confirming exact equivalence with `q | gcd(U_n, U_{n-1} - 1)`!
6. **Gate 6 — Live `Foundation-0/math0` Compatibility & PR Conflict Check (Read-Only):**
   - Check live `Foundation-0/math0` `main` HEAD vs `f194310` and open PRs `#325, #351, #358, #359` via read-only `gh api` (DO NOT commit/push/open anything!) to verify exact rebase/merge readiness for `05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md`.
   - Confirm `README.md` / `PR_BODY.md` / `math0_post05_upgrade.md` honestly disclose the 3 remaining unformalized items (`E24`, `E35`, `E69`) and that `gamma_3` 20-digit bracket is Python-checked (not Lean).
7. **Gate 7 — Cleanup & Final Verdict:**
   - Delete `/tmp/audit_eim1_*`, re-verify `sha256sum -c SHA256SUMS` inside `deliverable/`.
   - Write the complete audit report to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/BLINDED_AUDIT_PLAY2_EIM1.md`
   - Put `## VERDICT: PASS` (ONLY if `R1 = 0` and `R2 = 0`) or `## VERDICT: FAIL` at the top with a 7-gate table.
