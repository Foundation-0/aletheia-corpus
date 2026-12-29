# Blinded 7-Gate Independent Audit: OEIS A380592 Prime Congruence (`Init`-Only Lean 4.37.1)

IMPORTANT VIBE EXECUTION RULE: NEVER call `self.wait`. Run synchronous bash commands only.

## Strict Discipline & Rules
- Finish within `<= 10` minutes total.
- Read-only on target deliverable — NEVER mutate anything inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/lean_prime_congruence/deliverable/`!
- Use `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/a380592_lean_audit/` as your ONLY scratch directory (NEVER `/tmp/`). Clean it up completely (`chmod -R u+w ... && rm -rf ...`) before finishing.
- Exact `apros` gate script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py`.
- Guard flags: use `--wait-seconds 600` (NOT `--pool-wait`) and run `lake env "$HOME/.local/bin/leanchecker" --fresh ...` (WITH `lake env` in front!).
- ZERO model/vendor/tier/CLI names anywhere in the audit report.

## Target Package
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/lean_prime_congruence/deliverable/`

## Mandatory 7 Independent Gates
1. **Gate 1 — Checksum & Clean Tree Integrity:**
   - Run `cd .../deliverable && sha256sum -c SHA256SUMS` (before AND after audit — must be 14/14 OK!).
   - Verify 1:1 file census, zero `.lake/`, zero `__pycache__`, zero binaries, `lean-toolchain` = `leanprover/lean4:v4.37.1`, `lake-manifest.json` `packages = []` (`Init`-only, zero external dependencies).

2. **Gate 2 — Clean `lake build --wfail` + `lake env leanchecker --fresh` (under Lean admission pool):**
   - Copy `deliverable/` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/a380592_lean_audit/pkg/` and run:
     ```bash
     python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
       --exec --pool lean --wait-seconds 600 --min-mem-gib 4 --timeout-seconds 300 -- \
       bash -lc 'cd [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/a380592_lean_audit/pkg && lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh A380592Congruence && lake env "$HOME/.local/bin/leanchecker" --fresh AxiomAudit'
     ```
   - Record exact exit codes, build time, and check time (note: if `AxiomAudit` needs `lake env lean -o` first to create its olean before `leanchecker --fresh`, do that and note it honestly).

3. **Gate 3 — Axiom & Trust Boundary Audit:**
   - Run `lake env lean AxiomAudit.lean` inside the isolated copy AND independently grep all `*.lean` files for `sorry`, `admit`, `axiom `, `unsafe`, `implemented_by`, `native_decide`, `ofReduceBool`, `trustCompiler`, `Classical.choice`, `extern`.
   - Confirm EVERY theorem in the package depends ONLY on `[]`, `[propext]`, or `[propext, Quot.sound]` (ZERO `sorryAx`, ZERO `Classical.choice`, ZERO `ofReduceBool`, ZERO custom axioms).

4. **Gate 4 — Adversarial Statement Non-Vacuity & Mathematical Soundness Audit:**
   - Read the exact Lean definitions of `Prime`, `a`, match outcomes, team scores, `orbit_reduction`, `card_fixed`, `prime_congruence`, `parity`, `three_dvd_a`, `a_prime`, `fails_at_zero`, `fails_for_four`, and `a_zero`..`a_four` (`1, 1, 3, 27, 1083`).
   - Verify adversarially:
     (a) Does `a n` genuinely count all `3^(n*(n-1))` ordered-pair `(i ≠ j)` double round-robin match assignments with 3/1/0 scoring where all `n` teams finish with equal total score? Could any vacuous condition, silent wrapping, or mismatched definition slip through?
     (b) Does `Prime p` genuinely mean standard mathematical primality (`2 <= p` and only divisors `1, p`)?
     (c) Does `prime_congruence` genuinely hold for ALL primes `p` (including `p = 2, 3`) and ALL `k >= 1` with NO hidden side conditions?
     (d) Do `a_zero = 1`, `a_one = 1`, `a_two = 3`, `a_three = 27`, `a_four = 1083` refer to the EXACT same `a` used in `prime_congruence`?

5. **Gate 5 — `apros` Prose Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict .../deliverable/README.md` -> must be `0` failures, `0` warnings.

6. **Gate 6 — Hygiene, Zero-Leak & Compatibility with `Foundation-0/math0#443`:**
   - Scan all files in `deliverable/` for `/home/`, `shahid`, secrets, em dashes, internal IDs (`LPI-`, `SOP-`, `AUDIT-`, `Track S`, `EXP-Q`, `KG-`, `CS-`, `OPUS`, `ASTRA`, `CLAUDE`, `CODEX`). Zero real hits allowed.
   - Check read-only via `gh pr view 443 -R Foundation-0/math0 --json state,headRefName,files` whether `studies/oeis-a380592-double-round-robin/lean/` integrates cleanly onto open PR `#443` with zero path conflicts.

7. **Gate 7 — Cleanup & Final Verdict:**
   - Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/a380592_lean_audit/` (`chmod -R u+w ... && rm -rf ...`).
   - Re-verify `cd .../deliverable && sha256sum -c SHA256SUMS` (14/14 OK).
   - Write concise blinded report (`<= 65` lines, ZERO model/vendor/tier/CLI names) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/lean_prime_congruence/BLINDED_AUDIT_A380592_LEAN.md`
   - Begin with `## VERDICT: PASS`, `## VERDICT: PASS_WITH_CAVEATS`, or `## VERDICT: FAIL` and a 7-gate table.
