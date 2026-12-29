SINGLE agent; 0 workflow tools.

# Blinded 7-Gate Adversarial Audit: `KrawtchoukZero` Deliverable

Source deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/deliverable/`

## Isolation & Hygiene Rules
- Copy `deliverable/` into a clean isolated snapshot `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/.audit_snap/` (`chmod -R u+w` before cleanup; delete completely on completion; NEVER modify the source `deliverable/`!).
- Use `PYTHONDONTWRITEBYTECODE=1` everywhere.
- Wrap `lake build` and `leanchecker` inside `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --wait-seconds 900 -- ...`.

## 7 Mandatory Adversarial Gates (FAIL the audit if ANY gate fails!)
1. **Gate 1 — Manifest, File Hygiene & Leak Scan:**
   - Inside source `deliverable/`: `sha256sum -c --strict SHA256SUMS` must exit 0 (sorted, unique, self-excluding, 0 strays/symlinks/`.lake/`/`__pycache__/`).
   - Scan ALL files for host paths (`/home/`), usernames, secrets, internal tracking IDs (`Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`), or broken local links.
2. **Gate 2 — Independent Lean 4.37.1 Kernel & Axiom Audit (in snapshot):**
   - Scan all `.lean` files for `sorry`, `admit`, custom `axiom`, `native_decide`, or Mathlib imports (must be 0; strictly `Init`-only Lean 4.37.1!).
   - Run `lake build --wfail` (must exit 0 with 0 warnings) AND `$HOME/.local/bin/leanchecker --fresh KrawtchoukZero` (must exit 0).
   - Run every documented axiom-audit command from `README.md` and verify reported theorem counts & axioms (strictly a subset of `[propext, Quot.sound, Classical.choice]`, 0 `sorryAx`, 0 custom axioms; verify `README.md` is 100% honest about `Classical.choice` and that every documented command behaves exactly as `README.md` states!).
3. **Gate 3 — Verbatim Theorem-to-README Alignment (Adversarial Check!):**
   - Check EVERY theorem and claim in `README.md` directly against its Lean signature in `KrawtchoukZero/*.lean`:
     - Exact duality & symmetries (`choose_mul_coeff_dual`, `coeff_swap`, `coeff_reflect`, `coeff_eq_scaled_offset`)
     - Exact small-$m$ results (`m = 0` midpoint iff, `m = 1` and `m = 2` exclusions)
     - Exact infinite Pell/Vieta recurrence families (`m = 3, 4, 5, 6, 8`, including `m = 3` index shift and `m = 6` odd conic exclusion)
     - Exact `m = 7` Thue reduction (`H(Y,X) | 23296`) — confirm `README.md` NEVER overclaims Lean completeness for the external PARI/GP Thue divisor enumeration!
     - Any omitted hypothesis, wrong index/sign/parity domain, or overclaimed scope is a HARD FAIL!
4. **Gate 4 — Independent Exact Oracle & T1 Regression Verification:**
   - Run all Python scripts inside snapshot under ALL 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, 0 bare `assert`s).
   - Independently write a tiny 0-shared-code exact `int`/`Fraction` check spot-checking concrete terms of every infinite family (`m=3,4,5,6,8`), `m=7` solutions `(2,47,21)` and `(3,14,5)`, and the T1 regression `x(x-13)` on `[0,14]` (must return `[0, 13]`).
5. **Gate 5 — Honest Scope & Prior-Art Accounting:**
   - Confirm `README.md` cleanly distinguishes (a) Lean-proved universal theorems, (b) external PARI/GP unconditional $m=7$ Thue solve, and (c) bounded exact scans (`m=9..20`, `A=8`) — ZERO false-bedrock claim that MO 515696 is globally proved!
   - Confirm prior art (Habsieger–Stanton, Krasikov–Litsyn, MO 515696, formal-conjectures#12691) is honestly cited.
6. **Gate 6 — Strict Prose Gate (`apros`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` -> must exit 0 with 0 failures, 0 warnings, 0 em dashes.
7. **Gate 7 — Snapshot Cleanup:**
   - Remove `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/.audit_snap/` cleanly (`chmod -R u+w`, delete completely) and confirm source `deliverable/` has ZERO new/modified files (`sha256sum -c --strict SHA256SUMS` still 100% green).

Write a crisp verdict report (`<= 35 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/BLINDED_AUDIT_KRAWTCHOUK_ZERO.md` starting with `# VERDICT: PASS` or `# VERDICT: FAIL`, with one line per Gate 1–7 and exact line references for any failure.
