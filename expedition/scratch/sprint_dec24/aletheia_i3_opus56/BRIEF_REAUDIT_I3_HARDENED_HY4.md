# Task: Independent Cross-Family Re-Audit & SOP-27 Peel of Hardened Aletheia Invariant `I3`

## Strict Guardrails
- **Independent Cross-Family Auditor (`tencent/hy4.1-flash`) — READ-ONLY ON `publish/aletheia-s168-velocity-engine`!**
- **DO NOT edit, touch, commit, or leave any `__pycache__` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine/`!**
- Keep all test scripts, temporary Lean scratch trees, and JSON outputs strictly under:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/reaudit_hy4/`
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`)**, `PYTHONDONTWRITEBYTECODE=1`, `WEIGHTS=0`.
- Wrap EVERY Lean / `ALETHEIA_LEAN_E2E=1` invocation with:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --timeout-seconds 300 -- <cmd>`

## Required Inputs (Read Verbatim First)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/OPUS56_ALETHEIA_I3_HARDENED_REPORT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/SOP27_WHY_PEEL_ALETHEIA_I3.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/adversarial_probes/probe_i3.py`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/adversarial_probes/probe_lock_and_source.py`
5. Inspect the actual current code in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine/aletheia/hypothesis_witness.py` and `claims_lock.py` (record exact SHA-256 of every I3 file before AND after your audit to prove read-only invariance!).

## Mandatory Verification & Adversarial Attack Suite
1. **Re-run Original Bypass Probes (Unmodified):**
   - Run exact unmodified copies of `probe_i3.py` and `probe_lock_and_source.py` against current `publish/aletheia-s168-velocity-engine` (saving outputs into `reaudit_hy4/`).
   - Confirm independently that B1 (`ExternalDef`), B2 (`InnerConjunction`), B3 (`A1`, `A2` with `--satisfiable-hypotheses lean`, `A3`, `A4`, `A5`), `SelfNamedCompanion`, and `AutoBoundLongName` are ALL refused, while all honest theorems (`ClassicalAxioms`, `ChoiceWit`, `ShadowAlpha`, `PropParamTrue`) PASS!
2. **Fresh Round-2 Adversarial Bypass Attempts (Try Hard to Break the Hardened Guard!):**
   Build fresh Lean 4.36.0 probes in `reaudit_hy4/round2_probes/` testing:
   - Spoofed local module named `Mathlib/Fake.lean` (`def Mathlib.Fake.Goal : Prop := ∀ n : Nat, n > 10 → n < 5 → False`) inside the Lake project,
   - `opaque` / `Classical.choose` / `Classical.choice` / constructor index / `structure` default field / `class` method / `instance` hiding contradictory premises,
   - Inner premises hidden inside `↔`, `∃`, `∨`, `¬`, `if ... then ... else`, `match`, `let`, and nested `∧` with 2+ conjuncts (one clean, one contradictory!),
   - Honest non-vacuous theorem with `∧` or `∃` + valid indexed witnesses (`_1`, `_2`, ...),
   - `claims-lock generate --force` attempting to downgrade an existing `lean` lock to `source` or `off`,
   - `audit-check --claims-lock LOCK --satisfiable-hypotheses lean` against all forged lock combinations.
3. **Independent Reproduction of Test Suites:**
   - Run full R4 3/3 parity (`python3 -I -B tests/run_all.py`, `-I -O -B`, `-I -B -W error`) in `publish/aletheia-s168-velocity-engine` (confirming 362/362 identical pass, 0 failures).
   - Run real Lean 4.36.0 E2E (`ALETHEIA_LEAN_E2E=1`) under `host_resource_guard.py --exec --pool lean --min-mem-gib 8 --timeout-seconds 300` (confirming 40/40 PASS including `-O`!).
   - Run `claims-lock planted-faults` confirming all planted faults are caught.
4. **SOP-27 T1–T4 False-Bedrock Sieve on Residual Limits:**
   - Peel the declared B3 limit (unkeyed lockfile strip + rehash passing when `verify` is invoked without `--satisfiable-hypotheses`) AND any other residual limits declared in `OPUS56_ALETHEIA_I3_HARDENED_REPORT.md` through T1 (prototype/bug), T2 (representation swap), T3 (dual/quotient inversion), and T4 (explicit true-bedrock certificate vs fixable gap!).

## Required Deliverable
Write your concise, adversarial, T⁰-grounded report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/SOP27_WHY_PEEL_I3_HARDENED_REAUDIT.md`
Start line 1 with `# VERDICT: PASS_READY_TO_SHIP` (ONLY if ZERO new bypasses break `--satisfiable-hypotheses lean` and R4 3/3 + Lean 4.36.0 E2E 40/40 pass cleanly) OR `# VERDICT: BYPASS_FOUND_FIX_REQUIRED` (with minimal concrete counterexample!).
Include exact SHA-256 read-only confirmation, Round-1 + Round-2 probe tables, R4 3/3 + Lean E2E receipts, and SOP-27 T1–T4 table.
