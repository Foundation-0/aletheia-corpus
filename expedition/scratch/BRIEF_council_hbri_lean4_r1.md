# Brief: Blinded Tier-P1 R1 Audit — `HBRI` Pure-`Init` Lean `4.36.0` Formalization (`299/299` `[]`, `#6796`)

## Objective
Run an independent, adversarial **Blinded Tier-P1 Multi-Arch Council (R1)** on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hbri_lean4/` (`HBRIIntertwiner.lean @ b9a2db50`, `VerifyAxioms.lean @ 2efa7929`, `lakefile.toml @ ff609ea1`, `scratch/HBRI_LEAN4_FORMALIZATION_RECEIPT.md @ fd2caae7`) BEFORE promoting it to public `Foundation-0/aletheia-frontier-specs` (`SOP-11`, `H4` 0-Claude, `$0`).

## Adversarial Audit Scope (Zero Mercy!)
1. **Theorem Non-Vacuity & Structural Honesty (`299/299` theorems across Families 1, 2, 3 + `HBRICore`):**
   - Check EVERY major theorem statement in Family 1 (`BalancedWhiteningAlignment`, 32 thms), Family 2 (`CSRSparseEditSoundness`, 42 thms), and Family 3 (`BottleneckHolonomyObstruction`, 28 thms, especially the constructive Gaussian elimination `forall d_hub < d_true` kernel obstruction!) for:
     - Vacuous hypotheses (contradictory premises, empty/degenerate domains, unused quantifiers, `0 = 0` disguises).
     - Semantic faithfulness: do `csrMatVec`, `csrCompose2Hop`, `csrGraphEdit`, `holonomySq`, `T_HBRI`, `T_CCA`, `T_varPCA`, `Omega_B`, and `V24` actually encode the real mathematical objects claimed in the receipt (or did a definition bake the conclusion in)?
     - Are the `100%` 1-to-1 theorems in `HBRIIntertwiner.lean` ALL covered by `VerifyAxioms.lean` (`set(thms) == set(verified_thms)`)?
2. **Lean `4.36.0` Purity & Live Verification (SOP-11 Lean Rules):**
   - Confirm `lakefile.toml` has `0` external packages, `0` Mathlib, `0` `import Lean*`, `0` `Grind.BVDecide`, `0` `sorry`/`admit`/`unsafe`/`opaque`/`elab`/`syntax`/`run_cmd`/`set_option`/`decide (config := ...)`.
   - Run **live** `lake build` (`RC=0`, `0` warnings), **live** `lake env lean VerifyAxioms.lean` verifying literal `does not depend on any axioms` (`[]`) on `299/299` theorems (AND parse stdout strictly so even 1 `propext`/`Quot.sound`/`Classical.choice` fails!), and **live `leanchecker --fresh` (`RC=0`)** on `HBRIIntertwiner` and `VerifyAxioms`!
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <SINGLE_PATH> --safety-scan --lean-audit`!
3. **Public-Release Hygiene (for future `Foundation-0/aletheia-frontier-specs`):**
   - Check `0` internal IDs (`Track *`/`EXP-*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#6xxx`), `0` host paths (`[REDACTED_SECRET:unix_home_path]`), `0` stray `.pyc`/ELF files.

## Blinded Panel (`H4` 0-Claude, Tier-P1, `$0` via `scripts/ext_worker_run.py`)
- Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/hbri_lean4_r1_audit/` (ZERO model/vendor/CLI names in reviewer prompts!).
- **Reviewer 1:** `hermes` -> `deepseek/deepseek-v4.1-flash-1017`
- **Reviewer 2:** `vibe` -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)
- Delete + `rmdir` snapshot before exit (`SNAP_GONE=1`).

## Deliverables
- Adjudicate every reviewer finding directly against host Lean code & live `lake`/`leanchecker` execution.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HBRI_LEAN4_R1_DEC05.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BLIND_AUDIT_HBRI_LEAN4_R1_CRITIQUES.md`, append verdict row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Delete snapshot (`SNAP_GONE=1`). In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` verdict (`PASS` or `REVISE_LEAN`, exact `P0|P1|P2`, theorem count + `[]` + `leanchecker RC=0`, report path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
