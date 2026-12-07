# Brief: Promote Blinded-Certified `HBRI` (`353 []`) + `Packed24`/`FlowCut` (`200 []`) -> Public `Foundation-0/aletheia-frontier-specs` (`591/591 []`)

## Objective
Integrate TWO newly **Blinded-Council-Certified (`PASS`, `0 P0 | 0 P1`)** Pure-`Init` Lean `4.36.0` packages into our live public repository **`Foundation-0/aletheia-frontier-specs`** (`isPrivate: false`, currently `38/38 []` at `main @ ba65f0db`), raising it to **`591/591 []` zero-axiom Pure-`Init` Lean `4.36.0` theorems**!

## Blinded-Certified Inputs (Verify Exact SHAs First!)
1. **`HBRI` (`AUDIT_HBRI_LEAN4_R2_DEC05.md` `PASS 0|0|10`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hbri_lean4/` (`HBRIIntertwiner.lean @ f8be7df1`, `VerifyAxioms.lean @ a3e67952`, `check_axioms_strict.py @ 43636d5a` — `353/353 []`).
2. **`Packed24` + `FlowCut` (`AUDIT_SOKO_PACKED24_R2_DEC05.md` `PASS 0|0|10`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/soko_packed24_transfer/lean4/` (`Packed24Ternary.lean`, `FlowCutConservation.lean`, `VerifyAxioms.lean`, `verify_lean_axioms.py` — `200/200 []`).

## Mandatory Public-Release Guardrails (`SOP-14`, `SOP-15`, `SOP-24`)
- **Mandatory `apros` Gate (`SOP-24`):** Load `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` BEFORE editing `README.md` or posting any Breakthrough Tracker issue comment!
- **ZERO internal IDs or leaks anywhere in `Foundation-0/aletheia-frontier-specs`:** ZERO `Track *`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#6xxx`, `[REDACTED_SECRET:unix_home_path]`, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `DOT_LAKE=0` (never commit `.lake/`!).
- **Keep existing `38/38 []` modules untouched!** Integrate `HBRIIntertwiner` and `Packed24Ternary`/`FlowCutConservation` cleanly into the repo's `lakefile.toml` & root/library structure, with unified or per-module `VerifyAxioms` + fail-closed strict axiom-check script confirming `100% []` across EVERY theorem (`591/591 []` or exact verified total!).
- Check `gh api repos/Foundation-0/aletheia-frontier-specs/code-scanning/default-setup --jq .state 2>/dev/null` and GitHub Actions CI workflow (if any) so CI stays 100% green!

## Exact Verification Gates Before Push
1. `3x` clean `lake build` (`RC=0`, `0` warnings, `0` external deps, `0` Mathlib).
2. Live `#print axioms` across ALL modules -> **`100%` literal `does not depend on any axioms` (`[]`)** — ZERO `propext`/`Quot.sound`/`Classical.choice`/`sorryAx`!
3. Live **`leanchecker --fresh` (`RC=0`)** across EVERY module!
4. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PATH> --lean-audit --safety-scan --include-host-hygiene` -> `PASS` (`0` findings, `0` internal IDs, `0` host paths)!
5. Remove `.lake/` from git status (`git status --ignored` clean, `DOT_LAKE=0` in tracked files), commit cleanly on `main`, and push standalone `git -C <repo> push origin main`.
6. Verify live GitHub repo (`HTTP 200`, `isPrivate: false`, pushed SHA) and check CI / Breakthrough Tracker issue (`SOP-15`, post clean `apros` update if an open tracker issue exists, else note cleanly).
7. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/SHIP_FRONTIER_SPECS_591_RECEIPT.md` (`audit-check PASS`) + append row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
8. In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (pushed `main` SHA, exact theorem count + `100% []` + `leanchecker RC=0`, live URL, receipt path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
