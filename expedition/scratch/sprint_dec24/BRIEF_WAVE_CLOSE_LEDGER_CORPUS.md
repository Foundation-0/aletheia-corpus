# Brief: Wave-Close Ledger, Crystal & `aletheia-corpus` Seal (`LPI-355..LPI-361c`)

You are sealing our completed 5-PR Math + Industrial/Additive/Reductive Geometry wave in `[REDACTED_SECRET:unix_home_path]/Projects/expedition` (workspace root; do NOT hardcode user home paths in any committed/public text).

## Primary T0 Receipts on Disk (READ ONLY RELEVANT LINES)
- `Foundation-0/math0#343` (`LPI-355`, commit `cca9239`, `3/3 GREEN`, 186 Lean theorems + `leanchecker --fresh` exit 0): check `scratch/sprint_dec24/` for receipt SHA.
- `Foundation-0/continuum#97` (`LPI-356`, commit `9c49071`, `34/34 GREEN`, 54 pure-Init Lean theorems + `leanchecker --fresh` exit 0): `scratch/sprint_dec24/phi_keystone/LPI356_PHI_RECEIPT.md` & `CONTINUUM_PHI_STAGE_RECEIPT.md`.
- `Foundation-0/math0#344` (`LPI-358`/`358b`/`360`, commit `cf68bfd`, `3/3 GREEN`, 156 Lean theorems + 19,287 exact-Q checks; `leanchecker --fresh` currently finishing): `scratch/sprint_dec24/` (`LPI358_RECEIPT.md`, `LPI358B_RECEIPT.md`, `LPI360_RECEIPT.md` or locate via `find scratch/sprint_dec24 -name '*RECEIPT*'`).
- `[REDACTED_SECRET:private_org_ref]#19` (`LPI-359`, commit `b41ba72`, `1/1 GREEN`, 77 pure-Init Lean theorems, zero `Classical.choice`, `leanchecker --fresh` exit 0 in 21.11s): `scratch/sprint_dec24/definition_convergence/LPI359_RECEIPT.md` & `DEFINITION_STAGE_RECEIPT.md`.
- `Foundation-0/continuum#98` (`LPI-361`/`361b`/`361c`, commit `d3ab933`, 70 pure-Init Lean theorems + 20 defs = 90 decls across D1-D8, `leanchecker --fresh` exit 0, 4,096 finite morphology cases, `apros` 0/0): `scratch/sprint_dec24/industrial_operators/LPI361_RECEIPT.md` & `CONTINUUM_LPI361_PR_BODY.md`.
- `kaizen-delta-23` findings: locate `kaizen_delta_23_FINDINGS.md` under `scratch/` and honor its fixes.

## Tasks (Execute In Order)
1. **Resolve `LPI-359` ID collision in `cartography/PI_INBOX.jsonl`** (cleanly disambiguate `LPI-359` = `[REDACTED_SECRET:private_org_ref]#19` phi-quotient convergence vs time-lapse/horizon folded into `LPI-360`; verify valid JSONL).
2. **Update `cartography/PI_IDEAS_LEDGER.md`:** Register/update `LPI-355`, `LPI-356`, `LPI-358`, `LPI-358b`, `LPI-358c`, `LPI-359`, `LPI-360`, `LPI-361`, `LPI-361b`, `LPI-361c` with all 5 PR URLs, exact theorem/verifier counts, and receipt SHAs. Mark completed math sub-strikes done while keeping living ML transfer threads (`LPI-360` metriplectic ML, `LPI-361`/`361b`/`361c` controlled implosion / Schroeder prime QRD / 67-deg & golden-angle rotation / SIMP+Helmholtz / multi-pass rough-finish / Stoney bilateral skinning) `ALIVE`.
3. **Update `cartography/EXPERIMENTATION_QUEUE.md` (STRICT `<=25` open WIP!):** Archive completed math queue rows 1-for-1 into the Completed/Archived section and add concise Stage-1 ML transfer rows for `LPI-360` + `LPI-361`/`361b`/`361c` alongside `LPI-357` (`Inkling-2-Mini`, `Qwen4-35B-A3B`, `Gemma-4`, `Nemotron-3.5`). Verify open WIP count is strictly `<=25`!
4. **Update `verification/AUDIT_LOG.md`:** Append concise wave-close verification entries for all 5 PRs with exact commit SHAs, theorem counts, `leanchecker --fresh` status (`math0#344` in progress; others EXIT 0), and receipt SHA-256s.
5. **Patch `cartography/crystals/coordinator_crystal.md`:** Preserve existing Slot 1 verbatim equations and add compact wave-close summary + living ML threads. Verify `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py"` exits `0`.
6. **Run Epistemic Health Check:** `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py"` — fix any `K-07`/`K-08`/`K-09` alert/warning you introduced until `HEALTHY` (`alerts=0`, `K-09 PASS`, `<=25` WIP).
7. **Compile & Verify `aletheia-corpus` (`SOP-8`, DO NOT PUSH):**
   - Check `git -C "$HOME/Projects/expedition/publish/aletheia-corpus" status` (note the 2 modified mirror files `lossless_coverage_gate.py` + test; inspect why they are dirty and ensure compiler preserves/updates them cleanly).
   - Locate and run `compile_aletheia_corpus.py --include-torus` (check exact flags with `--help` first).
   - Run `3x` `python3 -I -B ... --verify-only`, `sha256sum -c SHA256SUMS` inside `publish/aletheia-corpus`, and confirm `SECRET_SCRUB_RECEIPT.json` has `0` secrets.
   - Stage and DCO-commit (`git commit -s`) in `publish/aletheia-corpus` on its current branch (DO NOT `git push`; coordinator will run standalone `git push`).
8. **Write Compact Receipt (`<=25L`):** Write `scratch/sprint_dec24/WAVE_CLOSE_LEDGER_CORPUS_RECEIPT.md` with exact SHAs, WIP count, `epistemic_health_check` verdict, `crystal_formula_check` RC, and `aletheia-corpus` commit SHA + branch name.
