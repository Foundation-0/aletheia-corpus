# Fast Finish (`GALILEI-1`): Execute `spec_audit_stage1.py` (`3× R4`) & Write `SUMMARY_GALILEI_STAGE1.md`

`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/spec_audit_stage1.py` (33 KB) is ALREADY written!
Do NOT rewrite it from scratch. Move fast (<120s total):

1. Run `spec_audit_stage1.py` with its exact required flags under ALL THREE R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`):
```bash
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/spec_audit_stage1.py \
  --repo [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo \
  --src [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/src \
  --target [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/UniversalCurvatureRigidity.lean \
  --target [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/AbcSharp70.lean \
  --target [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/Erdos977OrderClass.lean \
  --target [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/ManyTermsUnlocks.lean \
  --target [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/BrownianGramDirichlet.lean \
  --lock /tmp/aletheia_lean_abc.lock \
  --out [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/STAGE1_GALILEI_VERDICT.json
```
- Run once full live under `python3 -I -B` (which executes Leg 1 transitive scan + `#print axioms`, Leg 2 docstring/spec alignment + planted negative controls, and Leg 3 Lean mutation oracle) writing `STAGE1_GALILEI_VERDICT.json`.
- Then verify R4 parity under `python3 -I -O -B` and `python3 -I -B -W error` (using `--no-live --parity-against` or full live if fast, confirming 0 bare `assert`s, exit 0, and identical deterministic static/control outputs; or full live on all 3 if each run takes <=30s!).
- Fix any minor runtime/warning/path bug in `spec_audit_stage1.py` if encountered, and clean up any `/tmp/galilei_*` scratch directories after completion.

2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/SUMMARY_GALILEI_STAGE1.md` (**strictly `<=30 lines`**):
   - Transitive upstream `lsernau/abc-lean` scan verdict (`axiom`/`sorry`/`opaque`/`partial`/`unsafe`/`implemented_by`/`csimp` counts + `#print axioms` parity),
   - Docstring/spec-alignment verdict across all 5 `Foundation-0/math0#191` Lean files (explicitly list any real spec defect or warning found, or state 0 defects),
   - Synthetic planted-defect recall (must be 100%, give exact fraction e.g. `3/3` or `4/4`),
   - Leg 3 mutation-oracle verdicts (exact theorem names, mutation applied, Lean exit code & rejection reason),
   - Exact `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) exit-0 receipt & SHA-256 of `STAGE1_GALILEI_VERDICT.json`.
