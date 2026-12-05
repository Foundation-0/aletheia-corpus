**[PRE-AUDIT / TEAM-OPEN] Dec-04 Wave A (`502ee6d485a2`) — `+49` Domain (`55` Public) Dec-04 Pure-`Init` Lean `4.36.0` Theorems (`0` `Classical.choice`, `leanchecker --fresh RC=0`)**
- Landed `experiments/dec04_inverse_psychophysics/lean/` (`QuasimetricHolonomy.lean`) and `experiments/dec04_formal_governance_lean/` (`UniversalJerkConservation.lean`, `Sop12ZeroDrop.lean`, `Law2bTransformRescue.lean`) — all rescued/persisted with declarative `lakefile.toml`, `lean-toolchain` (`v4.36.0`), and `SHA256SUMS`.
- **Kernel-Verified Axiom Profiles (`leanchecker --fresh RC=0`, `0` `Classical.choice`, `0` `sorry`/`axiom`/`native_decide`/`grind`):**
  - `QuasimetricHolonomy.lean`: `25` public (`19` domain + `6` `listSum`, `funext` eliminated: `1 []`, `1 [propext]`, `23 [propext, Quot.sound]`)
  - `UniversalJerkConservation.lean`: `8/8` (`grind` eliminated: `1 []`, `7 [propext, Quot.sound]`)
  - `Sop12ZeroDrop.lean` (`11/11` literal `[]`, `9/9` R5 self-tests) + `Law2bTransformRescue.lean` (`11/11` literal `[]`, `10/10` R5 self-tests)
- All `3x -I` verifiers, `--live-lean --self-test` checks, `audit-check --lean-audit`, and `check_submission_readiness.py` PASS (`0` findings); concurrent blinded audits underway.
