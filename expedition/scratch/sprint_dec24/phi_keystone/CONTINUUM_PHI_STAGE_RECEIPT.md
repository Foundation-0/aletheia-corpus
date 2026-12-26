# Golden Ratio Keystone staging receipt

- Worktree `/tmp/continuum_phi_keystone_wt`
- Branch `feat/phi-keystone-pure-init-lean`
- Base `0a660aac0707e7ff9b3ae9bef9e82e2b8be41161`
- DCO-signed commit `9c49071a45099b239d50fdbb11b567b3aa2c7449`
- Worktree clean. One commit ahead of the base.
- Lean 4.36.0 build passed. Strict Lake build passed `-DwarningAsError=true` to Lean. Direct Lean exit 0, 0 warnings, 0 forbidden tokens.
- Axiom audit passed for 54 theorems and 1 ring instance. 21 axiom-free. Dependency union `propext`, `Classical.choice`, `Quot.sound`.
- `leanchecker --fresh PhiKeystone` exit 0 after 46 s (180 s cap), empty stdout and stderr.
- Python modes `-I -B`, `-I -O -B`, `-I -B -W error` each exited 0 with empty stderr and identical stdout per script.
- Verifier and certificate SHA-256 in each mode `13b3d7847f7f937230a0b6e249187046a195a67881cfb68d966418d29a3e43c9`.
- Fault suite SHA-256 in each mode `8252c242dcb5482846edd41e0b9679668d0796c7b9e1a433ad03c05c7306b626`. All 15 faults caught.
- Both scripts contain 0 float literals and 0 assert statements. The combined fourth mode matched both outputs.
- `lossless_coverage_gate` exit 0. `PUBLISHED_MATCHED=67 EXPLICITLY_ACCOUNTED=0 SILENTLY_DROPPED=0`.
- `verify_apros_gate --dupes` exit 0, 0 failures, 0 warnings. Identifier and path scan found 0 matches.
- `CONTINUUM_PHI_PR_BODY.md` SHA-256 `9ddc6d100d9d192307c4d76af086a63a7fec2ee768ca6d88c8e8257a0d3987f2`.
- Verification logs `/tmp/continuum-phi-verification.ZwGAM3`.
