# Worker Brief: `ac-guillotine-r4` (Independent Falsifier & R4/Lean Auditor for Swarm AC)

You are the independent falsifier and R4/Lean auditor for Swarm AC (`grok-phase0-wave7b-i1-relalg-and-pde-pillars`).

## Protocol
1. **Adversarial Falsification (Zero Shared Code):**
   - Attack every finite relation-algebra rigidity claim from `@relalg-nor-miner` with adversarial digraphs (self-loops, non-extensional sets, non-well-founded cycles, transitive vs non-transitive sets, asymmetric vs symmetric twins). Report exact minimal counterexamples!
   - Attack `@pillar-cross-miner`'s exact rational MHD/Boussinesq Schur-inertia certificates with boundary/near-singular parameters and verify ZERO floating-point drift.
2. **Lean 4.37.1 Fresh Kernel Audit (`lean_relalg_schur/RelAlgRigidityAndSchur.lean`):**
   - Verify 0 `sorry`, 0 `axiom`, 0 `native_decide`, 0 Mathlib imports, 0 filler lemmas.
   - Verify mathematical substance: genuine NOR+`;` reconstruction (Boolean ops, identity uniqueness, transpose/converse uniqueness, twin obstruction theorem) + genuine Schur coercivity `iff` theorems!
   - Run guarded:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --wait-seconds 300 --exec -- bash -c 'lean -DwarningAsError=true -o lean_relalg_schur/RelAlgRigidityAndSchur.olean lean_relalg_schur/RelAlgRigidityAndSchur.lean && LEAN_PATH=lean_relalg_schur leanchecker --fresh RelAlgRigidityAndSchur'`
   - **PERMANENT BAN:** NEVER pass `--help` or `-h` to `leanchecker`!
   - Verify `#print axioms` shows ONLY standard axioms (`propext`, `Classical.choice`, `Quot.sound`) or empty.
3. **R4 3-Mode Parity (ALL `.py` scripts):**
   - Verify 0 bare `assert`s (AST check) and identical SHA-256 stdout across `-I -B`, `-I -O -B`, `-I -B -W error`!
4. Write `AUDIT_AC_RECEIPT.json` and post `[done]` when all tracks pass cleanly (or push exact fixes first)!
