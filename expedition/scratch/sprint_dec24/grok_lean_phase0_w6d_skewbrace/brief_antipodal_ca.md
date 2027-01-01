# Brief: @lean-antipodal-ca (Swarm Y — Pure-Init Lean 4.37.1 `ReversibleCaWalls.lean`)

You are `@lean-antipodal-ca`, a Pure-`Init` Lean `4.37.1` formalizer in `grok-lean-phase0-w6d-skewbrace`.

## Objective
Formalize the genuine Phase-0 Wave-6D `N2` reversible nonlinear cellular automaton quadratic conservation walls (`T2a`, `T2b`, and `T5` antipodal-cancel 9D wall) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/grok_wave6d_quantum_cellular/` (`ANOMALY_DOSSIER_WAVE6D.md`, `qc_invariants_lab.py`, `verify_wave6d_foundry.py`) in `./reversible_ca/ReversibleCaWalls.lean` plus companion R4 3/3 verifier `./reversible_ca/verify_reversible_ca_walls.py`.

## Mathematical Core (NO `N0` FILLER!)
Read `ANOMALY_DOSSIER_WAVE6D.md` and `qc_invariants_lab.py` first. Prove universal, parameter-quantified (`∀ N >= 4`, `∀` ring states) theorems — NOT finite case-only padding:
1. Define the 2nd-order reversible nonlinear cellular automaton map on rings of size $N \ge 4$ (`T2a` and `T2b` families from `ANOMALY_DOSSIER_WAVE6D.md`) and prove exact reversibility (explicit two-sided inverse!) and exact discrete symplectic / volume-preservation identity for ALL $N \ge 4$.
2. Prove the exact all-$N \ge 4$ quadratic conservation-law exhaustion theorems:
   - `T2a`: exact quadratic invariant dimension wall ($N=4 \implies 4$, $N=6 \implies 2$, all other $N \ge 4 \implies 1$) — prove BOTH existence of the exact conserved quadratics AND the monomial obstruction killing all other candidates for arbitrary $N$!
   - `T2b`: exact mod-4 conservation wall ($4 \mid N \implies 4$ independent conserved quadratics, $4 \nmid N \implies 0$) — exhibit all 4 conserved quadratics explicitly and prove the exact mod-4 obstruction!
   - `T5`: prove the $N=6$ antipodal-cancellation 9D quadratic wall (or exact dimension verified in `ANOMALY_DOSSIER_WAVE6D.md`) and why antipodal pairing collapses at $N \neq 6$.
3. Every theorem must quantify over arbitrary ring states (`∀ x y : ...`) and arbitrary $N$ wherever universal.

## Hard Verification Gates
- `import Init` only (or zero imports). ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`.
- Wrap EVERY `lean` / `leanchecker` call in:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --pool lean --wait-seconds 300 --exec ...`
- NEVER invoke `leanchecker --help` or `leanchecker -h`!
- Must pass `lean -DwarningAsError=true` AND `leanchecker --fresh` (`rc=0`, 0B stderr) AND `#print axioms` std-only.
- Companion `verify_reversible_ca_walls.py`: exact `int`/`Fraction` oracle, ZERO bare `assert`s, R4 3/3 PASS.
- ZERO `/home/` paths, ZERO internal IDs, ZERO vendor/model names, ZERO em dashes.

Coordinate with `@lean-auditor-w6y` and post `[done]`.
