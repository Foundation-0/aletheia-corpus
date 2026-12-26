# Close the live DI-1 gate and make the synthetic oracles able to fail

The live DI-1 gate compared module-wide axiom unions. It never checked that the candidate was smaller or that it proved the same theorems. Several synthetic checks in Suites B and C could not fail at all. This PR fixes both.

## DI-1 gate

`check_di1_axiom_inflation` now admits a candidate only if:

- every public baseline theorem is still there, with the same name and statement digest. The digest covers the bodies of local definitions used in the statement.

- no declaration gains an axiom. New helpers may use baseline axioms only if a matched declaration depends on them.

- the total node count strictly decreases, matching `efTotal < baseTotal` in `ReverseMath.lean`. The count covers types and values of every declaration in the target modules, including defs, private theorems and compiler-generated ones.

- it imports no new modules, and project modules outside the target are unchanged.

The existing checks for axiom signatures, `unsafe`, empty candidates and kernel replay remain.

I ran the old and new gates on 20 small Lean projects compared with one baseline:

| Candidate | Old gate | New gate |
|---|---|---|
| Two real reductions | admitted | admitted |
| Unreduced or larger | admitted | rejected |
| Theorem dropped, restated or turned into a def | admitted | rejected |
| Local def changed under the same printed statement | admitted | rejected |
| Axiom type changed through a local def | admitted | rejected |
| Pure theorem starts using choice that another theorem already used | admitted | rejected |
| Choice in a private theorem, private def or generated theorem | admitted | rejected |
| Proof moved to a def, private theorem or sibling module | admitted | rejected |
| Empty candidate, new private axiom | rejected | rejected |

In total, the old gate admitted 16 of the 18 bad candidates. The new gate rejects all 18, and the tests check the exact reasons for each.

## Synthetic oracles

- **Proof steps:** `check_proof_term` accepted `0 = 1` labeled `ADD_COMM`. Each step is now parsed and must follow from the axiom it names. The tests reject 57 mislabeled steps and accept a genuine step for each of the six equational axioms.

- **Symmetry:** the check used one swap, so `x0 + x1` passed at N=3. It now uses every adjacent transposition.

- **Null controls:** both set `delta_k` to minus the definition cost. They now run a bounded exact factoring search. Planted targets that do factor give `delta_k` of 165 and 260, while the published nulls stay negative.

## Compatibility

- The Stage-1 certificate is byte-identical to the one from `main`.

- Audit reports gain two fields, `declarations` and `import_environment`. For VergeCore, every existing field except timings is unchanged.

- The gate refuses saved reports without the new fields. Regenerate them with the auditor.

- Comparing a report with itself is now rejected, because nothing got smaller. One existing test expected it to be admitted, and I updated it.

## Tests

All nine Python test scripts pass under `python3 -I -B`, `-I -O -B` and `-I -B -W error`, with identical output in each mode. The benchmark harness, torus checks and dense eigensolver check also pass. CI now runs the new `tests/test_di1_and_oracles.py` in all three modes.

## Limits

- Lake packages outside the project are compared by module name, not content. Use the same manifest for both sides.

- The step checker is sound but incomplete. A step that needs two axioms must be split.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
