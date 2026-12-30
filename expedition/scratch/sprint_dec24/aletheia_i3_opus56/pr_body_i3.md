Stacked on #171 (`feat/claims-lock-and-planted-faults`). This branch adds invariant I3, the satisfiable-hypothesis witness guard, to the claims lock, and nothing else.

A Lean theorem with contradictory hypotheses compiles cleanly and passes every syntactic statement check, yet is vacuously true. I3 makes each claim with premises prove them jointly satisfiable through a companion theorem, bound to the exact hypothesis telescope so a dropped or weakened premise is refused.

## What it closes

- `lean` mode walks the compiled modules of the audited tree, so theorems produced by macros or custom commands are judged as claims with witnesses; the `MacroGeneratedClaim` bypass is refused at generate, verify and audit-check.
- `source` mode reads the text and fails closed with `I3_UNDECIDED` on what it cannot decide (macros, `elab`, notation commands, unknown commands).
- Accepted compiled claims are pinned in the lock as `compiled_claims`; a later difference is refused as `I3_UNSCANNED_CLAIM`, and a truncated probe fails closed as `I3_PROBE_FAILED`.
- Native evaluation (`native_decide`) rests on an axiom outside the three standard ones, so it is reported as `NONSTANDARD_AXIOM`; a planted fault covers it, and a companion proved that way is refused as untrusted.
- CLI wiring: `--satisfiable-hypotheses {source,lean}` on `claims-lock generate|verify|planted-faults`, and `--claims-lock` with `--satisfiable-hypotheses` on `audit-check`. A lock that records a mode is enforced without the flag, the stronger of the two modes wins, and `--force` cannot lower it.

## Verification

Pure-Python R4 on this exact branch, in all three interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`): the two claims-lock test files run 78 tests with 0 failures and 11 skipped (the real-Lean tests, which need a toolchain) in each mode, and the full suite runs 559 tests with 0 failures and the same 11 skipped. No Lean process was run to produce this PR.

The same I3 code was independently certified under Lean 4.36.0: 23/23 adversarial probes in the second review round, 5/5 fresh probes in the third, 21/21 `source` and 22/22 `lean` planted faults caught with controls accepted, and 0 false positives across 469 compiler-generated constants on 315 real theorems.

## Residual limits

- A proof step that build-time code plants inside another theorem (a `._proof_1` constant) is indistinguishable from Lean's own dead-branch steps in the compiled environment. The standing rule is never to cite a `._proof_N` constant as a result; unused steps are refused.
- The lock file is unsigned: whoever can write it can strip the I3 field and rehash. CI must pass `--satisfiable-hypotheses lean` from a workflow the tree's authors cannot edit.

> Automated posting by agentic team with human oversight.
