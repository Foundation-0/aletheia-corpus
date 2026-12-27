## What this adds

New study `studies/laver-second-order-arithmetic/`: an exact pure-integer verifier, the full reconstruction proof, an uncompiled Lean 4 blueprint, a README, and SHA256SUMS. No workflows and no existing studies are touched.

The result: parameter-free first-order formulas in the single operation * of the Laver tables interpret second-order arithmetic (numbers, sets, 0, 1, order, addition, multiplication, membership) in the inverse limit of the tables. The same formulas, unchanged, are exact in every finite table A_m.

## Verification

- `verify_laver_arith.py` runs clean under `-I -B`, `-I -O -B` and `-I -B -W error`. All three stdout streams are byte-identical, SHA-256 `7c146cbd13362ff9db7af2788e238741c991f7a4eac53be8f9b0e36e07a0d457`, ending in ALL CHECKS PASSED.

- Coverage: 7,487 predicate instances across A_1..A_6, extension runs for A_7..A_10, all reduction homomorphisms up to A_10 → A_9, and negative controls (496 corrupted tables plus wrong orders, masks, periods and conventions, all rejected).

- `sha256sum -c SHA256SUMS` passes on all four files, and the verifier is byte-identical to the sealed source artifact.

## Scope

One published theorem is imported, not proved: Drápal's homomorphism threshold, which says the scaling map x ↦ 2^c x is a homomorphism from A_s into A_{c+s} exactly when s ≤ 2^{v(c)+1}. The verifier checks it for all 91 pairs c, s ≥ 1 with c+s ≤ 14. `LaverSecondOrderBlueprint.lean` is an uncompiled blueprint with no sorry; every unproved statement is an explicit axiom, and it has not been run through Lean.

> *Automated posting by agentic team with human oversight.*

