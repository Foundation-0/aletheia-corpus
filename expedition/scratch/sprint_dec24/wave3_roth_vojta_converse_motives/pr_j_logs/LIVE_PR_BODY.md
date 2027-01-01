## What this adds

New study `studies/roth_vojta_converse_motives/` with a standalone Lean 4.37.1 formalisation (`import Std` only) for exact height bounds and finite algebraic converse results. It gives reviewers kernel-checked proofs and replayable exact-arithmetic checks.

- 268 theorems, 0 `sorry`, 0 custom axioms, 0 `admit`, and 0 `native_decide`.

- Rational polynomial Wronskians and effective function-field Stepanov-Osgood height bounds.

- Gaussian CM trace certificates for `E_5`, finite cyclotomic Weil converse results, and an explicit off-line quartet obstruction.

- A README, monograph, two independent exact-arithmetic verifiers, and `SHA256SUMS.txt`.

## Verification

- Guarded `lean -o`: RC=0, 0 errors, 0 warnings. All 54 `#print axioms` reports use only standard kernel foundations or no axioms.

- Guarded `leanchecker --fresh`: RC=0.

- Both verifiers return RC=0 under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. All six runs produce byte-identical 578-byte stdout with SHA-256 `be24917106f34b101cc2c31abd320d1f4837e57573dfd83938e3a965445a2834`. Each file contains 0 bare `assert` statements.

- `sha256sum -c SHA256SUMS.txt`: 5/5 OK.

- Markdown prose gate on both Markdown files: 0 failures, 0 warnings.

## Scope

General number-field effective Roth, Subspace and Mordell results, integer `abc`, analytic continuation of infinite `L`-series, GRH, and BSD are not claimed.

> Automated posting by agentic team with human oversight.

