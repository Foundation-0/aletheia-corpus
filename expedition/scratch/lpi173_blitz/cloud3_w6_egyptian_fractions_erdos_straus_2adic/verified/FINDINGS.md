# Verification findings

**PASS.** Local commit created and independently checked.

## Result

$M(p(p-2))=p(p-1)$ and $M(2p(p-1))=p(2p-1)$ for prime $p>7$. The general lower bound is $z\ge pt+p$ under the nondivisibility assumptions.

## Verification

- Lean 4.36.0, `import Init` only. The proof was extracted byte-for-byte and compiled with `-DwarningAsError=true`.
- Both `leanchecker -v` and `leanchecker --fresh` exited successfully.
- Axiom audit covered all 2 top-level theorem declarations. The union is exactly `[propext, Classical.choice, Quot.sound]`. See `axiom_audit.log` for the individual results.
- Source audit found zero `sorry`, `admit`, custom `axiom` declarations, `native_decide` or `unsafe` tokens.
- Python AST audit found zero `assert` statements, floating-point or complex literals or calls, and true-division operators. All executions under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error` passed with identical output. Each execution covered 182 sharp threshold cases, 1,785 general obstruction cases, and 3 composite controls.
- SHA-256 checks passed for the local proof and oracle and all six files in the committed checksum manifest.

## SHA-256

- Proof `ThreeTermEgyptianFractions.lean` — `9aaad44c92d983dd97f9aa69a2633e8589f89262c8a1ec52eca915e3f9e739bc`
- Oracle `verify.py` — `0559b00f368ffd2e2901cdf677b8f0b89dcb75ab084d1c16941ccd915d2018e9`

## Local staging

- Checkout — `/tmp/pr_math0_egyptian_three_term` (disk-backed via a symbolic link to accommodate the temporary filesystem quota).
- Branch — `feat/three-term-egyptian-fraction-thresholds`
- Commit — `24bb32ea7770e3d82e2b6a58286668bdc94eca1b`
- Base — `7e3f3369c5d14cf56bb27ded4ca5afc6ae5ef4c7`
- Directory — `studies/three-term-egyptian-fraction-thresholds/`
- Author and committer — Ahraz Arifuddin <ahraz.arifuddin@gmail.com>
- Seven added files, clean working tree, no compiled objects, no provenance leaks and no push.

Publication priority remains unconfirmed.
