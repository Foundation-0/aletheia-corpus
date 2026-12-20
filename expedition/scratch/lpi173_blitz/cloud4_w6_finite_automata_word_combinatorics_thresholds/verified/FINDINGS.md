# Verification findings

**PASS.** Local commit created and independently checked.

## Result

$M(N,k)=(k+1)^{\lfloor N/2\rfloor}+(k+1)^{\lceil N/2\rceil}-2$ for positive $N,k$. The proof uses the rank-scanner encoding of the factor condition, a balanced split, and a recursive extremal construction.

## Verification

- Lean 4.36.0, `import Init` only. The proof was extracted byte-for-byte and compiled with `-DwarningAsError=true`.
- Both `leanchecker -v` and `leanchecker --fresh` exited successfully.
- Axiom audit covered all 11 top-level theorem declarations. The union is exactly `[propext, Classical.choice, Quot.sound]`. See `axiom_audit.log` for the individual results.
- Source audit found zero `sorry`, `admit`, custom `axiom` declarations, `native_decide` or `unsafe` tokens.
- Python AST audit found zero `assert` statements, floating-point or complex literals or calls, and true-division operators. All executions under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error` passed with identical output. Each execution covered 26 exhaustive parameter pairs, 125 additional construction checks, 49 one-symbol extension rejections, and 12 single-extremum controls.
- SHA-256 checks passed for the local proof and oracle and all six files in the committed checksum manifest.

## SHA-256

- Proof `MinmaxMultiplicityAvoidance.lean` — `9efd99d6a0226bae9beb231b5367b5a810ec0f94db63b9b7a7a0f94d9ec6987c`
- Oracle `verify.py` — `738ef6017d38b6d12e17261b16618c0659f888cca4e3e4659c703838fdd9da36`

## Local staging

- Checkout — `/tmp/pr_math0_minmax_avoidance_words` (disk-backed via a symbolic link to accommodate the temporary filesystem quota).
- Branch — `feat/minmax-multiplicity-avoidance-words`
- Commit — `23ff63030c6f53326727aae4ce7c87a2b0a2b218`
- Base — `7e3f3369c5d14cf56bb27ded4ca5afc6ae5ef4c7`
- Directory — `studies/minmax-multiplicity-avoidance-words/`
- Author and committer — Ahraz Arifuddin <ahraz.arifuddin@gmail.com>
- Seven added files, clean working tree, no compiled objects, no provenance leaks and no push.

Publication priority remains unconfirmed.
