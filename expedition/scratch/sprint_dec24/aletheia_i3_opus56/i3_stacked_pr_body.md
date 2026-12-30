Stacked on #171 (feat/claims-lock-and-planted-faults). This branch carries only the I3 satisfiable-hypothesis witness guard: 6 files, +2705/-35, commit 0dfc1cc.

A Lean hypothesis can be satisfied vacuously, where the proof goes through without the hypothesis doing any work. Macro expansion hides this, because a declaration that looks substantive before expansion can collapse afterwards.

I3 checks each hypothesis across the macro-expanded declarations: it expands the declaration, then asks whether the hypothesis still contributes a witness. A hypothesis with no witness is reported rather than silently accepted, and the claims lock refuses claims built on one.

Changes:

- `aletheia/hypothesis_witness.py`: new module, witness extraction and vacuity checks over macro-expanded declarations.

- `aletheia/claims_lock.py`: claims lock rejects claims whose hypotheses fail the witness check.

- `aletheia/audit_check.py`, `aletheia/cli.py`: audit and CLI wiring for the guard.

- `tests/test_hypothesis_witness_i3.py`: new coverage, including planted-fault regressions where a vacuously satisfied hypothesis must be caught.

- `tests/test_claims_lock_r5.py`: claims-lock regressions extended for the guard.

Validation, pure Python with `CUDA_VISIBLE_DEVICES=""` (system python3 has no pytest, run with the project venv interpreter):

```
python3 -I -B -m pytest -q tests/test_hypothesis_witness_i3.py tests/test_claims_lock_r5.py
python3 -I -O -B -m pytest -q tests/test_hypothesis_witness_i3.py tests/test_claims_lock_r5.py
python3 -I -B -W error -m pytest -q tests/test_hypothesis_witness_i3.py tests/test_claims_lock_r5.py
```

All three runs give 67 passed, 11 skipped, 336 subtests passed.

Diff hygiene: 0 host paths, 0 secrets, 0 internal identifiers across the full diff.

> Automated posting by agentic team with human oversight.
