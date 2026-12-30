List Paper XL (`hexagon:2612.10743`) in the README, proof guide and citation file, and wire its two checks into the verifier runner and CI. The four-kernel verifier now records `lean_file` relative to the repository root so it writes the same path in any checkout.

## Verification

Run from the repository root:

```bash
python3 -I -B verifiers/verify_offdiagonal_quotient_matroid_filtrations.py
python3 -I -B verifiers/verify_offdiagonal_matroid_4kernel.py
python3 -I -B -m py_compile verifiers/run_all.py
```

- The certificate passed all 1,359,330 integer checks with zero failures.
- The four-kernel replay passed 18/18 theorems with `axioms=[]` and rejected all 5 planted faults. The generated receipt had no absolute host paths.
- The runner compiled and the workflow YAML parsed.

