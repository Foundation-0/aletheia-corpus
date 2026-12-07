Perform a concise read-only anti-vacuity and signature-fidelity sanity check on `WeightSpaceHolonomy.lean` (against `LOCKED_SIGNATURES.json`).
Check:
1. All 13 locked `Lock.*` definitions and theorem headers (`affine_eval`, `affine_comp`, `affine_chain`, `edit_iff`, `lora_span`, `lora_left_inverse`, `projector_compile`, `multitask`, `residual_iff`, `integer_scale`, `frobenius_bound`, `bottleneck`, `witness4`) are mathematically non-trivial and non-vacuous (zero `x = x`, `False -> P`, `True`, or dummy-parameter smuggling).
2. `FourBit.codesOK` checks all 14 concrete integer matrices strictly within `[-8, 7]` and `witness4` checks `U^T V = 0`, `U^T U = V^T V = 2 I_2`, `dequant(delta) U = 0`, `frobSq(dequant(delta) V) = 25/4 > 0`, edited intertwiner commutation, hub product `I_2`, and bottleneck holonomy `10 > 0`.
3. Zero forbidden escapes (`sorry`, `axiom`, `native_decide`, `unsafe`, `partial`, `Float`, `import`, `set_option`).
Reply with a compact JSON object: `{"module": "WeightSpaceHolonomy", "locked_checked": 13, "vacuous_count": <int>, "forbidden_count": <int>, "verdict": "PASS"|"FAIL", "notes": "<=120 chars"}`.
