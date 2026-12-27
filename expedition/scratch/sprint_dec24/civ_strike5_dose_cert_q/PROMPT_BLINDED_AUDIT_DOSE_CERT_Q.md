# Independent Blinded Mathematical & Code Audit (Exact-Rational Compartmental ODE Verifier)

You are performing a strict, independent, read-only audit of an exact-rational ODE enclosure & certificate verification suite in your current working directory (`r1/`).

## Audit Scope
Inspect ALL files in `r1/`:
- `THEOREMS.md`
- `FINDINGS.md`
- `README.md`
- `dose_cert_engine.py`
- `check_dose_certificate.py`
- `mutation_tests.py`
- `certificates/*.json`
- `SHA256SUMS`

## Required Adversarial Checks
1. **Zero-Shared-Code Independence & Soundness of Enclosure Math:**
   - Does `check_dose_certificate.py` import anything from `dose_cert_engine.py`? (Must be ZERO shared code!)
   - Check the exact interval-arithmetic ODE step-verification rule (Taylor/Picard/monotone/Lipschitz enclosure): is every step mathematically SOUND for continuous-time trajectories on `[t_k, t_{k+1}]` (not just discrete grid points), including exact rational rounding, Michaelis-Menten monotonicity/bounds, 2-compartment vancomycin AUC24 quadrature, competitive inhibition DDI bounds, and Bergman glucose-insulin bounds?
   - Check the exact `120 h` crossing claim (`[19.9443, 19.9445]` at `119 h`, `[20.0554, 20.0556]` at `121 h`) and the periodic jitter-box contraction (`[13.5, 16.5] -> [13.5238, 16.4827]`): does the verifier truly prove forward invariance and crossing without hidden floating-point conversions?
2. **Parser & Certificate Security:**
   - Does `check_dose_certificate.py` reject floats, `NaN`/`Inf`, booleans, duplicate JSON keys, malformed rational strings, and non-matching parameter/claim headers?
   - Are there ANY bare `assert`s used for validation, or any float leakage (`float(`, `math.exp`, etc.) in the verifier?
3. **Claims, Scope & Hygiene Check:**
   - Verify EVERY number in `FINDINGS.md`, `README.md`, and `THEOREMS.md` matches the actual certificates and verifier logic.
   - Confirm explicit synthetic-ODE / non-medical-advice scope disclaimer is clear and honest.
   - Check for ZERO `/home/` host paths, ZERO internal tracking IDs, ZERO em-dashes (`—`), and ZERO secrets.

## Output Format
Return a concise structured verdict directly in your final response (do NOT write files — read-only mode):
- **VERDICT:** `PASS` or `FAIL`
- **BLOCKING DEFECTS (P0/P1):** exact file:line + minimal counterexample/reproducer (or `NONE`)
- **NON-BLOCKING NOTES (P2):** brief list (or `NONE`)
- **EXACT CHECK TABLE:** pass/fail per check (1-3).
