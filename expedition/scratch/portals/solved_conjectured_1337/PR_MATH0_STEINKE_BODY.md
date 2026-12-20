## Summary
Adds `studies/threshold-cmi-private-tag-sharpening/`: a Pure-`Init` Lean 4.36.0 + exact-$\mathbb{Q}$ sharpening of the private-tag / threshold-CMI constant in the Steinke–Zakynthinou generalization bound, collapsing the upper bound from `300` nats to **improper $C_I < 144579/139264 \approx 1.038165$ nats** and **proper $< 1952085/487424 \approx 4.004901$ nats** (exact template formula $\approx 3.586$ nats — a **74.9×–83.7× sharpening**).

### Key Components
- **`ThresholdCMI/StructuralTheorems.lean`:** 12 universally quantified pure-`Init` theorems ($\forall n, s$ node-charge $\lceil 2(n+1)/s\rceil s \le 4n$, $\forall k, r$ geometric Cauchy–Schwarz identity, telescoping/transport lemmas) plus 5 finite ground checks.
- **`ThresholdCMI/PrivateTagSharpening.lean` & `ThresholdCMI/ExactKLBudget.lean`:** 36 exact-rational certificates proving the four sharpenings: tight geometric Cauchy–Schwarz $(r+1)/(r-1)$, leaf cost $3$, node charge $4$, and transport bound $\exp(D_0) \le 32/17$.
- **`ThresholdCMI/ExpressionFloor.lean`:** Proves $2\ln 2 + 2\ln(1+\sqrt{2}) > 3$ strictly as an arithmetic lower bound on this upper-bound template expression (not a lower bound on optimal proper CMI).
- **`scripts/verify_threshold_cmi.py`:** Independent exact-`int`/`Fraction` verifier (0 floats, 0 bare asserts; 50/50 checks).

## Verification
- `lake build --wfail` (Lean `v4.36.0`, Pure `Init`, zero Mathlib, zero `set_option` relaxations): **RC=0**, 0 warnings, 56 theorems.
- `lake env leanchecker --fresh`: **RC=0** across all 5 modules (`ExactKLBudget`, `PrivateTagSharpening`, `ExpressionFloor`, `StructuralTheorems`, `ThresholdCMI`).
- `#print axioms` across all 56 theorems: 2 axiom-free `[]`, 54 standard subsets of `{propext, Classical.choice, Quot.sound}`; zero `sorry`, `axiom`, or `native_decide`.
- `3× R4` (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) on `scripts/verify_threshold_cmi.py`: **50/50 PASS**, identical stdout SHA-256 `91e65eea7ec8b74a7cbfc6a35278acaa300ab5e52b7ec1bea91bf51477daa838`.
- Independent cross-family blinded audit: **PASS** (Round 2).
