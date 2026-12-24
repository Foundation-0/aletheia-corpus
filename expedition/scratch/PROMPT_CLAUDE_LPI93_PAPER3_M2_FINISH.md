FAST FINISH-UP PASS (<=300s) for `U-LPI93-PAPER3-M2` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_paper3_m2_lean/`.

ALREADY COMPLETED ON DISK:
- `verify_paper3_m2.py` (14,112 B)
- `PAPER3_M2_CERT.json` (50,552 B)

DO NOT explore unrelated directories in `scratch/`! Go straight to work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_paper3_m2_lean/`:
1. Run `3× -I` parity check on `verify_paper3_m2.py` (`-I -B`, `-I -O -B`, `-I -B -W error`), confirming identical `PAPER3_M2_CERT.json` SHA-256 and `0` bare asserts. Read the exact `p in {5, 7, 11, 13, 17, 19}` + third-wall results from `PAPER3_M2_CERT.json`.
2. Immediately create `lean-toolchain` (`leanprover/lean4:v4.36.0`), `lakefile.toml` (`[[lean_lib]] name = "Paper3SecondWallM2"`), and `Paper3SecondWallM2.lean` (Pure-`Init` Lean 4.36.0, ZERO Mathlib, ZERO axioms `[]` — NO `propext`, NO `Quot.sound`, NO `Classical.choice`, NO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`!):
   - Prove the general formal algebraic binomial/Newton-identity lifting theorem explaining WHY `(1 + X)^{-p}` produces the exact quadratic correction `-p * L_{p-1} + (p^2/2) * L_{(p-1)/2}^2 (mod p)` (including `C(p+1, 2) = p(p+1)/2` and valuation shift `v_p(p * c) = 1 + v_p(c)`).
   - Prove kernel-certified exact integer-scaled truncated $q$-series certificates for `p = 5, 7, 11, 13` (using exact coefficients from `PAPER3_M2_CERT.json`) proving EVERY coefficient of the cleared-denominator error series is divisible by `p` (lifting error valuation `0 -> >= +1`), PLUS non-vacuity witnesses proving the linear-only error (without the quadratic term) is strictly NOT divisible by `p`!
   - Keep proofs clean, fast, and modular (target `<= 250` lines, building in `< 15s`).
3. Run:
   - `flock /tmp/lean_build.lock lake build` (RC=0)
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh Paper3SecondWallM2` (RC=0)
   - Verify `#print axioms` prints `does not depend on any axioms` on ALL main theorems.
4. Write compact `FINDINGS.md` (`<=30` lines) with exact `p in {5..19}` + third-wall + cusp-form verdicts, Lean theorem count, `leanchecker --fresh RC=0`, and SHA-256s.
5. Run `"$HOME/.local/bin/aletheia" audit-check --safety-scan` on `Paper3SecondWallM2.lean`, `verify_paper3_m2.py`, `PAPER3_M2_CERT.json`, and `FINDINGS.md` (PASS on all 4).
6. Write a `<=10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_paper3_m2_receipt.txt`.
