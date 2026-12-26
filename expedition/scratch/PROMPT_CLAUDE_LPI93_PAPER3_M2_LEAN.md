You are executing `U-LPI93-PAPER3-M2` (pure mathematics & Pure-Init Lean 4.36.0 formalization) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_paper3_m2_lean/`.

CONTEXT FILE TO READ FIRST:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math_to_math_convergence_weave/probe_faulhaber_wall_neighbors.py` (especially `N2`: Paper #3 `all-r-fcq` bridge, `NP(H^{-p}) = NP(L) + (0, +1)`, and the newly discovered quadratic congruence at the second wall `M_2 = p - 1`:
  `Psi_{p, p-1}(q) == -p * L_{p-1}(q) + (p^2 / 2) * L_{(p-1)/2}(q)^2 (mod p)`
  verified for `p in {5, 7, 11, 13}`!)
- Also inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math_to_math_convergence_weave/FAULHABER_WALL_WHY_PEEL_AND_NEIGHBORS.md` (N2 section) for exact notation & definitions.

OBJECTIVES:
1. **Exact-Z/Q Frontier Extension (`verify_paper3_m2.py`):**
   - Implement a clean exact-Z/Q verifier (`int`/`fractions.Fraction`, 0 floats, 0 bare `assert`s) extending `N2` to `p in {5, 7, 11, 13, 17, 19}` (up to exact $q$-degree sufficiently high to distinguish Eisenstein + cusp-form space $S_{p-1}(\mathrm{SL}_2(\mathbb{Z}))$, e.g. $q^{15}$ or $q^{20}$!).
   - Specifically test:
     (a) Does the exact quadratic congruence `Psi_{p, p-1}(q) == -p * L_{p-1}(q) + (p^2 / 2) * L_{(p-1)/2}(q)^2 (mod p)` hold for ALL `p in {5, 7, 11, 13, 17, 19}` (even at `p = 13`, where `dim S_{12} = 1`, `p = 17` where `dim S_{16} = 1`, and `p = 19` where `dim S_{18} = 1`), and what is the EXACT valuation lift `v_p(err)` (`0 -> +1` or higher)?
     (b) Test whether there is a THIRD wall at `M_3 = (3/2)(p-1)` or `2(p-1)` (or cubic term `- (p^3/6) L^3` / next binomial coefficient of `(1 + X)^{-p}`) — check exact error valuations!
     (c) Run `3× -I` (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, `-I -B -W error`), write `PAPER3_M2_CERT.json` with identical SHA-256 across all 3 runs.

2. **Pure-Init Lean 4.36.0 Formalization (`Paper3SecondWallM2.lean`, ZERO Mathlib, ZERO Axioms `[]`):**
   - Set up `lean-toolchain` (`leanprover/lean4:v4.36.0`) and `lakefile.toml` (`[[lean_lib]] name = "Paper3SecondWallM2"`).
   - Prove with ZERO axioms (`#print axioms` prints `does not depend on any axioms` — NO `propext`, NO `Quot.sound`, NO `Classical.choice`, NO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`!):
     (a) **General Formal Algebraic Mechanism (for arbitrary prime/integer `p` and truncated formal series / polynomial rings over `Int`):**
         - Prove the exact algebraic binomial/Newton-identity lifting theorem explaining WHY the quadratic correction `(1 + p*u + p^2*v)` cancels the `O(p^0)` residue of `(1 + X)^{-p}` at degree `M_2 = p - 1` when `v_p(c_{(p-1)/2}) = -1` and `v_p(c_{p-1}) = -1`, AND prove the exact Newton-polygon valuation-shift theorem `v_p(p * c) = 1 + v_p(c)` (parallel shift `(0, +1)` + quadratic cross-term `C(p+1, 2) = p(p+1)/2` yielding the exact `p^2/2` factor modulo `p`!).
     (b) **Kernel-Certified Concrete $q$-Series Certificates:**
         - Prove exact integer-scaled truncated $q$-series certificates for `p = 5`, `p = 7`, `p = 11`, and `p = 13` (and `p = 17` if fast within budget!) confirming that every coefficient of the cleared-denominator error series `E_p(q)` is divisible by `p` (lifting error valuation from `0` to `>= +1`), AND proving the un-corrected error at `p = 5, 7, 11, 13` is strictly `not divisible by p` (non-vacuity witness!).
   - Verify with:
     `flock /tmp/lean_build.lock lake build` (RC=0)
     `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh Paper3SecondWallM2` (RC=0)
     `#print axioms` on ALL key theorems = `[]` (no axioms).

3. **Safety & Packaging:**
   - Write compact `FINDINGS.md` (`<=30` lines) with exact theorem list, exact `p in {5..19}` results (including cusp-form / third-wall checks), and SHA-256 hashes.
   - Run `"$HOME/.local/bin/aletheia" audit-check --safety-scan` on `Paper3SecondWallM2.lean`, `verify_paper3_m2.py`, `PAPER3_M2_CERT.json`, and `FINDINGS.md` (PASS on all).
   - Write a <=10-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_paper3_m2_receipt.txt`.
