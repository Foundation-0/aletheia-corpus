# Optimized Oblate Gaussian Rounding Lower Bound for Quantum Max Cut (C_50a >= 310789/500000 = 0.621578)

Standalone zero-float verification bundle for the Quantum Max Cut approximation ratio `C_50a`:

- **Certified lower bound:** `C_50a >= 310789/500000 = 0.621578`
- **Improvement over `[Eri50a2026b]`:**
  - `+1.8e-5` above `[Eri50a2026b]`'s published bound (`15539/25000 = 0.62156*`)
  - `+1.16e-5` strictly above `[Eri50a2026b]`'s true curve minimum (`0.6215664`, as corrected by Canli's replay)
- **Method:** Builds directly on `[Eri50a2026b]`'s Lemma 4.1 / Theorem 3.1 (Lasserre level-2 star monogamy, oblate 3D Gaussian rounding, antipodally-conjugate Pythagorean tangent frame, and depth-1 commuting Pauli-rotation circuit), optimizing the rational parameters from `(kappa = 4/5, (28, 45, 53), lam = 79/1000)` to:
  - Oblate eccentricity: `kappa = 41/50`
  - Exact Pythagorean tangent frame: `(a, b, c) = (32504, 52497, 61745)` (`32504^2 + 52497^2 = 61745^2`)
  - Commuting circuit angle: `lam = 2009/25000` (`= 8036/100000`)
- **Verification:** Pure Python 3 stdlib (`int` + `Fraction` only, zero floats, zero `math` import, `0` AST float violations), recomputing exact Machin `pi` and Wallis/Mehler-Hermite series (`K_max = 28`, `R_wallis = 52`) with exact Parseval remainder bounds and adaptive gap-free rational bisection across all `4,754` boxes `(4736, 17, 1)` covering `s in [-1, 1/3]` (`5.20s`, `17.9 MB` RSS, `6/6` negative controls rejected).
- **Verifier SHA-256 (`certify_c50a.py`):** `65fb0ba0daba403e82b325e014fda53c52632b78d0cc4f1815228a681e109594`

## Verification

```bash
python3 -W error certify_c50a.py
```
