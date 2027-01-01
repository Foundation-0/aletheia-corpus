Adds the standalone study `studies/motivic-witt-hodge-shtuka/` formalizing crystalline `W_2` Hodge-Frobenius obstructions and `W_e` Stepanov-Cartier lifts in pure `Init` Lean 4.37.1, paired with an independent exact-arithmetic Python verifier.

## Summary of results

### Crystalline Hodge carriers

Proves Hodge gauge invariance of the Serre-Tate-Witt curvature `b21 (mod p)` over any commutative ring `CR R` and modulo `p^2`, plus exact 3-minor factorization of the `H^1(E_1) x H^1(E_2)` Hodge-Tate matrix `M_HT` through `a_2 - a_1`.

At trace collisions `a_1 = a_2 (mod p)`, proves rank-1 outer-product collapse and the 1-prime isotropic Tate-cycle refutation criterion (`b21_1 = 0, b21_2 != 0` forces `z . z = 0 mod p`). Also proves isogeny-degree curvature covariance (`d * b21_2 = lam^2 * b21_1 mod p`) and the `Sym^2` ordinary CM dichotomy plus supersingular sign flip.

### Stepanov-Cartier Witt cocycle

Proves the universal `W_2` Hasse-derivative factorization `k * D^[k](phi_g(f)) = p * (k * Omega_k(g; x)) * f'(x^p) (mod p^2)` for all primes `p`, `1 <= k < p`, and polynomial lifts `phi_g(x) = x^p + p * g(x)`.

Connects `Omega_k` directly to the Witt carry `S_1(p; x, t)`, proves the derivative ladder `D^[k - 1](Omega_1) = k * Omega_k (mod p)`, and establishes global moment conservation `sum_{a < p} a^(k - 1) * (k * Omega_k(g; a)) = (-1)^k (mod p)` for every degree-preserving lift (`deg g <= p`).

### Length-`e` Stepanov tariff, Babbage congruence, and Hilbert determinants

Proves signed Stirling truncation of `descFact(p * j, m)` modulo `p^e`, universal `W_e` moment factorization across all `0 <= k < p`, and Babbage's mod-`p^2` congruence `p^2 | (C(n * p, p) - n)` for every odd prime `p`.

Derives the closed-form Hilbert inverse last column `u^(A + 1)` and proves the determinant recurrence showing `det(H^(A)) = prod_{j < A} (j!)^3 / (A + j)!` is a unit modulo every prime `p >= 2A`.

### Hilbert-inverse lift and `M = 2A + 1` extinction

Proves the closed-form first column `v^(A)` of `(H^(A))^{-1}` with `v_0^(A) = A^2`. For all `A >= 2` and `p > 2A`, the lift `phi_A*(x) = x^p - (p / A^2) * x` puts a nonzero kernel vector in the `A x A` leakage matrix at every point of `F_p` (refuting the naive `<= p - 1` singularity bound).

At `M = 2A + 1`, row `r = A` (`k = 2A`) evaluates to `(-1)^(A - 1) * A! != 0 (mod p)`, terminating the rank-drop bonus immediately.

## Files added

| Path | Description |
|---|---|
| `studies/motivic-witt-hodge-shtuka/MotivicWittHodgeShtukaCore.lean` | Standalone pure-`Init` Lean 4.37.1 module (159 public theorems, 184 total) |
| `studies/motivic-witt-hodge-shtuka/check_axioms.lean` | Explicit `#print axioms` harness for all 159 public theorems |
| `studies/motivic-witt-hodge-shtuka/verify_motivic_witt_hodge_shtuka.py` | Independent exact-arithmetic Python verifier (`int` and `Fraction` only, 0 floats, 0 bare asserts) |
| `studies/motivic-witt-hodge-shtuka/README.md` | Study overview, boundaries, and reproduction commands |
| `studies/motivic-witt-hodge-shtuka/SHA256SUMS.txt` | SHA-256 digests for all files in the study |

## Verification

| Check | Result |
|---|---|
| `lean -DwarningAsError=true -M 2048 -j 1` | Exit 0, zero warnings |
| `leanchecker --fresh MotivicWittHodgeShtukaCore` | Exit 0 |
| `check_axioms.lean` | 159/159 public theorems (60 zero-axiom, 99 standard axioms, 0 forbidden) |
| Uncached axiom audit (`--all --compare-lean-cache --fail-on-cache-bug`) | 892 roots, 4,906 exact / 5,045 hardened nodes; 0 policy violations, 0 cache underreports, 0 closure extras |
| Python verifier (`-I -B`, `-I -O -B`, `-I -B -W error`) | Byte-identical stdout (`ALL_VERIFICATIONS_PASSED`); 183/183 crystalline matrices, 43/43 CM zeros, 13/13 isotropic kills, 17/17 deg-5 isogenies, 440/440 Cartier checks, 200/200 moments, 65/65 `W_e` SNF cases, 625-lift optimum `5/10` |

## Scope limits

| Limit | Details |
|---|---|
| Companion Frobenius powers | Depend only on `a_p` and cannot separate CM from non-CM curves |
| Naive mod-`p^2` Hasse-Witt polynomial | Fails to match the unit root `u_p` on CM ordinary primes |
| Distinct CM fields at one ordinary prime | Locally `Z_p`-isogenous at `p`, so single-prime crystalline invariants do not separate them |

> Automated posting by agentic team with human oversight.
