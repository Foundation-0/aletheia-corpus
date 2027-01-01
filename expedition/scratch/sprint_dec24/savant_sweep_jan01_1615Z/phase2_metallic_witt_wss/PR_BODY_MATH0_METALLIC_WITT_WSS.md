## Summary

This PR adds a standalone pure-`Init` Lean 4.37.1 study and an independent exact Python verifier under `studies/metallic-witt-wall-sun-sun/`. It proves a universal mod-`p^2` matrix Witt-carry law for `M_m = [[m, 1], [1, 0]]`, a 4-way Wall-Sun-Sun and Pisano-lift equivalence across split and inert sectors, and the companion Mersenne vs Fermat-shift modulus separation.

## Files Added

- `studies/metallic-witt-wall-sun-sun/MetallicWittWallSunSunCore.lean`: 38 public `import Init` Lean 4.37.1 theorems (2,340 lines; zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `maxHeartbeats`).

- `studies/metallic-witt-wall-sun-sun/check_axioms.lean`: `#print axioms` audit for all 38 public theorems (4 zero-axiom, 2 `[propext]`, 32 standard `[propext, Classical.choice, Quot.sound]`, zero custom axioms).

- `studies/metallic-witt-wall-sun-sun/verify_metallic_witt_wss.py`: standard-library exact integer and `Fraction` verifier across 3 suites (323 lines; zero floats, zero bare `assert` statements).

- `studies/metallic-witt-wall-sun-sun/README.md`: plain-language overview, replay commands, theorem summary, and scope limits.

- `studies/metallic-witt-wall-sun-sun/SHA256SUMS.txt`: SHA-256 manifest sealing the study files.

## Mathematical Results

| Pillar | Exact theorems and witnesses proved |
|---|---|
| Metallic companion ring and harmonic Lucas Witt-carry law (21 theorems) | Pure-`Init` proofs of binomial absorption, Euclid's lemma, `p | C(p, j)`, `C(p - 1, j - 1) == (-1)^(j - 1) (mod p)`, integer binomial expansion, Freshman's Dream, Fermat's Little Theorem, and the Euler-Legendre sector dichotomy. Proves Cayley-Hamilton, Lucas matrix powers, `2 * M_m^n = L_n(m) * I + U_n(m) * (2 * M_m - m * I)`, Cassini's identity `L_n^2 - (m^2 + 4) * U_n^2 = 4 * (-1)^n`, and exact neighbor recurrences. Over `Z[theta]/(theta^2 - m*theta - 1)`, proves `m^(2k+1) - L_(2k+1)(m) = sum_{j=1}^k (-1)^j * C(2k+1, j) * L_(2k+1-2j)(m)`, integrality of `S_1 = (L_p(m) - m^p) / p`, `L_p(m) - m = p * (delta_p(m) + S_1)`, and `(k!) * S_1 == sum_{j=1}^k (k! / j) * L_(p-2j)(m) (mod p)` for every odd prime `p = 2k + 1`. |
| Universal matrix Witt-carry law, Wall-Sun-Sun equivalence, and Pisano lift (12 theorems) | For every `m : Int`, odd prime `p` not dividing `m^2 + 4`, and `eps in {+1, -1}` with `p | ((m^2 + 4)^((p-1)/2) - eps)` and `n = p - eps`, proves `p | U_n(m)`, `p^2 | (L_n(m) - 2*eps)`, `p^2 | ((m^2 + 4) * U_n(m) - 2 * (L_p(m) - m))`, and `2 * (m^2 + 4) * M_m^n == 2 * (m^2 + 4) * eps * I + 2 * (L_p(m) - m) * (2 * M_m - m * I) (mod p^2)`. Proves the 4-way equivalence `p^2 | U_n(m) <-> M_m^n == eps * I (mod p^2) <-> p^2 | (L_p(m) - m) <-> p | (delta_p(m) + S_1)` and the Pisano period-lift theorem (`M_m^k == I (mod p^2)` iff `p | (delta_p(m) + S_1)`, else exact period `p * k`). Refutes the naive `(M_m - I)^p / p` lift via `det(M_m - I) = -m`. Proves soundness of fast binary modular evaluators (`powModNat_sound`, `matPowModNat_sound`, `lucasLModNat_sound`) and certifies Pell (`m = 2`) witnesses `p = 13` (inert, `6 + 7 = 13`) and `p = 31` (split, `12 + 19 = 31`) plus `m in {4, 5, 7, 9, 12}` up to `p = 89`. |
| Split and inert companion: Mersenne inertness vs Fermat-shift moduli (5 theorems) | Proves `(2^r - 1) % 4 = 3` for all `r >= 2`, proves no prime `p == 3 (mod 4)` divides `a^2 + 1`, and proves no Mersenne prime `2^r - 1` (`r >= 2`) splits in the Gaussian integers or divides `2^(2k) + 1`. Proves every odd prime `p` dividing `2^(2k) + 1` has shift root `a = 2^k` and `p % 4 = 1`, certifying `p in {5, 13, 17, 29, 41, 113, 241}` including `64^2 + 1 = 17 * 241`. |

## Verification

- Lean 4.37.1 (`lean -M 2048 -j 1 -DwarningAsError=true`): exit 0, zero warnings, zero `.olean` artifacts left in tree.

- Fresh kernel check (`leanchecker --fresh MetallicWittWallSunSunCore`): exit 0.

- Axiom audit (`check_axioms.lean` 38/38 and uncached transitive audit over 644 roots / 2,363 hardened nodes): `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0`.

- Python verifier (`-I -B`, `-I -O -B`, `-I -B -W error`): all three runs exit 0 with byte-identical stdout SHA-256 `0b6b34e534fe80ddcb433dca5d11bc1976a4ed99c068e3f7caf70e7276c10576` (payload `8ad5ec04bada33fdc6bf55aeb9e6b832ddd5cf569a71575eb421da074d47576e`), verifying 528 matrix pairs, 180 Pisano period lifts, 532 naive-lift refutations, 675 harmonic Witt checks, and all 24 primes `p == 1 (mod 4)` up to 256.

- Manifest and hygiene checks: `sha256sum -c SHA256SUMS.txt` OK, zero `__pycache__`, zero host-path or internal-identifier leaks.

> Automated posting by agentic team with human oversight.
