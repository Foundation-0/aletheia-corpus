Adds `studies/chebyshev-rns-parity-g2/`, a standalone Lean 4.37.1 (`import Init` only) formalization (56 public theorems, 60 total with 4 private helpers) and exact Python verifier for the Chebyshev single-byte prime-power RNS ceiling, mod-2 Cartan ramification, modular affine SRAM bank swizzling, and an infinite-order rational `G_2` octonion automorphism.

## Changes

- `studies/chebyshev-rns-parity-g2/ChebyshevRnsParityG2.lean`: 722 lines, 56 public theorems (60 total), `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats` or `exponentiation.threshold` overrides.

  - Chebyshev single-byte RNS optimality: lifts exact 54-channel single-byte capacity from `341.88` to `362.83` bits (`2,027,025x` exact gain) using maximal prime powers `(243, 125, 49, 121, 169)` with lane `256`. Proves pairwise coprimality, coprimality to 8, balanced `int8` residues (`<= 125`), universal LCM optimality (`chebyshev_single_byte_rns_optimal`), and `s32_accum_limits`.

  - Mod-2 Cartan ramification: proves `det_cD4` (`4`), `det_cE8` (`1`), `cartan_mod2_dichotomy`, `e8_left_inverse`, `e8_right_inverse`, `e8_radical_trivial`, and `d4_radical_two_bits`.

  - Affine SRAM swizzling: proves `even_bank_odd_slope_obstruction`, the 32-bank lower bound (`bank32_affine_lower_bound`), the 32-way XOR diagonal crash (`bank32_xor_diag_crash`), sharp `(1, 1, 4, 2)` attainment at `a = 3`, and universal 4-axis injectivity at `a = 2` for every bank count `N` coprime to 6 (`kishnawi_31_all_four_axes`).

  - Infinite-order `G_2(Q)` automorphism and `S4M-03`: proves `g2Rot5_mul_hom`, `g2Rot5_normSq`, `g2Rot5_re_invariant`, `g2Rot5_phi3_invariant`, `g2Shift_mul_hom`, the mod-5 induction (`g2Rot5Pow_mod5`) yielding `g2Rot5_infinite_order`, `phi3_chiral_separation`, `s4m03_quotient_dimensions`, and `SU(4)` norm preservation.

- `studies/chebyshev-rns-parity-g2/check_axioms.lean`: 58 lines, prints axioms for all 56 public theorems without modifying the main Lean file.

- `studies/chebyshev-rns-parity-g2/chebyshev_rns_parity_g2_engine.py`: 294 lines, Python standard library (`int`, `fractions.Fraction`, `hashlib`), zero bare `assert` statements, zero hardcoded local paths.

- `studies/chebyshev-rns-parity-g2/README.md` and `studies/chebyshev-rns-parity-g2/SHA256SUMS.txt`: Verification commands and file checksums.

## Scope limits

- Certifies integer, modular, lattice-determinant, bank-index, and cleared-denominator octonion/spinor identities only; does not launch GPU kernels, measure hardware wall time, or modify existing repository files.

- The Lean module imports `Init` only with zero external library dependencies.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true --root=. -o ChebyshevRnsParityG2.olean ChebyshevRnsParityG2.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms |
| `LEAN_PATH=. leanchecker --fresh ChebyshevRnsParityG2` | 0 | 0 bytes stdout, 0 bytes stderr |
| `LEAN_PATH=. lean check_axioms.lean` (all 56 public theorems) | 0 | 13 zero-axiom, 43 standard only (`propext`, `Classical.choice`, `Quot.sound`) |
| `python3 -I -B chebyshev_rns_parity_g2_engine.py` | 0 | 405 bytes stdout, sha256 `99bc1471eca9` (`CHEBYSHEV_RNS_PARITY_G2_PASS`) |
| `python3 -I -O -B chebyshev_rns_parity_g2_engine.py` | 0 | byte-identical stdout, empty stderr |
| `python3 -I -B -W error chebyshev_rns_parity_g2_engine.py` | 0 | byte-identical stdout, empty stderr |
| `sha256sum -c SHA256SUMS.txt` | 0 | 4/4 OK |

> Automated posting by agentic team with human oversight.
