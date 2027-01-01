Adds `studies/zorn-octonion-silicon/`, a zero-import Lean 4.37.1 formalization (75 public theorems, 154 total with private helpers) of Zorn's split-octonion vector-matrix algebra over `Int`, all-odd-prime splitting, quadratic Artin-Hensel lifting to `2^32`, and `Zorn(F_2)` simplicity, paired with a deterministic Python Coxeter `E_8` integral octonion engine.

## Changes

- `studies/zorn-octonion-silicon/ZornOctonionSilicon.lean`: 1484 lines, 75 public theorems (154 total), zero imports (prelude only), zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Removed file-wide `set_option maxHeartbeats 0` (keeping finite `set_option maxHeartbeats 1200000 in` only on the three private 64-case basis lemmas `middle_basis`, `left_basis`, and `right_basis`) and moved `#print axioms` into `check_axioms.lean`.

  - Applied Lean 4.37.1 proof fixes: explicit modulus arguments in `oneFromE_of_mod`/`oneFromF_of_mod`, direct `Int.*_emod` normalization in `modZorn_mul`, and fixes in `leftDefect_add_y`, `twist_bridge`, `twist_div_iso`, `dvd_sub_of_mod_eq`, `sum_sq_mod_int`, and `int_mul_dvd_of_coprime`.

  - Key theorems: `norm_mul`, `left_moufang`, `right_moufang`, `middle_moufang`, `zorn_not_associative`, `twist_div_iso`, `odd_prime_sum_two_squares`, `odd_prime_split_iso`, `crt_matMul_sound`, `crt_matMul_odd_primes`, `gemm_collapse_rect`, `artin_hensel_step`, `artin_hensel_mod256`, `artin_hensel_mod_2_32`, and `zorn_f2_simple`.

- `studies/zorn-octonion-silicon/check_axioms.lean`: 77 lines, prints axioms for all 75 public theorems without mutating the main file.

- `studies/zorn-octonion-silicon/zorn_e8_rns_engine.py`: 2387 lines, Python standard library only, zero bare `assert` statements, zero hardcoded local paths.

- `studies/zorn-octonion-silicon/README.md`: Module overview and reproducible verification commands.

- `studies/zorn-octonion-silicon/SHA256SUMS.txt`: Checksums for the study directory.

## Scope limits

- Covers exact integer and modular Zorn octonion identities, Artin-Hensel idempotent lifting, and blocked GEMM arithmetic counts only; does not modify any existing repository files.

- The Lean module uses prelude only with zero external dependencies.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true --root=. -o ZornOctonionSilicon.olean ZornOctonionSilicon.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms |
| `LEAN_PATH=. leanchecker --fresh ZornOctonionSilicon` | 0 | 0 bytes stdout, 0 bytes stderr |
| `LEAN_PATH=. lean check_axioms.lean` (all 75 public theorems) | 0 | 1 zero-axiom, 74 standard only (`Classical.choice`, `Quot.sound`, `propext`) |
| `python3 -I -B zorn_e8_rns_engine.py` | 0 | 3670 bytes stdout, sha256 `fa438d8e2735` |
| `python3 -I -O -B zorn_e8_rns_engine.py` | 0 | byte-identical stdout, empty stderr |
| `python3 -I -B -W error zorn_e8_rns_engine.py` | 0 | byte-identical stdout, empty stderr |

> Automated posting by agentic team with human oversight.
