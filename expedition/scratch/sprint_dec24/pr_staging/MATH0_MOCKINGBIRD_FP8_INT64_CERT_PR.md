Adds `studies/mockingbird-fp8-int64-cert/`, a standalone Lean 4.37.1 (`import Init` only) formalization (31 public theorems) and exact Python verifier for certified 2-slice FP8 Newton-Schulz contraction, order-independent `int64` ceiling-norm reduction, and binade-exact E4M3 error bounds.

## Changes

- `studies/mockingbird-fp8-int64-cert/MockingbirdCert.lean`: 351 lines, 31 public theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides.

  - Exact `A_2` contraction and `CERT8` jets: proves the cleared-denominator factorization `8 q^5 - P(p, q) = (q - p)^3 (8 q^2 + 9 p q + 3 p^2)`, universal cubic contraction `0 <= 1 - f(s) <= (5/2)(1 - s)^3` on `[0, 1]` (`a2_cubic_contraction_cleared`), `CERT8` step-8 dyadic jet offsets (`cert8_step8_jet_at_one`), and `1.0125` margin gaps (`1/(5 * 2^52)` in binary64, `1/(5 * 2^22)` in fp32).

  - Order-independent `int64` ceiling norm: proves `treeEvalWrap64_eq_foldWrap64` (every binary reduction tree produces the identical `Z / 2^64 Z` sum), `termMax40_val` (`2^40 - 2^17 + 1`), sharp flat length `N_max = 2^23 = 8,388,608`, shifted chunk-4096 length `8,589,935,615`, `T < 2^62` length `4,294,967,807`, `2^41` cap length `4,194,303`, and `ceilSum_sandwich`.

  - 2-slice E4M3 bounds and `split_flags` falsifiers: proves `two_slice_e4m3_unit_bound` (`<= 1/1024` on `[1/2, 1]`), attainment at `529/1024` (refuting `9.75e-4 = 39/40000` by `1/640000` and beating BF16 `1/512`), `4x` peak-binade scaling to `1/256` at `529/256` on `[2, 4)` (constant relative error `1/529`), and `split_flags_band_exit_falsifiers`.

- `studies/mockingbird-fp8-int64-cert/check_axioms.lean`: 33 lines, prints axioms for all 31 public theorems without modifying the main Lean file.

- `studies/mockingbird-fp8-int64-cert/mockingbird_fp8_int64_cert_engine.py`: 197 lines, Python standard library (`int`, `fractions.Fraction`, `hashlib`), zero bare `assert` statements, zero hardcoded local paths.

- `studies/mockingbird-fp8-int64-cert/README.md` and `studies/mockingbird-fp8-int64-cert/SHA256SUMS.txt`: Verification commands and file checksums.

## Scope limits

- Certifies exact integer, cleared-denominator rational, modular tree-sum, and E4M3 quantization identities only; does not launch GPU kernels, claim hardware speedups, or modify existing repository files.

- The Lean module imports `Init` only with zero external library dependencies.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true --root=. -o MockingbirdCert.olean MockingbirdCert.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms |
| `LEAN_PATH=. leanchecker --fresh MockingbirdCert` | 0 | 0 bytes stdout, 0 bytes stderr |
| `LEAN_PATH=. lean check_axioms.lean` (all 31 public theorems) | 0 | 15 zero-axiom, 16 standard only (`propext`, `Classical.choice`, `Quot.sound`) |
| `python3 -I -B mockingbird_fp8_int64_cert_engine.py` | 0 | 252 bytes stdout, sha256 `1208eb9d87ad` (`MOCKINGBIRD_FP8_INT64_CERT_PASS`) |
| `python3 -I -O -B mockingbird_fp8_int64_cert_engine.py` | 0 | byte-identical stdout, empty stderr |
| `python3 -I -B -W error mockingbird_fp8_int64_cert_engine.py` | 0 | byte-identical stdout, empty stderr |
| `sha256sum -c SHA256SUMS.txt` | 0 | 4/4 OK |

> Automated posting by agentic team with human oversight.
