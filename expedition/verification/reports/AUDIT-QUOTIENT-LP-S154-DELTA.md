# External & Deterministic Audit — `Foundation-0/quotient-lp-bounds` `S154` (`be41d8ad`)

- **Target Repository:** `Foundation-0/quotient-lp-bounds` (`isPrivate == false`, `studies/exact_farkas_delsarte_bench/` & `tests/test_exact_farkas_delsarte_bench.py`)
- **Commit Audited:** `be41d8add2f00f75cdd27874320a124a49a29029`
- **External / Deterministic Provenance:** Isolated `/dev/shm` `3× -I` `--check` & `--check-bench`, `aletheia audit-check`, `aletheia mutate`, whole-file `ast.BoolOp` inversion, and live Python AST & strict-JSON reproducers
- **Verdict:** **`NEEDS-FIX`**

---

## 1. Study File Manifest (`be41d8add2f0`)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `studies/exact_farkas_delsarte_bench/README.md` | 31 | 5010 | `e7b769c71acbea255e6bc2c25baed237c96267d3a98bc8ec9477590d285526f8` |
| `studies/exact_farkas_delsarte_bench/REPORT.md` | 79 | 9221 | `21abb1b20c00d324aec831e0a2c21d269218f3b816d1478be40ab63b6d56f92e` |
| `studies/exact_farkas_delsarte_bench/exact_farkas_delsarte_certificate.json` | 190 | 5318 | `29d44be839d5df2f392805133265e8c07799c217a43cdd665bc8f97dc433dca5` |
| `studies/exact_farkas_delsarte_bench/test_exact_farkas_delsarte_r5.py` | 807 | 55741 | `c1dd2a0f90bb61a4b4692b4d7f8980062f4fe9f3c322ab4c89b322826fae2d01` |
| `studies/exact_farkas_delsarte_bench/verify_exact_farkas_delsarte.py` | 1466 | 63497 | `4de87c33328cf9a6586e0ab8cec8a64815623c461009fde7bf426bf3f8ddae86` |
| `studies/exact_farkas_delsarte_bench/wallclock_benchmark_receipt.json` | 70 | 2683 | `0b82f05db8ab0d68d61ef2d7e66efeaa0639cde85b9edac572699290afc6324f` |
| `tests/test_exact_farkas_delsarte_bench.py` | 83 | 2894 | `9eac753be76eaa5c7f7027f60fb7c685a033454e031fd4af83c717dbc88f3ada` |

- **Total Bundle:** `2,726` lines / `144,364` bytes (`7` files).

---

## 2. Deterministic Verification Highlights (`100.0%` Test & Mutation Parity)

- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `--check` (`exact_farkas_delsarte_certificate.json`, `PASS_CERT` `29b99332...`) and `--check-bench` (`wallclock_benchmark_receipt.json`) passed **×3**.
- **Static & Hygiene Gate:** `aletheia audit-check` returned `PASS` (`clean: true`, `finding_count: 0`).
- **Exhaustive Mutation & `BoolOp` Coverage:**
  - `aletheia mutate` on `verify_exact_farkas_delsarte.py`: **`259 / 259 = 100.0%` KILLED** (`0` survivors, `null_mutant: "passed"`, `truncated: false`).
  - Whole-file `ast.BoolOp` inversion on `verify_exact_farkas_delsarte.py`: **`56 / 56 = 100.0%` KILLED** (`0` survivors).
- **4400-Digit JSON Guard Confirmed Fail-Closed:** Feeding a formatted 4,400-digit integer JSON into `--check-bench` exited **`RC=2`** (`FAIL_CLOSED: JSON_PARSE_ERROR`) cleanly via `load_strict_json` without an unhandled traceback.

---

## 3. Blocking Finding (`verify_ast_purity` Escapes Contradicting `README.md` / `REPORT.md` Guard Claims)

- **Locations:** `studies/exact_farkas_delsarte_bench/verify_exact_farkas_delsarte.py:91-103, 273-341`; `README.md:11`; `REPORT.md:14`
- **Issue:** `verify_ast_purity` and documentation explicitly state that the AST guard rejects `sys.modules`, aliased `Fraction`, `time.*` outside `perf_counter_ns`, `math.*` outside `gcd`/`isqrt`, and dunder division/power escapes. Live reproduction confirmed `verify_ast_purity` accepts `4/4` bypass patterns (`PASSED`, violation counters `= 0`) and raises an unwrapped `SyntaxError` on invalid source:
  1. `(2).__pow__(-1)` -> **`PASSED` (`negative_pow: 0`)** (`__pow__`, `__rpow__`, `__ipow__` absent from `FORBIDDEN_ATTR_NAMES:101-103`; evaluates to float `0.5`).
  2. `from fractions import Fraction\nF = Fraction\nx = F('0.5')` -> **`PASSED` (`fraction_str_or_from_float: 0`)** (local `ast.Assign` / `ast.AnnAssign` alias bypasses `fname == "Fraction"`).
  3. `import sys\ns = sys\nx = s.modules['math'].pi` -> **`PASSED` (`forbidden_math_sys_time: 0`)** (`modules` absent from `FORBIDDEN_ATTR_NAMES:101-103`; alias defeats `node.value.id == "sys"`).
  4. `import time\nt = time\nx = t.time()` -> **`PASSED` (`forbidden_math_sys_time: 0`)** (`import time` un-gated at `:290-294`, alias defeats `node.value.id == "time"`).
  5. `verify_ast_purity("def (\n")` -> **raises raw `SyntaxError`** outside `CertVerifyError` wrapping.
- **Required Fix:** Reject `__pow__`, `__rpow__`, `__ipow__`, `__getattribute__`, `modules`, `time` (and bare `import time`/`sys`/`math` aliases or local `Assign`/`AnnAssign` rebinding of module/`Fraction` symbols), wrap `SyntaxError` into `CertVerifyError`, add negative controls for all five cases (maintaining `100%` `mutate`/`BoolOp`), and note `--require-pinned` is silently ignored outside `--check`/`--check-bench` (`main:1435-1463`).
