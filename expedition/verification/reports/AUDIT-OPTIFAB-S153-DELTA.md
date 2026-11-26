# External & Deterministic Delta Audit — `aska-physical/optifab` `S153` (`3081b515`)

- **Target Repository:** `aska-physical/optifab` (`isPrivate == false`, `studies/biomimetic-historical-exact-mechanics/`, commit `3081b5152172706353316468b3786eba2304f081`)
- **Provenance:** Read-only external audits (`claude 2.1.332` `sonnet` on README/REPORT & Python Part 1; `hermes v0.23.4` on Python Part 3 & `REPORT.md`; `vibe 3.1.4` `deepseek-v4-1-flash-1017` attempted Part 2 but failed `RC=3`) paired with isolated `/dev/shm` `3× -I` `--check` & R5 tests, `aletheia mutate`, whole-file `ast.BoolOp` inversion, and live Python/CLI reproducers
- **Verdict:** **`NEEDS-FIX`**

---

## 1. Bundle SHA-256 Manifest (`3081b5152172`)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `studies/biomimetic-historical-exact-mechanics/README.md` | 52 | 5517 | `92a1a3c3f05499edff39c4ca065f652266563dc273d1b6653e17ff7340eaf950` |
| `studies/biomimetic-historical-exact-mechanics/REPORT.md` | 130 | 16287 | `ec7945ac3aa96eb14a942e63afd7acbdd2889dec0f5dc9de440628bc5622f0f4` |
| `studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_audit.py` | 1858 | 74104 | `0d859bf4ce400300575ca358843d4612097a9168877bb20e1b88a5dd19f0b580` |
| `studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_certificate.json` | 184 | 7695 | `6c62691a8bc3fa5f0c67630febc4461f3c1ced4e36cc3d47df3ce6d32e8640e4` |
| `studies/biomimetic-historical-exact-mechanics/test_biomimetic_historical_mechanics_r5.py` | 542 | 33633 | `d7657d4a94924e68824ffa1807db189ffa13523a8da5c86c9d6d90342b79299c` |

- **Total Audited Target:** `2,766` lines / `137,236` bytes (`5` files).

---

## 2. Verified Determinism, Mutation Gates, & Disproved Claims

- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `--check` (`912917eb...`) and R5 tests passed **×3**.
- **Exhaustive Mutation & `BoolOp` Coverage:**
  - `aletheia mutate` on `biomimetic_historical_mechanics_audit.py`: **`137 / 137 = 100.0%` KILLED** (`0` survivors, `null_mutant: "passed"`, `truncated: false`).
  - Whole-file `ast.BoolOp` inversion on `biomimetic_historical_mechanics_audit.py`: **`24 / 24 = 100.0%` KILLED** (`0` survivors).
- **External Suspects Disproved Live / by Text Inspection:**
  - `(2).__pow__(-1)`, `(1).__float__()`, `vars(math)['sqrt'](2)`, negative exponent `x = 2 ** exp`, `math.sin(1)`, and `def (\n` are ALL blocked cleanly by `audit_source_zero_float_ast`.
  - Machin pure-Q alternating-series bracket (`16*atan(1/5) - 4*atan(1/239)`) is sound (`PI_LO < pi < PI_HI`).
  - `REPORT.md:130` wording (`--guards require_ok`) refers to external mutation-runner invocations, not a flag on `biomimetic_historical_mechanics_audit.py`.

---

## 3. Blocking Findings (Live-Reproduced)

### Finding 1 (HIGH): Quadratic $\Theta(N^2)$ ReDoS Backtracking in `ENERGY_VALUE_RE`
- **Location:** `studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_audit.py:165-179`
- **Details:** Adjacent `_NUM` (`\d[\d.,]*(?:e[+-]?\d+)?`) and `_SEP` (`[^a-z0-9]*`) both match `.` and `,`. On hostile strings lacking a trailing unit token, backtracking scales quadratically with string length across every key/value scanned up to 1 MiB.
- **Live Reproduction:**
  - `ENERGY_VALUE_RE.search("1" + "." * 1000)` -> `0.0268s` (`0.0208s` earlier)
  - `ENERGY_VALUE_RE.search("1" + "." * 3000)` -> `0.2265s` (`0.1895s` earlier; `8.5x` for `3x` input length, `2.1402s` at `n=10000`).
- **Required Fix:** Make `_SEP` exclude `.,` (or use possessive quantifiers) and add a per-string length cap + adversarial linear-time timing test.

### Finding 2 (MED): `--expected-source-sha256` Silently Ignored Outside `--check`
- **Location:** `biomimetic_historical_mechanics_audit.py:1831-1851`
- **Live Reproduction:** Running `biomimetic_historical_mechanics_audit.py --standalone --expected-source-sha256 0000000000000000000000000000000000000000000000000000000000000000` exited **`RC=0`** while ignoring the mismatching pin (same for `--write`). Reject `--expected-source-sha256` when supplied with `--standalone`/`--write` or enforce it uniformly across all modes, and catch non-`MechanicsAuditError` serialization/parse errors under `--check`.

### Finding 3 (MED): `audit_source_zero_float_ast` Bypassed via `sys.modules` & Unbounded Literal Power
- **Location:** `biomimetic_historical_mechanics_audit.py:145-157`
- **Live Reproduction:** Calling `audit_source_zero_float_ast` returned all 9 flags `True` (`PASS`) on:
  - `import sys\nx = sys.modules['math'].pi` (float pi obtained via allowed `import sys`)
  - `x = 10 ** 999999999` (unbounded literal exponent DoS).
- **Additional Note:** Tighten `_FORBIDDEN_VALUE_RE` for space-separated `250 W/ token`, tighten `_read_source_file` (`O_NOFOLLOW` + `fstat` instead of separate `is_symlink`/`read_bytes`), and reject/document `-0` JSON normalization.

### Finding 4 (LOW/DOC): Missing `y1 = 1/5` Normalization in `REPORT.md:37` & Witness Unit Labels
- **Locations:** `REPORT.md:37, 50, 66`; `biomimetic_historical_mechanics_audit.py:1447`
- **Details:** `REPORT.md:37` states Bélanger dissipation $\Delta E(4) = 27/80$, $\Delta E(2) = 1/40$, and $k = 1/2 \implies -1/80$ without specifying the prerequisite upstream depth `y_1 = 1/5` (`y_1 = 1` gives `1/8`, not `1/40`), and describes $\Delta E \propto (k-1)^3/k$ as "cubic in $k-1$". Also clarify U2 `"power"` / U3 `"E_diss = 96/1"` as dimensionless model units, and note `build_grounded_laplacian_q` (`:1447`) yields ungrounded Laplacian inertia `(12, 0, 1)`.
