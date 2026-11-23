## R2 Update — Closing `NaN`-Clamping & Zone-B Canonical Certificate Bypasses

Added a fast-forward R2 commit (`58910605`, on top of `d165a3f0`) closing the remaining `NaN`-swallowing and Zone-B certificate-verification exposures on `verify.py` while keeping all R1 `-O`-safe `require()` guards and `tests/test_verify_O_safety.py` intact and passing:

1. **Finite Input/Output & `NaN`-Safe Clamp Guards (`verify.py`):**
   - Added `strict_finite()` (rejecting `NaN`, `Inf`, `bool`, non-numbers, and out-of-domain physical bounds) and `strict_finite_min()` (replacing built-in `min(0.0040, 0.0026 * vel_factor)` so `NaN` is never silently clamped to `0.0040 m`).
   - Closes the live `-O` bypass where `evaluate_venturi_collar(0.20, 0.64, 7.0, float("nan"), hybrid_em_coil=True)` previously returned `P_total_harvested_mW = 0.9244 mW` instead of failing closed.
2. **Fail-Closed Canonical-Byte Certificate Verification (`verify.py`):**
   - Replaced `json.loads(CERT_PATH.read_text(...)) != cert` with `render_canonical_cert_bytes()` + `verify_canonical_cert_bytes()` (`hmac.compare_digest` on raw LF UTF-8 bytes after `lstat`, `S_ISREG`, `MAX_CERT_BYTES` cap, and non-symlink checks on both `results/certificate.json` and its parent directory) and symlink/non-regular refusal in `write_canonical_cert_bytes()`.
   - Closes all Zone-B certificate bypasses and raw traceback crashes: `true`/`false`->`1`/`0` coercion, duplicate JSON keys, `int`->`.0` float coercion, CRLF/non-canonical JSON, symlinks, directories, missing/oversized files, 5,000-digit ints, and invalid UTF-8/truncated JSON.
   - Preserves the `CheckFailure` stderr diagnostic (`[FAIL] CheckFailure: ...`) and `(5/5 controls): OK` stdout contract so `tests/test_verify_O_safety.py` passes `4/4` unchanged.
3. **Regression Suite (`tests/test_verify_nan_zoneb.py`):**
   - Pure Python 3 stdlib, zero bare `assert`s, covering 3-mode `-I` parity, idempotent `--write`, all `NaN`/`Inf`/domain/clamp negative controls, all Zone-B certificate attacks, and all physical invariant/control boundaries.

### Verification Receipts
- **3-mode isolated `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `python3 <flags> verify.py`: bit-identical stdout (`sha256: 2acf8256604d4079904dba005dde7e2931fb930cdfa6dc3661c7137fa194062f`).
  - `tests/test_verify_O_safety.py` (`4/4 OK`) + `tests/test_verify_nan_zoneb.py` (`4/4 OK`): `PASS` across all 3 modes.
- **R5 mutation & `BoolOp` isolation (`-I -O -B -W error`):**
  - `aletheia mutate verify.py --max-mutants 0`: **`27/27` (`100.0%`, `survived=0`, `truncated=False`) KILLED**.
  - Exhaustive AST `BoolOp` (`and` <-> `or`) sweep: **`3/3` (`100.0%`) KILLED**.
- **Merge-tree check:** `git merge-tree --write-tree RC=0` against `origin/main` (`d53f85a3`) and open PR `#5` (`3ae1bb15`); strict fast-forward on `#3` (`d165a3f0`).

---

*Automated posting by agentic team with human oversight.*
