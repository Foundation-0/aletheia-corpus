# REVIEW-OPTIFAB-V04-P0-CLAUDE — Cross-Family Architectural, Mathematical & Security Review of `aska-physical/optifab` v0.4 Phase P0 + `L0`

- **Review ID:** `REVIEW-OPTIFAB-V04-P0-CLAUDE`
- **Timestamp:** `2026-11-25T10:38Z`
- **Reviewer Provenance:** Anthropic **Claude Code** (`claude 2.1.332`, `--strict-mcp-config --add-dir /tmp --tools Read,Grep,Glob,Bash --disallowedTools Edit,Write,NotebookEdit --permission-mode dontAsk --effort high`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- **Repository & Target Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/optifab-v04-p0-q-core/` — branch `feat/v04-p0-golden-and-q-core` @ `13bca8765145e8018bd2c987003c1c9abd07a94f` vs `origin/main` (`012f8bbf`, `11 additive files, +1985/-0`, `0` edits to existing files)
- **Post-Review Repo Hygiene:** `git status --porcelain` verified empty (`HEAD 13bca8765145e8018bd2c987003c1c9abd07a94f` untouched; `0` `/tmp` scratch created)
- **Verdict:** **`REQUEST_CHANGES`** — **1 real live-reproduced blocking defect (`B1`):** `_require(cond, code, f"... {self.lo}, {self.hi}")` at `optifab/q/interval.py:30-32,112,198,220,295,321,330` eagerly formats `Fraction` endpoints on EVERY `QI` construction (even when `cond` is `True`), causing an uncaught `ValueError: Exceeds the limit (4300 digits) for integer string conversion` on valid inputs well inside the 800-digit `q_from_str` cap (reproduced live on `ln_q(10^300)`!) and adding O(N²) decimal-conversion overhead on every interval op. Also identified strong non-blocking improvements (`N1` relative rounding for `exp_q(x <= -67)` where `lo` currently collapses to `0`, `N2` upper cost caps, `N3` pre-expansion `canon.py` caps, `N4` code-point vs UTF-16 sort pin, `N6` `profile_digest` prefix guard, `N7` `permute_symmetric` `QError` coercion). All mathematical derivations (`QI`, `PI_QI`, `sqrt_q`, `_exp_small_nonneg`, `_ln_reduced`, `ldlt_exact`, `verify_ldlt_admit`, `verify_refuse_witness`, `signed_laplacian`, `Farkas`, `canon` escaping) verified sound by source inspection.

---

## Independent Verbatim Reviewer Output

# Review: optifab v0.4 Phase P0 + L0 Pure-Q Core @ `13bca876` (vs `origin/main` @ `012f8bbf`)

## Verdict: **REQUEST_CHANGES**

There is one blocking defect, reproduced live. Building a `QI` eagerly formats both endpoints into an error string. When an endpoint has more than 4,300 digits, this raises an uncaught `ValueError`. That breaks the fail-closed `QError` contract, and `ln_q` reaches it on inputs well inside the parser's 800-digit cap. Everything else verified holds, though the adversarial probe stopped on this bug before reaching sections (b)–(e). Those sections are covered by source inspection only, not live receipts.

---

## 1. Live receipts

| Check | Result |
|---|---|
| `git diff origin/main..HEAD -- verify.py formal data results docs` | **0 lines** ✅ |
| Diff shape | 11 files, all `A`, **+1985 / −0** ✅ (strictly additive) |
| `python3 -I -B tests/test_optifab_v04_p0_q_core.py` | `Ran 10 tests … OK` ✅ |
| `… -I -O -B` / `… -I -B -W error` | `OK` / `OK` ✅ |
| `python3 -B tools/render_map.py` + `git diff --exit-code -- docs results data formal verify.py` | rc=0, diff rc=0 ✅ |
| `python3 -B -m unittest tests/test_nan_and_zoneb_hardening.py` | `OK` ✅ (`[PASS] optifab v0.3.3: 30/30 controls …`) |
| `python3 -B verify.py` | ⚠️ **NOT VERIFIED** under system `python3` (`ModuleNotFoundError: sympy` at `verify.py:32`; `verify.py` is byte-identical to main). |
| Interpreter | Python 3.14.8 only (no `python3.10` on PATH). |
| `git status --porcelain` (checked twice, end of each run) | **empty** ✅. HEAD still `13bca876…`. |
| `/tmp` scratch | None created; probes ran from stdin heredocs. |

**Probe receipts (Python 3.14.8, 130-digit `decimal` oracle):**
- Every `exp_q` soundness check passed (0 FAIL) for x ∈ {±1e-30, ±1/2, ±1, 2, ±7/3, ±10, −60, −66, −67, ±100, ±500, 499.999, 1/3, −1/7, 1+1e-20, 123456789/987654321}.
- The `terms=4, prec_bits=16` variants also passed.
- Every range and type rejection returned the expected `QError` code.
- `NOTE exp_q lo collapses to 0 … for x in ['-67', '-100', '-500']`
- `INFO exp max rel width (lo>0 cases) 1.000e+00`
- `qi_ln(exp_q(F(-100)))` fails closed with `DOMAIN_ERROR`.
- `ln_q` was sound for 2, 1/2, 3, 1/3. On the next input, the first one with ≈300-digit terms (x = 10³⁰⁰), it crashed:
  ```
  interval.py:310 ln_q → interval.py:286 _ln_reduced → QI(...) → interval.py:112 __post_init__
  ValueError: Exceeds the limit (4300 digits) for integer string conversion
  ```

---

## 2. Blocking finding

### B1: Eager f-string messages turn every large `QI` into an uncaught `ValueError`
`optifab/q/interval.py:30-32` (`_require`), `:112`, and also `:198`, `:220`, `:295`, `:321`, `:330`.

`_require(cond, code, f"... {self.lo}, {self.hi}")` builds the message string before it tests `cond`. As a result:

1. **Contract break (observed).** Any `QI` whose endpoint has more than 4,300 decimal digits raises a raw `ValueError`, not `QError`. The trigger here is a *valid* interval: in `_ln_reduced`, `u^49` for a ~300-digit `u` makes `partial` exceed 4,300 digits. Since `q_from_str` admits 800-digit rationals (`MAX_Q_STR_DIGITS`, `:16`), capped and legal input can crash `ln_q`, `qi_ln` and `qi_pow`. By the same arithmetic, `exp_q` should hit it for x with a denominator above ~175 digits (24 Taylor terms); that case was not probed.
2. **Performance / DoS.** Every `QI` construction, including those inside `__mul__`, `outward_round` and the squaring loop, pays for two big-int-to-decimal conversions, which cost roughly quadratic time. If the host sets `sys.set_int_max_str_digits(0)`, the crash becomes an unbounded CPU sink. The test suite itself sets that at `tests/test_optifab_v04_p0_q_core.py:169`.
3. **Exposure in other inputs.** `ln_q(x)` at `:295` and `sqrt_q(x)` at `:198` format `x` itself, so a large `x` built by a caller crashes before any computation starts.

**Fix:** format the message only when the check fails, e.g. `if not ...: raise QError(code, msg)`, or pass a lazy message callable. On failure, print `bit_length()` or a truncated `q_to_str`, not the full value. Add a regression test that runs `ln_q` and `exp_q` on 800-digit `q_from_str` input under the default int-string limit.

---

## 3. Non-blocking findings (fix before L1 consumes L0)

**N1 (major): `exp_q` loses relative precision for negative x.** `interval.py:249`
Computing `QI(1/pos.hi, 1/pos.lo).outward_round(prec_bits)` rounds to an *absolute* grid of 2⁻⁹⁶. Observed effects: relative width reaches 1.0 near x≈−66, and `lo == 0` for x ≤ −67. The result stays sound, but `qi_pow` and `qi_ln(exp(·))` become useless there: they return `[0, ε]`, and the ln round-trip fails with `DOMAIN_ERROR`. Fix by rounding to `prec_bits` significant bits, i.e. scale by the value's binary exponent.

**N2: No upper caps on cost knobs.** `terms` (`:242`, `:293`), `prec_bits`, and `sqrt_q` `tol` (`:194`) have lower bounds only, so callers can request arbitrarily expensive work. Input size is also unbounded apart from `|x| ≤ 500`. Add ceilings consistent with the canon DoS posture.

**N3: Canon expands containers before checking the cap.** `canon.py:108-111`, `:115-118`, `:39-60`
- Lists push 2·len frames before the node cap trips.
- Dicts type-check and sort every key first.
- `_escape_ascii_string` builds the whole escaped string (up to 12× growth for astral characters) before the byte cap at `:76`.
Pre-check `nodes + len(payload) > MAX_NODES` and `len(text) > MAX_INPUT_BYTES` before expanding.

**N4: Key order is code-point order, not RFC 8785 UTF-16 order.** `canon.py:118`
`sorted(payload.keys())` matches `json.dumps(sort_keys=True)`. It diverges from JCS and from JavaScript's default sort for keys that mix U+E000–U+FFFF with astral characters. The module claims cross-language S98 parity (`:3`), so pin this ordering in the spec and add a mixed-plane golden vector.

**N5: Depth semantics allow 65 bracket levels.** `canon.py:84`, `:104`, `:113`
The cap applies to *value* depth: a non-empty container at depth 64 is rejected, but an empty `[]` at depth 64 is accepted. Pin the exact boundary in cross-language vectors.

**N6: `profile_digest` has no domain separator.** `canon.py:143-151`
`SHA256(profile_id || canon)` has no delimiter. Require `profile_id.startswith(ZONE_CANON_V1_ASCII_PREFIX)` now; delimiter changes can wait for v2 because they would alter the goldens.

**N7: Non-`QError` leaks from `permute_symmetric`.** `linalg.py:270`
`len(order)` on a generator raises `TypeError`, and indexing a `set` after validation does too. Coerce with `tuple(order)` after a `Sequence` check.

**N8: Mixed verifier contracts.**
- `verify_ldlt_admit` and `verify_farkas_*` return `False` on shape mismatch but raise on type errors.
- `verify_refuse_witness` (`linalg.py:161`) accepts `vᵀMv == 0` (correct for "not PD", must not be read as "indefinite").
- `of_ldlt_diag([])` returns `Inertia(0,0,0)`.
- `q_from_str` accepts non-canonical forms like `-0`, `007` and `2/4`.
- `isinstance(…, Fraction)` admits subclasses.

**N9: Hygiene.** `MAX_INT_DIGITS = 78` (`canon.py:24`) is redundant with the int256 bounds. `sha256_hex` accepts `bytearray` while `profile_digest` rejects it.

---

## 4. Mathematical soundness (source-verified)

- **`QI` arithmetic** (`:152-188`): Correct endpoint formulas. Division requires `excludes_zero()`, so `[0,1]` and `[0,0]` are refused.
- **`PI_QI`** (`:191`): 103993/33102 < π < 355/113 (alternating convergents) ✅
- **`sqrt_q`** (`:194-214`): lo² = r²/(qS)² ≤ p/q < (r+1)²/(qS)² ✅; width ≤ tol ✅; self-check at `:213` ✅
- **`_isqrt`**: Newton iteration from above, starting at 2^⌈bits/2⌉ ✅
- **`_exp_small_nonneg`** (`:226-236`): geometric tail bound ✅; y ≤ ½ enforced ✅; outward-rounded squaring ✅
- **`_ln_reduced`** (`:271-287`): for r ∈ [½, 2], |u| ≤ ⅓; tail bound & sign-dependent bracket exact ✅
- **`ldlt_exact` / `verify_ldlt_admit` / `verify_refuse_witness` / `solve_ldlt` / `signed_laplacian` / `legacy_tuple_agree` / `Farkas` / `Canon escaping`**: all mathematically sound ✅

## 5. Python 3.10 / asserts (inspection only)

- No `match`, `except*`, PEP 695 syntax, `Self`, `StrEnum` or `tomllib`; `int | Fraction` safe under `from __future__ import annotations`; zero bare `assert`s.

## 6. Required to flip to APPROVE

1. Fix B1 so messages are formatted only on failure, and add the 800-digit `ln_q`/`exp_q` regression test.
2. Re-run the full adversarial probe for (a) through (e); sections (b) to (e) never executed live.
3. Run `verify.py` in an environment with sympy, and run the suite on a real Python 3.10 interpreter.
4. Strongly recommended in the same PR: N1 (relative rounding for `exp_q`) and N3 (pre-expansion caps).
