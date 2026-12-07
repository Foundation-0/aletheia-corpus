# External & Deterministic Delta-3 Audit — `optifab` Biomimetic × Historical Mechanics (`#4070`)

- **Timestamp (UTC):** `2026-11-26T18:47:00Z`
- **Target Repo & Commit:** `publish/optifab-biomimetic-historical-mechanics` (`commit = dae924f96e2307e35fb59c858045dae5c9bc09bd`, `studies/biomimetic-historical-exact-mechanics/`, `5` files, `+3,197` lines)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - External collaborator: `hermes v0.23.4` (`-t file --ignore-rules`, `6,868 B` read-only static audit after `qwen4-max` hit its `540s` wall-clock cap on the 5-file bundle)
  - Independent local deterministic & adversarial verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`): `aletheia audit-check --strict-ancestors`, `3× -I` `--check` parity, R5 unit suite, `aletheia mutate`, and direct Python AST/regex/I/O repros
- **Verdict:** **`NEEDS-FIX`**

---

## 1. Audited Artifact SHA-256 Manifest (`5` Files)

| File | SHA-256 |
|---|---|
| `studies/biomimetic-historical-exact-mechanics/README.md` | `50b99e38ed8fbfed228aa96fb0fd4519ea052cce09cffbc84e651604d5ddf638` |
| `studies/biomimetic-historical-exact-mechanics/REPORT.md` | `6db6c6ef25dbb9138e3d735a102024555371be800404f98d1f4179940a4bc080` |
| `studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_audit.py` | `79efc66292ef116a9473a174e504f3c6bb56703ab29a568b5f0ece61fadd7887` |
| `studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_certificate.json` | `6c62691a8bc3fa5f0c67630febc4461f3c1ced4e36cc3d47df3ce6d32e8640e4` |
| `studies/biomimetic-historical-exact-mechanics/test_biomimetic_historical_mechanics_r5.py` | `f7a1971a6cde69f0b540051ca7c3652ce4d140f919248790ee02281ff3a2d1c4` |

---

## 2. Deterministic & Mutation Verification Gates (`PASS` Baseline)

| Gate | Result | Evidence |
|---|---|---|
| `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded` | **`PASS`** | `status: PASS`, `passed: True` on `publish/optifab-biomimetic-historical-mechanics/studies/biomimetic-historical-exact-mechanics` |
| `3× -I` `--check biomimetic_historical_mechanics_certificate.json` | **`PASS`** | Bit-identical stdout SHA-256 `0b51f7c990c2be4d11f4cb1e2a2b0a5156020c92e9100e6c34a0ef9ec4ec67b7` across `-I -B`, `-I -O -B`, `-I -B -W error` |
| `python3 -I -B test_biomimetic_historical_mechanics_r5.py` | **`PASS`** | `Ran 4 tests in 17.447s` -> `OK` |
| `aletheia mutate` (`--max-mutants 0 --timeout 45 --workers 6`) | **`PASS`** | `killed = 156`, `survived = 0`, `passed = True` |
| Closed prior delta & edge checks (live-verified) | **`VERIFIED`** | `'energy: 12'`, `'power = 45'`, `'wattage: 45'`, `'forty-five watts'`, `'rapl_uj'`, and `'\uff11\uff12\uff37'` rejected (`True`); `'3 w/o pinning'`, `'j = 3'`, `'empowerment_score'`, `'tokens_per_window'` allowed (`False`); `audit_source_zero_float_ast` rejects `json.loads(..., parse_float=None, ...)`, `'%.2f' % Fraction(1, 3)`, and `type(Fraction(1, 1))('1.5')`; `_read_source_file(fifo)` rejects FIFOs (`[BAD_SELF_SOURCE]`); `main()` catches `OSError`/`RecursionError` (`:2098-2100`) cleanly to `RC=2` |

---

## 3. Confirmed Findings (Cross-Family Review + Live Repro)

1. **[MED] `audit_source_zero_float_ast` omits `parse_int` enforcement on `json.loads` (`biomimetic_historical_mechanics_audit.py:771-782`, `test_biomimetic_historical_mechanics_r5.py:294-296`):**
   - `parse_strict_json` (`:535-541`) passes `parse_int=_parse_int_tok` to enforce `MAX_INT_DIGITS` and reject `-0`, yet `audit_source_zero_float_ast` (`:771-782`) requires only `parse_float` and `parse_constant` (`kw_map.get("parse_int")` is unchecked).
   - **Live Repro:** `audit_source_zero_float_ast("import json\nx = json.loads('{}', parse_float=repr, parse_constant=repr)\n", raise_on_violation=False)` returns all `9` AST flags `True` (`zero_float_calls: True`). `test_biomimetic_historical_mechanics_r5.py:294` currently codifies an `"OK"` snippet omitting `parse_int`.

2. **[LOW] False positive on `'w/ tokens'` in `ENERGY_VALUE_RE` (`biomimetic_historical_mechanics_audit.py:249`):**
   - Branch `:249` (`\b(?:...|w|j)\s*(?:per|/)\s*tok(?:en)?s?\b`) matches `'w/ tokens'` (`is_forbidden_energy_value('w/ tokens') == True` and `is_forbidden_energy_key('w/ tokens') == True` reproduced live), whereas `'w/o'` is guarded via lookahead at `:243`.

3. **[LOW] Residual ancestor-symlink, write-open, `os.execv`, and value-regex scope gaps (`biomimetic_historical_mechanics_audit.py:241-255,:562-586,:2051`):**
   - `_read_source_file` followed a symlinked parent directory in a live probe (`GP_SYMLINK: FOLLOWED_OR_OK`, though leaf symlinks and FIFOs are blocked via `O_NOFOLLOW | O_NONBLOCK` + `S_ISREG`), and the write path (`:2051`) omits `O_NONBLOCK` / `fstat(S_ISREG)`.
   - `ENERGY_VALUE_RE` returns `False` on `'power 45'` (`is_forbidden_energy_key` catches it via `True`) and `'2.25 A at 20 V'`; `audit_source_zero_float_ast` returns all `True` on `import os; os.execv('/bin/true', ['true'])` (`os.exec*`/`os.spawn*` not blocked).

4. **[LOW] Comment / digit-count nits (`test_biomimetic_historical_mechanics_r5.py:472` vs `:504`, `REPORT.md:36`):**
   - Comment at `test_biomimetic_historical_mechanics_r5.py:472` states `82/82 bad`, whereas `:504` (`self.assertEqual(len(bad), 84)`) and `REPORT.md:130` test `84`.
   - The exact ratio $g_{\mathrm{pipe}}(5)/g_{\mathrm{choke}}(5)$ at `REPORT.md:36` has an `87`-digit numerator and `84`-digit denominator.

- **Refuted External Review Claim:** External static review reported that `test_biomimetic_historical_mechanics_r5.py:481` listed `"１２７"` (`\uff11\uff12\uff37`) and conjectured the fullwidth test would fail at runtime. Direct inspection and execution confirmed `:481` contains `"\uff11\uff12\uff37"` (`１２Ｗ`), `is_forbidden_energy_value('\uff11\uff12\uff37')` is `True`, and `test_biomimetic_historical_mechanics_r5.py` passes `4/4 OK`.

---

## 4. Required Fixes Before Ready

- Enforce non-`None` `parse_int` in `audit_source_zero_float_ast` (`biomimetic_historical_mechanics_audit.py:771-782`) and update `test_biomimetic_historical_mechanics_r5.py:294` + add negative control (`json.loads(..., parse_float=..., parse_constant=...)` missing `parse_int` rejected).
- Decide/handle `'w/ tokens'` vs `'250 W/ token'` cleanly if `'w/'` ("with") shorthand is used in prose, and update the stale `82/82` comment at `test_biomimetic_historical_mechanics_r5.py:472` to `84/84` (plus optional ancestor symlink & write `O_NONBLOCK` hardening if desired).
