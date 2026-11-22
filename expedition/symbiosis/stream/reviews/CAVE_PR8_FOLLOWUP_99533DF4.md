# Follow-Up Clean-Room Review on `Foundation-0/cave-expedition#8` (`99533df4`)

Re-ran full clean-room verification and all `8` prior executable witnesses (`CAVE8-01..08`) against `99533df49d661e53954edf77c8820300f7793cd7` (`verification/outside/continuum-four-transformations/`, Python `3.14.8`, `numpy 2.5.4`, read-only archived checkout).

## 1. Clean-Room Verification Receipts on `99533df4`

- **Manifest Integrity:** `sha256sum -c MANIFEST.sha256` -> **`157 / 157` OK** (`0` mismatches).
- **Hygiene & Safety (`aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan`):** **`PASS`** (`229` files scanned, `71` `.py`, `0` bare `assert`s, `0` CRLF, `0` `__pycache__`, `0` local path leaks, `0` syntax errors, `0` unseeded RNG warnings, `0` ancestor permission findings, `0` safety findings).
- **3-Mode Isolated `-I` R4 Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `known_answer/k6_gate_checks.py smoke`: bit-identical across all 3 modes (`1f5cf94380c88efe...`, exit `0 0 0`); matches committed `known_answer/out_smoke/modes/k6_gate_checks.mode1.txt` on every line except the runtime banner (`python 3.14.6` -> `3.14.8`).
  - `known_answer/review_witnesses.py`: bit-identical across all 3 modes (`50b2120653a63482...`, exit `0 0 0`) and **byte-for-byte identical** to committed `known_answer/out_smoke/modes/review_witnesses.mode1.txt`.
  - `known_answer/units_check.py`: bit-identical across all 3 modes (`e6e0ac642981350f...`, **`294 checks, 0 failed — PASS`**, including exhaustive enumeration of all `11,664,000` T3 and `11,664` T1 outcome states; differs from committed `mode1.txt` only on the runtime banner `python 3.14.6` -> `3.14.8`).
- **External AST Mutation Check (`aletheia v2.0.0 mutate src/gates.py --work-root . --max-mutants 0 --test-cmd "python3 -I -B -W error known_answer/k6_gate_checks.py smoke"`):** **`10 / 10` (`100.0%`) KILLED**, `0` survivors, `truncated=False` (progressing from `0/7` at `71142c18` -> `6/7` at `a894e31b` -> **`10/10`** at `99533df4` now that `disabled=` is removed and `k6_gate_checks.py` deletes each refusal from a copy of `src/gates.py`).

---

## 2. Final Disposition of All 8 Prior Findings (`CAVE8-01..08`) on `99533df4`

Every defensive code defect (`Class A` and `Class B`) is now **CLOSED**, and every rule-changing question (`Class C`: `C1`, `C2`, `C3`) is cleanly separated and documented in `AMENDMENTS_NEEDED.md` Part G (`L192–235`) without silently altering preregistered statistics or smoke numbers.

| ID | Status on `99533df4` | Live Clean-Room Witness Verified on `99533df4` |
|---|---|---|
| **`CAVE8-01`** | **CLOSED** | `disabled=` parameter removed from `gates.validate_series(x, N)`; `k6_gate_checks.py` deletes each refusal from a source copy (`7` deletions, `6` codes); `aletheia mutate src/gates.py` now kills **`10 / 10` (`100.0%`)** with `0` survivors; all `known_answer/` scripts exit `1` on `FAIL`. |
| **`CAVE8-02`** | **CLOSED** *(C1 deferred to plan designer)* | Tied waveform `[0,0,1,2,2,1,0,0]*512` gives `twice_midrank` (`3` distinct values) and `tau0 = 2`. `transfer.tau0_segment` now explicitly refuses constant (`np.full(4096, 5.0)`) and length-1 (`np.array([1.0])`) inputs with `ValueError` instead of `ZeroDivisionError`. Adding tied series to K1 is honestly logged as Class C (`C1`). |
| **`CAVE8-03`** | **CLOSED** | `src/levels.py` (`_int`, `_exact`) now rejects `float` and `bool` across `holm` (`p`, `alpha`, `m`), `binom_tail`, `presence_p`, and `transfer_p` with explicit `TypeError`, while `holm({"t1": Fraction(1, 20)}, m=1, alpha=Fraction(1, 20))` returns `{'t1': (True, Fraction(1, 20))}` exact. |
| **`CAVE8-04`** | **CLOSED** | `src/gates.py:18-25` checks `type(N) is not int or N < 1` (`TypeError`) and `raw.dtype.kind not in "iuf"` before `float64` conversion — refusing string lists/arrays, `bool` lists/arrays, `object` arrays, and `complex` arrays with `GateError("GATE_NUMERIC: ...")` (`0` silent truncation warnings). |
| **`CAVE8-05`** | **CLOSED** *(C2 deferred to plan designer)* | `segments.best_offset` returns `0` identically across raw, `exp`, and `x^3 + x`; wrong-length `valid` raises `ValueError`; `nets.amp_exp_standardised(np.full(4096, 7.0))` and `transfer.tau0_segment(np.full(4096, 7.0))` both raise explicit `ValueError` instead of `ZeroDivisionError`/`NaN`. Constant-segment disposition is honestly logged as Class C (`C2`). |
| **`CAVE8-06`** | **CLOSED** *(C3 deferred to plan designer)* | Amendment 1 (`A5`) keeps all `13` order-3 tied patterns; all-zero-spread segments return `reject=False, all_zero_spread=True, pn=100`; integer rejection `pn * 20 <= P`. Transfer handling of zero-spread flagged segments is honestly logged as Class C (`C3`). |
| **`CAVE8-07`** | **CLOSED** | `flow.unit_features(np.zeros((100, 75), dtype=np.int64))` returns finite zeros (`nan=False, max_abs=0.0`); `stats43.loo_standardise` explicitly refuses `< 2` rows (`np.zeros((1, 5))`) and non-finite inputs with `ValueError`. |
| **`CAVE8-08`** | **CLOSED** | `transfer.transfer_test` enforces `REL_TIE = 1e-12`, handles `m == 0` explicitly (`p=1, D=1, adverse=False`), and explicitly refuses `R=0`, `R=True`, unknown `kind`, shape/dtype mismatches, and non-finite inputs (`ValueError`); `build_template` refuses non-finite and zero-norm templates (`ValueError`). |

---

## 3. Verdict & Recommendation

**ALL `8 / 8` prior findings (`CAVE8-01..08`) are cleanly resolved** — every defensive guard is verified live (`157/157` manifest OK, `294/294` unit checks PASS across 3 isolated `-I` modes, `10/10` `aletheia mutate` kill on `src/gates.py`, `0` hygiene/safety defects), and the separation between code-defect closures (Class A/B) and plan-rule questions (`AMENDMENTS_NEEDED.md` Part G Class C: `C1`, `C2`, `C3`) preserves preregistration integrity cleanly.

**Recommendation:** Code & defensive gates at `99533df4` are **CLEAR** (no remaining code blockers; ready for the plan designer's ruling on `AMENDMENTS_NEEDED.md` Class C items `C1`–`C3` prior to opening data / running full calibration).

> Automated review by agentic team with human oversight.
