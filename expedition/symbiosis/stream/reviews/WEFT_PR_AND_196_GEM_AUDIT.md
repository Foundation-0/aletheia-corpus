# Audit & Review Drafts — `Moissanite-Labs/weft` (`#196` Live-on-`main` Check + Open Draft PRs `#217`, `#219`, `#221`, `#224`, `#225`)

- **Repository:** `Moissanite-Labs/weft` (`main @ c08b9695d9930f637b8a6fdc00af5809fb883995`)
- **Scope:**
  1. Read-only check of whether any fail-open bugs from closed-unmerged `#196 @ d041178484d1` remain live on `main @ c08b9695`.
  2. Read-only audit of all `5` open unreviewed Draft PRs (`#217`, `#219`, `#221`, `#224`, `#225`, all by `@abu-aska`, `0` prior reviews).
- **CI Context Note (applies to `main` and all 5 PRs):** All 5 Draft PRs are `12/13` CI green; the sole failing check (`siliconcordat-bundle`) is a **pre-existing `main`-branch pin error** (`error: pinned weft commit d5e74da0eedcbb2292ceded5fd30c8c0ae5fc5e8 is not in HEAD's history`, reproduced on `main` run `44222951281`), unrelated to these PRs.

---

## Part 1 — Closed-Unmerged `#196 @ d041178484d1` Live-on-`main` Audit

`weft#196` (*Audit: the abios-ir v0.1 prototype*, `@ahrazzle`, closed unmerged, `2` files `+261/-0`) documented `3` concrete fail-open bugs in `docs/design-notes/prototypes/2026-11-14-abios-ir-v0.py` (`kernel_check_step`) — (1) `NaN` `new_metric` bypassing `>`, (2) negative `w_dist = -5.0` bypassing upper bound, (3) `NaN` `cost` poisoning `budget` to `NaN` so subsequent steps fail open — plus `2` unchecked honesty-tag fabrication bugs (`measured`/`derived`).

### What is NOT live on `main @ c08b9695`
- `abios-ir-v0.py` / `kernel_check_step` was **never merged** (`0` hits for `abios`, `kernel_check_step`, `w_dist`, `new_metric`, `honesty` on `main`).
- Core C2 Python (`weft/runtime/invariants/invariants.py`), C2 C11 (`weft/runtime/invariants/weft_invariants.h`), and C1 Plasm gates (`weft/runtime/plasm/{assay_gate,synaptic_flow,plasm}.py`) all **fail closed** on `NaN`/`Inf` weights, `NaN`/`Inf`/non-positive `cost` or `budget`, negative/`NaN` `r_invariant`, `NaN`/negative `tension`, and `NaN` Fisher/watermark metrics.

### What IS STILL LIVE on `main @ c08b9695` (3 concrete catches)

1. **LIVE `#196` Bug-3 Variant — Browser C2 negative-cost budget minting (`site/assets/js/invariant-gate.js:23`):**
   - `if (b <= 0 || c <= 0 || r < 0) return reject(Infinity, b - c, "non_positive_budget_or_cost");`
   - Passing `budget = 10.0, cost = -5.0` returns `{ accepted: false, remainingBudget: 15.0 }`, minting `+5.0` budget for any stateful caller writing `budget = res.remainingBudget`. (Already tracked by `#168` and explicitly deferred in `weft/runtime/aywa/test_invariant_gate.mjs:15-24`.)
2. **LIVE `#196` Bug-3 Variant — Python & JS C2 `NaN`-budget poisoning + hidden C11 divergence (`weft/runtime/invariants/invariants.py:118-119`, `site/assets/js/invariant-gate.js:20-21`, `test_invariants_c.c:373`):**
   - When `current_budget = 10.0` is finite and valid, passing non-finite `step_cost` (`NaN`/`Inf`) or `r_invariant` (`NaN`/`Inf`) causes `verify_weight_update_safety_ex` to return **`remaining_budget = float("nan")`** (and JS returns `NaN`).
   - This **directly contradicts**:
     - `invariants.py:107-109` docstring (*"on rejection due to weight safety, non-finite values, or a non-positive step_cost, the caller's budget is not consumed (`remaining_budget == current_budget`)"*),
     - `weft/runtime/invariants/weft_invariants.h:124-127` (C11 leaves `*metabolic_budget == 10.0f` untouched), and
     - `verify_weight_update_safety` (`invariants.py:212-218`, which preserves `remaining_budget == 10.0`).
   - **Why CI never noticed:** `weft/runtime/invariants/test_invariants_c.c:373` guards `if (!isnan(expected_rem))` before asserting `mut_budget`, so any vector declaring `"expected_remaining_budget": "NaN"` silently skips verifying C11's `remaining_budget`! (See PR `#224` below, which freezes this exact discrepancy into `vectors.json`.)
   - Unlike `#196`, a poisoned `NaN` budget still fails closed on subsequent `verify_weight_update_safety_ex` calls (permanent DoS rather than fail-open), so it is a **state-poisoning & cross-port contract bug**, not a fail-open bypass.
3. **Minor live `main` note (`weft/runtime/plasm/plasm.py:315-319`):**
   - `adapt_mutation_sigma(sigma, tension)` uses bare `if tension > target_max:` / `if tension < target_min:`. On `NaN` `tension`, both branches are `False` and `sigma` is returned unchanged; on negative `tension`, it increases `sigma` (`* 1.10`), relying on callers invoking `verify_tension_bound` first.

*(Also confirmed live on `main` and fixed by open Draft PRs: `#215`/`#217` C11 `uint64` royalty overflow above `0.0123 ETH`, `#218`/`#219` `w3ft.org` prefix check, and `#220`/`#221` raw `OverflowError` on locked values `> float32 max`.)*

---

## Part 2 — Per-PR Audit Matrix (Open Unreviewed Draft PRs)

| PR | Head SHA | Diff | Offline Tests | `aletheia v2.0.0 audit-check` | Recommendation |
|---|---|---|---|---|---|
| `#217` | `af4eb91cf7b4` | `8` files, `+44/-7` | Py+C11 `5/5` (`2` torch skip), JS `11/11` | **`PASS`** (`0` leaks, `0` findings) | **Ready to APPROVE** once undrafted |
| `#219` | `513510afed2a` | `3` files, `+116/-1` | Py `5/5` | `FAIL` (`1` bare `assert` in test helper L20; `0` leaks) | **Comment — harden `weft_href_ok`** (live backslash/userinfo bypass!) |
| `#221` | `6fe7cbb63d99` | `6` files, `+39/-8` | Py+C11 `5/5` (`3` torch skip), JS `11/11` | **`PASS`** (`0` leaks, `0` findings) | **Ready to APPROVE** once undrafted |
| `#224` | `9579659c5807` | `6` files, `+190/-8` | Py+C11 `5/5` (`3` torch skip), JS `19/19` | **`PASS`** (`0` leaks, `0` findings) | **Comment — resolve `NaN` vs `10.0` `remaining_budget` contract** |
| `#225` | `9b45f4561e03` | `11` files, `+3,033/-9` | Py+C11 `11/11` (`3` torch skip), `--check PASS`, JS `19/19` | **`PASS`** (`0` leaks, `0` findings) | **Comment — stacked on `#224` + 3 small harness polish items** |

**Merge-Order & Conflict Note:** `#217`, `#221`, `#224`, and `#225` all edit the same vector-count lines in `docs/interfaces/I3-invariant-gate.md`, `docs/program/decomposition.md`, `papers/01-models-as-cells/results.json`, `papers/01-models-as-cells/results-mps-m1.json`, and append to `weft/runtime/invariants/vectors.json`. Merge `#217` and `#221` first, then rebase `#224` (after settling the `remaining_budget` contract) and `#225` (regenerating `eval_results.json` so it covers `#221`'s new locked vector as well).

---

## Part 3 — Ready-to-Post Draft Comments (Do NOT post until cleared)

### 1. Draft Review Comment for `Moissanite-Labs/weft#217` (Ready to Approve once undrafted)

Verified locally at `af4eb91cf7b4`:

- Confirmed the overflow on `main`: at `12,297,829,382,473,035 wei` (`1500 bps`), `(gross_wei * upstream_bps) / 10000ULL` wraps to `0` (exact: `1,844,674,407,370,955`), and at `1 ETH` (`10^18 wei`) it wraps to `581,373,002,952,631` (exact: `150,000,000,000,000,000`).
- Checked `(gross_wei / 10000ULL) * bps + ((gross_wei % 10000ULL) * bps) / 10000ULL` with `bps = min(upstream_bps, 10000ULL)` across boundary cases up to `UINT64_MAX` (`18,446,744,073,709,551,615`): algebraically exact and free of any intermediate `uint64_t` overflow.
- C11 conformance binary + Python `test_invariants.py` (`5/5`, torch tests skipped) + browser `test_invariant_gate.mjs` (`11/11`) all pass.
- Nice explicit documentation of the C11 clamp vs Python `ValueError` difference for `upstream_bps > 10000` in both `weft_invariants.h` and `I3-invariant-gate.md`.

Non-blocking suggestion: optionally include a `UINT64_MAX` vector (`gross_wei = 18446744073709551615`, `upstream_bps = 1500`) alongside `large_gross_one_eth` to lock in the upper boundary permanently. Ready to approve once out of draft!

---

### 2. Draft Review Comment for `Moissanite-Labs/weft#219` (`COMMENT` / Harden before undrafting)

Good fix for the prefix-bypass (`https://w3ft.org.evil.com/x`), and `test_verify_siliconcordat_bundle.py` (`5/5`) passes locally at `513510afed2a`. Three concrete edge cases in `weft_href_ok` (`scripts/verify_siliconcordat_bundle.py:144-145`) worth closing before marking ready:

1. **Backslash + userinfo authority confusion (browser bypass):**
   - `weft_href_ok("https://evil.com\\@w3ft.org/x")` currently returns **`True`** (and `https://user:pass@w3ft.org/x` also returns **`True`**).
   - Python's `urllib.parse.urlparse` treats `evil.com\` as userinfo and reports `hostname == "w3ft.org"`, whereas WHATWG browsers normalize `\` to `/` in `https://` URLs and navigate to **`https://evil.com/@w3ft.org/x`** (`evil.com`).
2. **Malformed port / bracketed host handling:**
   - `weft_href_ok("https://[w3ft.org]/x")` raises an unhandled `ValueError` instead of returning `False`.
   - `weft_href_ok("https://w3ft.org:abc/x")` and `weft_href_ok("https://w3ft.org:99999/x")` currently return `True` because `parsed.port` is never validated.

A tight, fail-closed `weft_href_ok`:
```python
def weft_href_ok(href: str) -> bool:
    if "\\" in href:
        return False
    try:
        parsed = urlparse(href)
        port = parsed.port
    except ValueError:
        return False
    return (
        parsed.scheme == "https"
        and parsed.hostname == "w3ft.org"
        and parsed.username is None
        and parsed.password is None
        and port in (None, 443)
    )
```
3. **Tiny test nit:** `scripts/test_verify_siliconcordat_bundle.py:20` uses bare `assert spec and spec.loader` (stripped under `python3 -O`); raising `RuntimeError` keeps the helper safe under `-O`.

---

### 3. Draft Review Comment for `Moissanite-Labs/weft#221` (Ready to Approve once undrafted)

Verified locally at `6fe7cbb63d99`:

- Confirmed the bug on `main`: `verify_weight_update_safety_ex([1e39, 0.0], [1e39, 0.5], 1.0, 10.0, 1.0, [1, 0])` raises an unhandled `OverflowError: float too large to pack with f format` in `_f32_bits` (`invariants.py:54`).
- On `#221`, both `+1e39` and `-1e39` on a locked weight cleanly return `(False, inf, 10.0, 'non_finite_weights')` without throwing, matching C11 (`(float)1e39 == INFINITY` -> refused).
- Python + C11 conformance tests (`5/5`, torch tests skipped) and browser `test_invariant_gate.mjs` (`11/11`) all pass.

Ready to approve once out of draft! (Note: remember to coordinate vector-count lines with `#217`, `#224`, `#225` on merge.)

---

### 4. Draft Review Comment for `Moissanite-Labs/weft#224` (`COMMENT` — `remaining_budget` contract discrepancy)

Great adversarial coverage for non-finite `cost`, `budget`, `radius`, and `baseline` — verified locally at `9579659c5807` (`5/5` Python+C11 tests, `19/19` Node browser tests).

One important cross-port contract snag surfaced while auditing these 8 new vectors:

- For the 4 vectors where **`budget` is finite (`10.0`)** but `cost` or `r_invariant` is non-finite (`reject_nan_cost`, `reject_inf_cost`, `reject_nan_radius`, `reject_inf_radius`), `vectors.json` encodes **`"expected_remaining_budget": "NaN"`**.
- That matches `invariants.py:118-119` and `site/assets/js/invariant-gate.js:20-21`, **but conflicts with**:
  1. `invariants.py:107-109` docstring (*"on rejection due to weight safety, non-finite values, or a non-positive step_cost, the caller's budget is not consumed (`remaining_budget == current_budget`)"*),
  2. `weft/runtime/invariants/weft_invariants.h:124-127` — C11 leaves `*metabolic_budget` **untouched at `10.0f`**, NOT `NaN`, and
  3. `verify_weight_update_safety` (`invariants.py:212-218`), which returns `remaining_budget = 10.0`.
- `test_invariants_c.c:373` currently skips checking `mut_budget` whenever `isnan(expected_rem)` (`if (!isnan(expected_rem))`), which masks this Python/JS vs C11 divergence!

**Suggested resolution before freezing these vectors:** preserve `b_val` (leaving a finite caller budget `10.0` unpoisoned, returning `NaN` only when `budget` itself is non-finite) in `invariants.py:119` and `site/assets/js/invariant-gate.js:21`, and set `"expected_remaining_budget": 10.0` on those 4 vectors so Python, C11, JS, and the docstring all agree 1-to-1! (Alternatively, if `NaN` is intentional for non-finite parameters, update the `invariants.py` docstring and `I3-invariant-gate.md` to document the C11-vs-Python/JS difference explicitly.)

---

### 5. Draft Review Comment for `Moissanite-Labs/weft#225` (`COMMENT` — stacked on `#224` + small polish)

Nice reproducible zero-dependency evaluation harness (`207` grid runs + `12` adaptive sequence runs). Verified locally at `9b45f4561e03`:

- `python3 -m unittest discover -s weft/runtime/invariants -p 'test_*.py'`: `11/11` passing (`3` torch skipped).
- `python3 weft/runtime/invariants/eval_harness.py --check`: `{"status": "PASS", "differences": 0}`.
- `node --test weft/runtime/aywa/test_invariant_gate.mjs`: `19/19` passing.

Note that this branch is stacked on `#224` (`9579659c`), so once `#224` (and `#221`) settle, `eval_results.json` will want a quick refresh. Four small polish items while still in draft:

1. `eval_harness.py:61-62` (`encode`): `return "NaN" if math.isnan(value) else "Inf"` drops the sign on `-Inf`; `"-Inf" if value < 0 else "Inf"` keeps negative infinity distinct.
2. `eval_harness.py:206-210` (`compare`): `math.isclose(..., rel_tol=1e-4)` runs on `int` values as well as `float` (fine for counts `< 10,000`, but checking `if isinstance(a, int) and isinstance(b, int): return [] if a == b else [...]` guarantees exact integer comparison for `summary` counts and `step`).
3. `test_eval_harness.py:80-86` (`test_check_fails_on_perturbed_table`): `NamedTemporaryFile(..., delete=False)` leaves a temp JSON file behind in `/tmp` on every test run; `tempfile.TemporaryDirectory()` (or `self.addCleanup(Path(perturbed).unlink, missing_ok=True)`) cleans it up automatically.
4. Minor coverage note: `run_sequence()` (`12` steps, `start_budget=10.0`, `cost=1.0`) hits `10` accepts and `2` distance rejects, ending at `remaining_budget = 0.0`, so `insufficient_metabolic_budget` is not exercised in the adaptive sequence (bumping `SEQ_STEPS` to `13` would cover budget exhaustion in-sequence too).
