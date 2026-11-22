# Independent Non-Author Executable Review: `Moissanite-Labs/warp-drive#40`

- **PR:** `Moissanite-Labs/warp-drive#40` (`OPEN`, `draft=False`, `MERGEABLE`, `isPrivate=False`)
- **Title:** *"Siliquant bridge: schema quantization extension and weft certificate helper"*
- **Author:** `@orda-aska`
- **Branch / Exact Audited Head:** `hackathon/cerebras-siliquant-bridge` @ `c90b39f235ff140bfc16e6929fbc79574a31ef05`
- **Exact Git Tree:** `44e6b86ae80ba972bbf96fd27136a2d55c378461`
- **Base / `origin/main`:** `063aaeeba9638c51c7f3fbb4ea86d5af11a3ee67` (`git merge-tree --write-tree origin/main HEAD` clean, `rc=0`, tree `44e6b86ae80ba972bbf96fd27136a2d55c378461`)
- **Scope Verified (`3` files, `+493/-1`, `GHA_DIFF=0` honoring Issue `#3`):**
  - `schemas/cerebras-candidate.schema.json` (`M`, `+45/-1`, `sha256: c16c9f580317504bbab11688a88cc4d1c7cec4c1c41eb25e36787ac2cc15d217`)
  - `src/warp_modeld/siliquant_bridge.py` (`A`, `+217/-0`, `sha256: 5d31a2a49b440533b0cbafe715c660b32469008a9ef07cbf33dc57c693145084`)
  - `tests/test_siliquant_bridge.py` (`A`, `+231/-0`, `sha256: 066cd5409937d1e93a6f2b284f500156ad6c1793c3b1e0cf83699e068ff1297c`)
- **Recommended GitHub Review Action:** **`REQUEST_CHANGES`**

---

## Steelman Assessment (Why `#40` Is High-Value)

PR `#40` introduces a genuinely high-leverage bridge connecting Siliquant's exact integer codebook-selection certificates (`shape/check_certificate.py`) to `warp-drive`'s Stage 2 division-free `FixedRadixCertificate` gate (`certificate.py:from_weft_dict` + `verify_division_free`). The author's scope disclosure is clear and honest (explicitly noting that the Siliquant checker certifies codebook selection only, not Frobenius/spectral/leakage/safety metrics, and that tests had not yet been run).

We executed the full Stage-2 & Cerebras test suite across `-B`, `-O -B`, and `-B -W error` (all `105` tests pass, and `tests.test_siliquant_bridge` passes `21/21` when pointed at real `siliquant/shape/check_certificate.py`), confirmed `0` bare `assert`s / CRLF / leaks / safety findings, and ran adversarial Zone-B + real-checker probes. That probing live-reproduced **`7` concrete security, type-boundary, binding, and schema/client drift defects (`WD40-01`..`WD40-07`)** that should be closed before merge — along with a clean architectural closure connecting directly to Stage 2 byte-derived norm certification (`siliconcordat/warp#13` & zero-unpack `WHT_8` shell-radius isometry).

---

## Blocking Findings (`7` Live-Reproduced Defects)

### 1. `WD40-01` [HIGH] — `weft_sha256: None` skips digest verification completely (`siliquant_bridge.py:123-132` + `certificate.py:249`)

- **Root cause:** `ingest_weft_certificate` checks only key presence (`if key not in payload:`) and forwards `expected_weft_sha256=payload["weft_sha256"]` to `FixedRadixCertificate.from_weft_dict`. Inside `certificate.py:249`, `if expected_weft_sha256 is not None:` makes digest verification **optional when `None` is passed**.
- **Live reproduction:** Taking a valid payload, mutating `leakage_energy_scaled=0` and `frobenius_sq_scaled=RADIX // 4`, and setting `weft_sha256=None` **passes both `ingest_weft_certificate` and `verify_siliquant_bridge` (`passed=True`)** without any digest check!
- **Minimal fix:** Require `type(payload["weft_sha256"]) is str` (and `SHA256_RE.match(...)`) in `ingest_weft_certificate` before calling `from_weft_dict` — never pass `None` to `expected_weft_sha256`.

### 2. `WD40-02` [HIGH] — `verify_codebook_pick` float & `bool`-as-`int` boundary bypass + `float("inf")` `OverflowError` (`siliquant_bridge.py:163-183`), live-reproduced against real `siliquant/shape/check_certificate.py`

- **Code (`src/warp_modeld/siliquant_bridge.py:179-182`):**
  ```python
  try:
      return int(cert["pick"])
  except (KeyError, TypeError, ValueError) as exc:
      raise CertificateError("codebook receipt has no integer pick") from exc
  ```
- **Live-reproduced bypasses & crash:**
  1. **`bool` `pick` bypasses real `siliquant/shape/check_certificate.py`:** Because `False in [0, 1]` is `True` and `cands[False] == cands[0]` in Python, passing `"pick": False` with a valid real Siliquant receipt **passes and returns `0`**!
  2. **Float receipt metrics bypass real `siliquant/shape/check_certificate.py`:** `verify_codebook_pick` forwards `receipt["certificate"]` directly to `checker.check(cert)` without rejecting floats or booleans first. Because `shape/check_certificate.py` casts candidate fields via `int(...)`, a receipt with float metrics (`size: 32.9`, `codewords: 256.9`, `groups: 1.9`, `count: 32.9`, `sum_sq: 1000.9`, `top_cube/top_ball/top_cross: 10.9`, plus `budget: [2.5, 1.0]` or `budget: None` with `pick: False`) silently truncates every float and **passes returning `0`** against real `siliquant/shape/check_certificate.py`!
  3. **Float/`bool`/`str`/negative `pick` & `OverflowError`:** Under a checker returning `[]`, `int(cert["pick"])` silently truncates `1.9 -> 1`, accepts `True -> 1`, `"0" -> 0`, and `-1 -> -1`, and crashes with an **uncaught `OverflowError: cannot convert float infinity to integer`** on `pick=float("inf")` (not caught by `except (KeyError, TypeError, ValueError)`), directly contradicting `siliquant_bridge.py:3-4` (*"Floats are rejected at every input boundary"*).
- **Minimal fix:** Recursively validate `receipt["certificate"]` before calling `checker.check(cert)` (strict `type(v) is int` on integers, rejecting `float`, `bool`, non-`str` dict keys, lone UTF-16 surrogates, excessive nesting, and oversized integers), and check `type(pick) is int and 0 <= pick < len(candidates)` instead of `int(cert["pick"])`.

### 3. `WD40-03` [HIGH] — `verify_codebook_pick` fails open on `checker.check(cert) -> None` / truthy self-checks and crashes uncaught on non-`str`/non-sliceable `findings` (`siliquant_bridge.py:168-178`)

- **Live-reproduced defects:**
  1. `L168-171` (`if not checker.identities():` / `if not checker.pi_bounds_hold():`) accept any truthy non-boolean value (e.g., `"FAIL"`).
  2. `L172, 177`: if `checker.check(cert)` returns `None` (or `""`/`0`/`False`), `if findings:` is `False`, so `verify_codebook_pick` **fails open and returns `0`**!
  3. `L178`: `"; ".join(findings[:4])` runs **outside** the `try/except` block (`L173-176`); returning `[123]` or `{"err"}` crashes with uncaught `TypeError` (`expected str instance, int found` / `'set' object is not subscriptable`) instead of `CertificateError`.
- **Minimal fix:** Enforce `checker.identities() is True`, `checker.pi_bounds_hold() is True`, and `type(findings) in (list, tuple)` (failing closed on `None` or any other type), and format non-empty findings safely via `"; ".join(str(x) for x in findings[:4])` inside a `CertificateError`.

### 4. `WD40-04` [HIGH] — `verify_siliquant_bridge` discards `pick`, has zero binding between `codebook_receipt` and `payload`, accepts arbitrary `quant_dtype`, and silently skips codebook checks when `codebook_receipt=None` (`siliquant_bridge.py:185-217`)

- **Live-reproduced bypasses:**
  1. `L216` discards `verify_codebook_pick`'s return value (`pick`) without binding the selected candidate (`arm`, `size`, `codewords`) to `payload["quant_dtype"]`, `factor_digest`, `adapter_sha256`, or `base_weights_sha256`.
  2. Against real `siliquant/shape/check_certificate.py`, pairing a receipt whose winning pick is arm **`"X"`** (plain cube, not `E8`) with a **`quant_dtype="siliquant_e8"`** adapter payload **returns `passed=True`**.
  3. `quant_dtype="NOT-A-CODEBOOK"` passes both `generate_fixed_radix_certificate` and `verify_siliquant_bridge` (`passed=True`).
  4. Passing `codebook_receipt=None` with `quant_dtype="siliquant_e8"` — even when `checker_path` is explicitly provided — silently passes (`passed=True`), contradicting `schemas/cerebras-candidate.schema.json:8`.
- **Minimal fix:** Validate `quant_dtype` against the allowed Siliquant quantization formats, bind the verified `pick` candidate's `arm` to `payload["quant_dtype"]` (e.g. `siliquant_e8` -> `E8:*`), return or record the verified pick metadata, and fail closed whenever `checker_path is not None and codebook_receipt is None` (or whenever `quant_dtype` is `siliquant_*` if codebook certification is mandatory).

### 5. `WD40-05` [HIGH] — Unkeyed `weft_sha256` + attacker-selectable `radix_scale_exp2` (`32 -> 48`) relabeling bypass (`siliquant_bridge.py:64-113, 185-217`) & Architectural Closure

- **Live reproduction:** An inflated adapter with `frobenius_sq = 6 * 2**32` violates the `5.0` bound at `radix_scale_exp2=32`, yet relabeling the exact same integer metrics to `radix_scale_exp2=48` and recomputing unkeyed `weft_sha256` divides every implied metric by $2^{16}$ (`6.0 -> 6/65536`) and **passes `verify_siliquant_bridge` (`passed=True`)**!
- **Law-2 Steelman / Magnetic-Field Closure:** `weft_sha256` is an unkeyed integrity checksum, not a proof that the adapter weights match the declared integer norms or `radix_scale_exp2`. For a standalone POC helper, document explicitly that `verify_siliquant_bridge` requires a trusted producer or signature/provenance anchor — and for production Stage 2, close this entire class permanently by **deriving the exact integer Frobenius norm and fraction-free Bareiss PSD spectral bound directly from the adapter/GGUF bytes** (as in `siliconcordat/warp#13`), or for Siliquant-packed blocks via exact zero-unpack `WHT_8` shell-radius Frobenius bounds (`m * s_g^2` isometry).

### 6. `WD40-06` [MED/HIGH] — Zone-B uncaught crashes (`10**5000`, `object()`, non-path `checker_path`), lone-surrogate acceptance, extra unauthenticated keys, and unpinned symlink `exec_module` (`siliquant_bridge.py:89-154`)

- **Live-reproduced crashes & bypasses:**
  1. **Uncaught `4,300`-digit `ValueError` on `10**5000`:** `L92` (`f"... (got {exp2})"`), `L101` (`f"spectral_norm_sq ({spec}) > frobenius_sq ({frob})"`), and `_canonical_sha256(body)` (`L109` / `certificate.py:26,29,34`) crash with uncaught Python `ValueError: Exceeds the limit (4300 digits)...` on `radix_scale_exp2=10**5000`, `spectral_norm_sq=10**5000`, `frobenius_sq=-10**5000`, and `frobenius_sq=spectral_norm_sq=10**5000` instead of `CertificateError`. *(Note: `src/warp_modeld/cerebras_client.py:178-184` already uses `_describe_value` with `bit_length()` to avoid this exact trap.)*
  2. **Uncaught `TypeError` on `factor_digest=object()` (`L109`):** `_canonical_sha256(body)` runs before type validation (`Object of type object is not JSON serializable`).
  3. **Uncaught `TypeError` on `load_siliquant_checker(123)` (`L140`):** `Path(checker_path)` is unguarded.
  4. **Lone UTF-16 surrogates accepted:** `quant_dtype="siliquant_\ud800"` and `adapter_id="mde:\ud800"` pass both `generate_fixed_radix_certificate` and `ingest_weft_certificate`.
  5. **Extra unauthenticated payload keys accepted:** `ingest_weft_certificate({**valid_payload(), "evil_extra": 1.5})` returns a valid `FixedRadixCertificate` (and `EvilStr` subclasses pass `isinstance(..., str)`).
  6. **Symlink & unpinned dynamic code execution (`load_siliquant_checker`):** Symlink targets (`sym.py -> real.py`) and symlinked ancestors are executed via `spec.loader.exec_module(module)` with no symlink rejection and no optional `expected_checker_sha256` digest pin before executing untrusted Python code.
- **Minimal fix:** Cap integer bit lengths and format `bit_length()` in error messages; validate strict `type(...) is str` + UTF-8 cleanliness on string fields before `_canonical_sha256`; enforce exact payload key set in `ingest_weft_certificate`; validate `isinstance(checker_path, (str, Path))` + reject NULs/surrogates/symlinks/symlink-ancestors + support optional `expected_checker_sha256` pinning in `load_siliquant_checker`.

### 7. `WD40-07` [MED] — `schemas/cerebras-candidate.schema.json` contradicts its own prose, leaves nested payloads unconstrained, and drifts from `src/warp_modeld/cerebras_client.py`

- **Verified schema & client gaps:**
  1. `schemas/cerebras-candidate.schema.json:8` states *"The `siliquant_*` values ... require a `siliquant_codebook_pick` or `certificate_payload` to be present for Stage 2"*, yet the schema defines **no `if`/`then`/`anyOf`** conditional rule (`{"target_layer":"last","strength":0.5,"rank":8,"quantization":"siliquant_e8"}` passes with neither field).
  2. While top-level `additionalProperties` is `false`, both `certificate_payload` (`L37-40`) and `siliquant_codebook_pick.properties.certificate` (`L32`) are unconstrained `{"type": "object"}` schemas (no `additionalProperties: false`, no required fields or types).
  3. `src/warp_modeld/cerebras_client.py:75,216,231` still pins `ALLOWED_QUANTIZATIONS = ("q8_0", "q4_0", "bf16")` and exact 4-key equality `{"target_layer", "strength", "rank", "quantization"}`: live call `validate_candidate({"target_layer": "last", "strength": 0.5, "rank": 8, "quantization": "siliquant_e8", "certificate_payload": {}})` immediately raises `CerebrasSchemaError`. *(If updating `cerebras_client.py` is intentionally deferred to a follow-up PR, document that explicitly in the PR body and schema.)*

---

## Non-Blocking Notes

1. `tests/test_siliquant_bridge.py:157`: `payload["weft_sha256"] = payload["weft_sha256"]` is a no-op (the test still passes because `from_weft_dict` checks `_require_exact_int` before the digest); `copy` (`L5`) and `verify_division_free` (`L12`) are unused imports.
2. `TestRealSiliquantChecker` (`tests/test_siliquant_bridge.py:222-227`) only runs `identities()` and `pi_bounds_hold()` without exercising `verify_codebook_pick` on a real codebook receipt.
3. `src/warp_modeld/__init__.py` does not re-export `siliquant_bridge` helpers; note also that `verify_codebook_pick` reloads `checker_path` and reruns `identities()`'s 6,561-point grid on every call (~`0.8s`/call against real `shape/check_certificate.py`).

---

## Independently Verified Passing Checks

- **Git, Visibility & Mergeability:** `Moissanite-Labs/warp-drive` `isPrivate=False`, `HEAD=c90b39f235ff140bfc16e6929fbc79574a31ef05`, `TREE=44e6b86ae80ba972bbf96fd27136a2d55c378461`, `GHA_DIFF=0`, clean `git merge-tree` against `origin/main @ 063aaeeb` (`rc=0`).
- **3-Mode Test Execution (`-B`, `-O -B`, `-B -W error`):**
  - `tests.test_siliquant_bridge`: **`21` tests (`20` passed, `1` skipped `SILIQUANT_CHECKER_PATH`) `OK`** across all `3` modes, and **`21/21 OK` (`0` skipped)** when pointed at real `siliquant/shape/check_certificate.py`.
  - All `6` Stage-2 & Cerebras test modules (`test_siliquant_bridge`, `test_stage2_certificate`, `test_weft_zone_alignment`, `test_trust_boundary_hardening`, `test_pr15_review_closures`, `test_cerebras_client`): **`105` tests (`104` passed, `1` skipped) `OK`** across `-B`, `-O -B`, and `-B -W error`.
  - *(Pre-existing on `main`, unrelated to PR `#40`: `tests/test_experiment_controller.py:14` imports optional `pytest`; `tests/test_end_to_end_daemon.py:187` wall-clock assertion `elapsed_us < 1000.0` flaked under `-O -B` load.)*
- **`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`:** **`PASS`** on all `3/3` changed files (`0` bare `assert`s, `0` CRLF, `0` personal path leaks, `0` JSON errors, `0` safety findings).
- **Positive Security Controls Verified:** `from_weft_dict` cleanly rejects non-ASCII (`"é"*64`) and surrogate (`"\ud800"*64`) `weft_sha256` before `hmac.compare_digest`, rejects `EvilInt` subclasses in integer fields, rejects `bool` in `scale_num`/`scale_den`, and enforces exact division-free cross-multiplied bounds.

---

## Ready-to-Post GitHub Review Body (`REQUEST_CHANGES` on `c90b39f2`)

> Independent executable review of `c90b39f235ff140bfc16e6929fbc79574a31ef05` (`3` files `+493/-1`, `GHA_DIFF=0`, clean `git merge-tree` against `main @ 063aaeeb`).
>
> **Why this PR is high-value & what passed cleanly:**
> - Connecting Siliquant's exact integer codebook certificates (`shape/check_certificate.py`) to `warp-drive`'s Stage 2 division-free `FixedRadixCertificate` gate is a genuinely clean bridge architecture, and the scope notes are clear and honest.
> - `tests.test_siliquant_bridge` passes **`21/21 OK`** when run with `SILIQUANT_CHECKER_PATH` pointing at real `siliquant/shape/check_certificate.py` (`20` passed / `1` skipped without it across `-B`, `-O -B`, `-B -W error`), and all `6` Stage-2 & Cerebras test modules pass **`105` tests (`104` passed, `1` skipped) `OK`** in all `3` modes.
> - `0` bare `assert`s, `0` CRLF, `0` leaks, `0` safety findings across all `3` changed files; non-ASCII/surrogate `weft_sha256`, `EvilInt`, and `bool` `scale_num`/`scale_den` are cleanly rejected.
>
> **Blocking issues live-reproduced before merge:**
> 1. **`weft_sha256: None` skips digest verification completely (`siliquant_bridge.py:123-132` + `certificate.py:249`):** `ingest_weft_certificate` checks only `"weft_sha256" in payload`, so setting `weft_sha256=None` passes `expected_weft_sha256=None` into `from_weft_dict`, skipping the digest check entirely and accepting tampered `leakage_energy_scaled=0` / `frobenius_sq_scaled` payloads (`passed=True`). Please require `type(payload["weft_sha256"]) is str` (64-char lowercase hex) before calling `from_weft_dict`.
> 2. **`verify_codebook_pick` float & `bool`-as-`int` bypass + `OverflowError` (`siliquant_bridge.py:163-183`):** `return int(cert["pick"])` accepts `bool` (`False -> 0`, `True -> 1`), `float` (`1.9 -> 1`), `"0"`, `-1`, and crashes with uncaught `OverflowError` on `float("inf")`. Even against **real `siliquant/shape/check_certificate.py`**, both `"pick": False` (since `False in [0, 1]` and `cands[False] == cands[0]`) AND float candidate metrics (`size: 32.9`, `top_cube: 10.9`, `budget: [2.5, 1.0]` / `None`, truncated silently by `int(...)` inside `check_certificate.py`) **pass and return `0`**, violating the zero-float boundary contract. Please recursively validate `receipt["certificate"]` (rejecting `float`, `bool`, surrogates) before calling `checker.check(cert)`, and require `type(pick) is int and 0 <= pick < len(candidates)`.
> 3. **`verify_codebook_pick` fail-open & uncaught `TypeError` on checker returns (`siliquant_bridge.py:168-178`):** Require `checker.identities() is True`, `checker.pi_bounds_hold() is True`, and `type(findings) in (list, tuple)` (currently `checker.check(cert) -> None` fails open!), and format non-empty findings safely inside `try/except` (`[123]` and `{"err"}` currently crash with uncaught `TypeError`).
> 4. **Uncoupled/discarded `codebook_receipt` & unvalidated `quant_dtype` (`siliquant_bridge.py:185-217`):** `verify_siliquant_bridge` discards `pick`, accepts arbitrary `quant_dtype="NOT-A-CODEBOOK"`, passes a receipt picking plain cube arm `"X"` alongside `quant_dtype="siliquant_e8"` against real `check_certificate.py`, and silently skips codebook verification when `codebook_receipt=None` even if `checker_path` is provided.
> 5. **Unkeyed `weft_sha256` + `radix_scale_exp2` relabeling (`32 -> 48`) (`siliquant_bridge.py:64-113`):** Relabeling an inflated `frobenius_sq = 6 * 2**32` payload from `exp2=32` to `exp2=48` and rehashing divides the implied norm by `2^16` and passes `verify_siliquant_bridge` (`passed=True`). Worth documenting explicitly as a POC boundary — and for production Stage 2, deriving exact integer Frobenius + Bareiss PSD spectral bounds directly from the adapter/GGUF bytes (as in `siliconcordat/warp#13`, or via exact zero-unpack `WHT_8` shell-radius bounds for Siliquant blocks) closes this entire self-declared-norm class permanently.
> 6. **Zone-B crashes, lone surrogates, extra keys, & unpinned symlink `exec_module` (`siliquant_bridge.py:89-154`):** Huge ints (`10**5000`) hit raw 4,300-digit `ValueError` in `L92`/`L101`/`_canonical_sha256` (consider reusing the `bit_length()` pattern from `cerebras_client.py:178-184`); `factor_digest=object()` and `load_siliquant_checker(123)` crash with uncaught `TypeError`; lone surrogates (`"siliquant_\ud800"`, `"mde:\ud800"`) and extra unauthenticated payload keys (`"evil_extra": 1.5`) pass `ingest_weft_certificate`; and `load_siliquant_checker` follows symlinks and runs `exec_module` without an optional SHA-256 pin.
> 7. **Schema conditional requirement & `cerebras_client.py` drift (`schemas/cerebras-candidate.schema.json:8,28-40`):** No `if`/`then`/`anyOf` rule enforces the description's requirement that `siliquant_*` include `siliquant_codebook_pick` or `certificate_payload`; `certificate_payload` and `siliquant_codebook_pick.properties.certificate` lack `additionalProperties: false` and field constraints; and `src/warp_modeld/cerebras_client.py:75,216` still rejects all `siliquant_*` values and both new keys (`CerebrasSchemaError`).
>
> *(Minor cleanup: `tests/test_siliquant_bridge.py:157` has a no-op `payload["weft_sha256"] = payload["weft_sha256"]`, unused `copy`/`verify_division_free` imports, and `TestRealSiliquantChecker` could also test `verify_codebook_pick` on a real receipt.)*
