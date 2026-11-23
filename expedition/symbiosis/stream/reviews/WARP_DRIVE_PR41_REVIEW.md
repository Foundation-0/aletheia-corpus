# Independent Non-Author Executable Review: `Moissanite-Labs/warp-drive#41`

- **PR:** `Moissanite-Labs/warp-drive#41` (`OPEN`, `draft=False`, `MERGEABLE`, `REVIEW_REQUIRED`, `isPrivate=False`)
- **Title:** *"Prepare warp-drive for offline alpha testing"*
- **Author:** `@orda-aska`
- **Branch / Exact Audited Head:** `alpha/bridge-and-stage4-hardening` @ `0d3b55148bb70577bb05c2af6868b6847836a5d8`
- **Exact Git Tree:** `58cfd41431635935dd813d52dc69b284cb220a33`
- **Base / Live `origin/main`:** merge-base `063aaeeba9638c51c7f3fbb4ea86d5af11a3ee67`, live `origin/main` `6dcf915812c14d37a86e7a5e8bff65517d038a57` (`REV_LIST=2 7`; `git merge-tree --write-tree origin/main HEAD` clean, `rc=0`, tree `50741e0aef121209f7e8e3b653ea06176186bba6`)
- **Scope Verified (`8` files, `+1,324/-3`, `GHA_DIFF=0` honoring Issue `#3`):**
  - `README.md` (`91` L, `9,183` B, `cd7f9f67e40d8f0605b8e8288bbca6cf8556ff60b87b3b8af13578965c3223fd`)
  - `docs/alpha-readiness.md` (`34` L, `2,120` B, `2b6708641333d39461c6a8029bafab5e4576ad882bccac057372034350e37c72`)
  - `src/warp_modeld/canary.py` (`1,019` L, `44,409` B, `1b2562229917fe930d6f80754a08dfb2f9e7eb1013c4e5ab9a9de62c2c26ebae`)
  - `src/warp_modeld/siliquant_bridge.py` (`339` L, `15,524` B, `1ec228d0e0a2ad65dce2398a04efab0557af18b05f9d8694e343d9cef92edaf0`)
  - `src/warp_modeld/verifier.py` (`849` L, `40,872` B, `f34690586be3f07d6b80084998539f5cb4be087733aa734ccc3eade3941e8e5c`)
  - `tests/test_cerebras_client.py` (`630` L, `28,115` B, `a8f488398637a4b9843fd429c9cbd7ecc6e7c6beb22d5837951f8faae2793bde`)
  - `tests/test_siliquant_bridge.py` (`464` L, `18,725` B, `fd730315da1ccda7208272b1fa2e23c997fbd5452da6b986c17b2c7206b65131`)
  - `tests/test_trust_boundary_residuals_31.py` (`441` L, `17,544` B, `7fea68e26ca5fe71e7d812826f2b183327590e64b79ce124c3c02bb4f9ed13aa`)
- **Recommended GitHub Review Action:** **`REQUEST_CHANGES`**

---

## Law-2 Steelman Assessment (Major Hardening Already Landed Over `#40`)

PR `#41` is a substantial, disciplined upgrade over superseded `#40`:
- **Provider Schema Restored:** Keeps `schemas/cerebras-candidate.schema.json` strictly on the 4-key provider contract (`["q8_0", "q4_0", "bf16"]`), preventing an untrusted proposal model from supplying Stage 2 acceptance evidence (regression-tested in `tests/test_cerebras_client.py:116-120`).
- **Verifier-Owned Bridge Provenance:** Replaces `#40`'s bare boolean with `SiliquantExpectations`, `CodebookPickVerification`, and `SiliquantBridgeVerification`; requires both `codebook_receipt` and `checker_path`; validates exact receipt/candidate/term key sets; rejects `bool`/`float` picks, `bool` `projector_epoch`, and mismatched receipt/checker/weft digests on the main `verify_siliquant_bridge` path.
- **Stage 4 Hardening & Honest Disclosure:** Tightens `canary.py:416` (`callable(getattr(..., "list_slots", None))`) and `verifier.py:359-393` (rejecting dirty non-required banks and top-level SSM/lattice taint flags), cleanly documents open offline alpha limits in `docs/alpha-readiness.md` and `#issuecomment-7087361585`, passes `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` across all `8/8` changed files (`0` bare `assert`s, `0` CRLF, `0` leaks, `0` safety findings), and passes all `9/9` Stage-4 residual tests, `36/36` SiliQuant bridge tests (with real `siliquant/shape/check_certificate.py`), and `47/47` Cerebras tests across `-B`, `-O -B`, and `-B -W error`.

Live adversarial probing still reproduced **`6` concrete fail-open, uncaught-crash, symlink-execution, and dead-code defects (`WD41-01`..`WD41-06`)** that can each be closed with small, surgical patches before merge.

---

## Blocking Findings (`6` Live-Reproduced Defects)

### 1. `WD41-01` [HIGH] — `ingest_weft_certificate` fails open on `weft_sha256: None` (default path) and crashes with uncaught `TypeError` on non-`str` / non-ASCII `payload["weft_sha256"]` (`siliquant_bridge.py:227-242`)

- **Root cause:** `ingest_weft_certificate` checks only key presence (`set(payload) != PAYLOAD_KEYS`) and never calls `_require_sha256(payload["weft_sha256"], "weft_sha256")`:
  1. When called with default `expected_weft_sha256=None` (the same way `tests/test_siliquant_bridge.py:63` invokes it), `payload["weft_sha256"] = None` is forwarded to `FixedRadixCertificate.from_weft_dict(..., expected_weft_sha256=None)`, where `certificate.py:249` skips digest verification completely. **Live reproduction:** mutating `frobenius_sq_scaled = 999 * RADIX` and `leakage_energy_scaled = 0` with `weft_sha256 = None` returns a valid `FixedRadixCertificate` (`FAIL_OPEN_CONFIRMED`).
  2. When `expected_weft_sha256` *is* supplied, `L234` calls `hmac.compare_digest(payload["weft_sha256"], expected_weft_sha256)` on unvalidated `payload["weft_sha256"]`. **Live reproduction:** `None`, `123`, `"é" * 64`, and `"\ud800" * 64` all raise uncaught **`TypeError`** instead of `CertificateError`.
- **Minimal patch (`siliquant_bridge.py:232`):**
  ```python
  weft_sha = _require_sha256(payload["weft_sha256"], "weft_sha256")
  if expected_weft_sha256 is not None:
      _require_sha256(expected_weft_sha256, "expected_weft_sha256")
      if not hmac.compare_digest(weft_sha, expected_weft_sha256):
          raise CertificateError("weft digest does not match the verifier's expected digest")
  ```
  and pass `expected_weft_sha256=weft_sha` to `FixedRadixCertificate.from_weft_dict`.

### 2. `WD41-02` [HIGH] — `verify_codebook_pick` fails open on `checker.check(cert) -> None / 0 / False / ""` and truthy non-bool `identities()` / `pi_bounds_hold()`, and crashes uncaught on non-sliceable `findings` (`siliquant_bridge.py:282-293`)

- **Live reproductions:**
  1. A checker whose `check(cert)` returns `None`, `0`, `False`, or `""` passes `if findings:` (`L292`) and returns a valid `CodebookPickVerification` (`FAIL_OPEN_CONFIRMED`).
  2. `identities()` returning `"FAIL"` and `pi_bounds_hold()` returning `"NO"` pass `if not checker.identities():` / `if not checker.pi_bounds_hold():` (`L283-286`) (`FAIL_OPEN_CONFIRMED`).
  3. `check(cert)` returning `{"bad"}` or `1` crashes at `L293` (`findings[:4]` outside `try/except`) with uncaught **`TypeError: 'set'/'int' object is not subscriptable`**.
- **Minimal patch (`siliquant_bridge.py:282-293`):**
  ```python
  if checker.identities() is not True:
      raise CertificateError("SiliQuant identities do not hold")
  if checker.pi_bounds_hold() is not True:
      raise CertificateError("SiliQuant pi bounds do not hold")
  findings = checker.check(cert)
  if type(findings) not in (list, tuple):
      raise CertificateError("SiliQuant checker must return a list or tuple of findings")
  if findings:
      raise CertificateError("SiliQuant codebook pick rejected: " + "; ".join(str(x) for x in findings[:4]))
  ```

### 3. `WD41-03` [HIGH] — `load_siliquant_checker` allows unpinned `expected_checker_sha256=None`, executes through symlinks, and crashes uncaught on non-path inputs (`siliquant_bridge.py:166-170, 245-266`)

- **Live reproductions:**
  1. Calling `load_siliquant_checker(sym_py)` (where `sym_py -> real_checker.py`) with default `expected_checker_sha256=None` follows the symlink and executes arbitrary Python code via `exec(compile(source, ...))` (`EXECUTED=True`).
  2. Even with `expected_checker_sha256` pinned, symlinks and symlinked ancestors are still followed (`EXECUTED=True`).
  3. Passing `load_siliquant_checker(123)` crashes in `Path(checker_path)` with uncaught **`TypeError`**, and passing a lone-surrogate path (`"/tmp/\ud800.py"`) embeds an unencodable surrogate in the `CertificateError` message (`UnicodeEncodeError` when logged/printed).
- **Minimal patch:** Make `expected_checker_sha256: str` mandatory (non-`None`) in `load_siliquant_checker`; validate `isinstance(checker_path, (str, Path))` + reject NUL bytes and lone UTF-16 surrogates in both `checker_sha256` and `load_siliquant_checker`; reject `path.is_symlink()` and symlinked ancestors (e.g. compare `path.lstat()` + ancestor checks and/or open with `os.O_NOFOLLOW`).

### 4. `WD41-04` [MED/HIGH] — Stage 4 `WarpModeld._flush_all_slots` crashes uncaught on non-callable/missing `list_slots`, has unreachable `isinstance(reported_banks, dict)` dead code (`L373`), and crashes on `bank_status=None` (`verifier.py:267, 359-393`; `canary.py:445`)

- **Live reproductions:**
  1. `docs/alpha-readiness.md:17` states *"Missing `list_slots`, a non-callable `list_slots` ... all prevent a `verified_clean` receipt"*. While `canary.py:416` fixed `_is_slot_clean_for_banks`, `WarpModeld._flush_all_slots()` at `verifier.py:267` still calls `self.llama_client.list_slots()` directly inside `except LlamaClientError:` only:
     - `list_slots = None` -> uncaught **`TypeError: 'NoneType' object is not callable`**
     - missing `list_slots` -> uncaught **`AttributeError: '_NoListSlots' object has no attribute 'list_slots'`**
     Both escape `_flush_all_slots()` without raising `StateFlushError`/`LatticeFlushError` or writing a signed `reject` receipt.
  2. **Unreachable dead code (`verifier.py:359-374`):** `L360` calls `slot.state_banks.get(req_bank)` *before* `L373` checks `if not isinstance(reported_banks, dict):`. Whenever `required_banks` is non-empty (always), `L373-374` is dead code: passing `slot.state_banks = None` crashes at `L360` with uncaught **`AttributeError: 'NoneType' object has no attribute 'get'`**.
  3. Passing a malformed non-required entry `slot.state_banks["ssm_recurrent"] = None` crashes with uncaught **`AttributeError: 'NoneType' object has no attribute 'is_clean'`** in BOTH `verifier.py:387` and `canary.py:445`.
- **Minimal patch:**
  - Guard `if not callable(getattr(self.llama_client, "list_slots", None)):` at the top of `_flush_all_slots()` (raising `LatticeFlushError if needs_lattice else StateFlushError`).
  - Hoist `if not isinstance(slot.state_banks, dict): raise (LatticeFlushError if needs_lattice else StateFlushError)(...)` *above* `L326` (before every `.get()` call in the post-erase loop).
  - Check `if bank_status is not None and getattr(bank_status, "is_clean", False) is True:` (or `isinstance(bank_status, StateBankStatus) and bank_status.is_clean`) in both `verifier.py:387` and `canary.py:445`.

### 5. `WD41-05` [MED] — Uncaught 4,300-digit `ValueError` DoS crashes across `siliquant_bridge.py`, `weft_body_sha256` accepts `NaN`, and lone-surrogate `adapter_id` accepted (`siliquant_bridge.py:104-113, 160-163, 187-191, 200-224`)

- **Live reproductions:**
  1. **Uncaught 4,300-digit `ValueError` (`6` sites):** `_exact_integer("9" * 4301, "x")` (`L108`), `codebook_receipt_sha256` with `"9" * 4301` (`L108`) or `10**5000` (`L162`), `generate_fixed_radix_certificate` with `radix_scale_exp2=10**5000` (`L203` `{exp2}`) or `spectral_norm_sq=10**5000` (`L212` `{spec}`/`{frob}`), and `weft_body_sha256` with `10**5000` (`L190`) all escape as raw Python `ValueError: Exceeds the limit (4300 digits)...` instead of `CertificateError`.
  2. **`weft_body_sha256` accepts `float("nan")` (`L190`):** `json.dumps(dict(body), ...)` omits `allow_nan=False` and field-type checks, hashing `frobenius_sq_scaled=float("nan")` to `26054a46...` (violating `siliquant_bridge.py:3`: *"Floats are rejected at every input boundary"*).
  3. **Lone UTF-16 surrogates accepted:** `generate_fixed_radix_certificate(adapter_id="mde:\ud800", ...)` succeeds cleanly.
- **Minimal patch:** Cap decimal string length (`len(value) <= 1024`) and integer `bit_length()` before `int(...)` / `json.dumps(...)`, format `bit_length()` instead of raw `{exp2}`/`{spec}`/`{frob}` in error messages (matching `cerebras_client.py:178-184`), enforce `allow_nan=False` + exact integer/string type validation in `weft_body_sha256`, and reject lone surrogates (`s.encode("utf-8")` check) on `adapter_id`.

### 6. `WD41-06` [MED] — Unpinned `radix_scale_exp2` relabeling + unvalidated `quant_dtype`/`arm` coherence & negative `budget` in `SiliquantExpectations` (`siliquant_bridge.py:58-82, 116-122, 310-339`)

- **Live reproductions (verified end-to-end against real `siliquant/shape/check_certificate.py`):**
  1. An inflated adapter (`frobenius_sq = 100 * 2**32`, cleanly rejected at `radix_scale_exp2=32` with `frobenius_sq exceeds bound`) **passes `verify_siliquant_bridge` (`passed=True`)** when relabeled to `radix_scale_exp2=48` (because `SiliquantExpectations` does not pin `radix_scale_exp2` and `weft_sha256` is an unkeyed hash over self-declared norms — as `#issuecomment-7087361585` honestly notes via `F1_invented_passes=True`; for production Stage 2, deriving exact integer Frobenius + Bareiss PSD spectral bounds directly from GGUF adapter bytes as in `siliconcordat/warp#18` closes this self-attested norm class permanently).
  2. `SiliquantExpectations` accepts contradictory `(quant_dtype="siliquant_e8", arm="X")` (verified end-to-end against real `check_certificate.py`: `verify_siliquant_bridge` returns `passed=True`!) and negative `budget=(-5, 1)` (`_validate_budget` checks `denominator <= 0` only, never `numerator <= 0`).
- **Minimal patch:** Require `numerator > 0` in `_validate_budget`, enforce `quant_dtype`-to-`arm` compatibility in `SiliquantExpectations.__post_init__` (e.g., `siliquant_e8` requires `arm.startswith("E8:")`), and add `radix_scale_exp2` pinning to `SiliquantExpectations` alongside the existing self-attestation scope note.

---

## Non-Blocking Notes

1. `docs/alpha-readiness.md:10` recommends `PYTHONPATH=src python3 -m unittest discover -s tests`, which reports `1` import error on pre-existing `tests/test_experiment_controller.py:14` (`import pytest`) in a stdlib-only Python environment without `pytest` installed (`174` other tests pass, `2` opt-in skips). Worth noting that `pytest` is needed for `test_experiment_controller.py` or documenting the stdlib invocation cleanly.
2. Commits `1f20bd91` and `f49a149b` carry placeholder author metadata (`ci <ci@example.invalid>`).

---

## Independently Verified Passing Checks

- **Git, Visibility & Mergeability:** `Moissanite-Labs/warp-drive` `isPrivate=False`, `HEAD=0d3b55148bb70577bb05c2af6868b6847836a5d8`, `TREE=58cfd41431635935dd813d52dc69b284cb220a33`, `GHA_DIFF=0`, clean `git merge-tree --write-tree origin/main HEAD` (`rc=0`, tree `50741e0aef121209f7e8e3b653ea06176186bba6`).
- **3-Mode Executable Suite (`-B`, `-O -B`, `-B -W error`):**
  - `tests/test_trust_boundary_residuals_31.py`: **`9/9 OK`** x3.
  - `tests/test_siliquant_bridge.py`: **`36/36 OK`** x3 with `SILIQUANT_CHECKER_PATH` pointing at real `siliquant/shape/check_certificate.py` (`34` passed / `2` skipped when unset).
  - `tests/test_cerebras_client.py`: **`47/47 OK`** x3.
  - Full `unittest discover -s tests`: **`174` tests pass (`2` opt-in skips)** across `-B`, `-O -B`, and `-B -W error` (with only the pre-existing `pytest`-only import error on `tests/test_experiment_controller.py:14`).
- **`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`:** **`PASS`** across all `8/8` changed files (`0` bare `assert`s, `0` CRLF, `0` personal path leaks, `0` syntax/JSON errors, `0` safety findings).
- **Positive Controls Verified:** `bool` `projector_epoch` is cleanly rejected with `CertificateError` in both `ingest_weft_certificate` and `verify_siliquant_bridge`; `canary._is_slot_clean_for_banks` returns `False` for `list_slots=None` and missing `list_slots`; `schemas/cerebras-candidate.schema.json` matches the strict 4-key provider contract.

---

## Ready-to-Post GitHub Review Body (`REQUEST_CHANGES` on `0d3b5514`)

> Independent executable review of `0d3b55148bb70577bb05c2af6868b6847836a5d8` (`8` files `+1,324/-3`, `GHA_DIFF=0`, clean `git merge-tree` against `main @ 6dcf9158`).
>
> **What landed cleanly over `#40`:**
> - Restoring `schemas/cerebras-candidate.schema.json` to the strict 4-key provider contract, moving to verifier-owned `SiliquantExpectations` + provenance returns, rejecting `bool`/`float` picks & `bool` `projector_epoch`, and hardening `canary.py:416` + `verifier.py:359-393` are major improvements, and the scope boundaries in `docs/alpha-readiness.md` and `#issuecomment-7087361585` are clear and honest.
> - All `8/8` changed files pass static hygiene (`0` bare `assert`s, `0` CRLF, `0` path/credential leaks); across `-B`, `-O -B`, and `-B -W error`, `test_trust_boundary_residuals_31.py` passes **`9/9`**, `test_siliquant_bridge.py` passes **`36/36`** against real `siliquant/shape/check_certificate.py` (`34` passed / `2` skipped unset), `test_cerebras_client.py` passes **`47/47`**, and the remaining `unittest` suite passes **`174` tests (`2` skips)** (with only pre-existing `tests/test_experiment_controller.py` requiring `pytest`).
>
> **Blocking issues live-reproduced at `0d3b5514` (all small, surgical fixes):**
> 1. **`ingest_weft_certificate` fail-open on `weft_sha256=None` & uncaught `TypeError` (`siliquant_bridge.py:227-242`):** Calling `ingest_weft_certificate(payload)` with default `expected_weft_sha256=None` and `payload["weft_sha256"] = None` skips digest verification inside `certificate.py:249` and accepts tampered metrics (`frobenius_sq_scaled=999*RADIX`, `leakage_energy_scaled=0`). When `expected_weft_sha256` is supplied, `hmac.compare_digest(payload["weft_sha256"], ...)` runs before validating `payload["weft_sha256"]`, raising uncaught `TypeError` on `None`, `123`, `"é"*64`, and `"\ud800"*64`. Please validate `weft_sha = _require_sha256(payload["weft_sha256"], "weft_sha256")` at the top of `ingest_weft_certificate` and forward `weft_sha` to `from_weft_dict`.
> 2. **`verify_codebook_pick` fail-open on falsy `check(cert)` / truthy non-bool self-checks & uncaught `TypeError` (`siliquant_bridge.py:282-293`):** Returning `None`, `0`, `False`, or `""` from `checker.check(cert)` or `"FAIL"` from `identities()`/`pi_bounds_hold()` passes and returns a valid `CodebookPickVerification`; returning `{"bad"}` or `1` crashes at `findings[:4]` (outside `try/except`) with uncaught `TypeError`. Please enforce `checker.identities() is True`, `checker.pi_bounds_hold() is True`, and `type(findings) in (list, tuple)`.
> 3. **`load_siliquant_checker` unpinned default, symlink execution & uncaught `TypeError` (`siliquant_bridge.py:166-170, 245-266`):** `expected_checker_sha256` defaults to `None` (allowing unpinned `exec(compile(...))`), symlinks/symlinked ancestors are executed even when pinned, and `load_siliquant_checker(123)` raises uncaught `TypeError`. Please make `expected_checker_sha256` mandatory (non-`None`), reject non-`str`/`Path`/NUL/surrogate inputs, and reject symlinks/symlinked ancestors before reading/executing.
> 4. **Stage 4 `WarpModeld._flush_all_slots` non-callable `list_slots` crash, unreachable `dict` guard (`L373`), and `bank_status=None` crash (`verifier.py:267, 359-393`; `canary.py:445`):** While `canary.py:416` fixed `_is_slot_clean_for_banks`, `_flush_all_slots` still calls `self.llama_client.list_slots()` directly inside `except LlamaClientError:` only (`list_slots=None` raises uncaught `TypeError`; missing `list_slots` raises uncaught `AttributeError`). In addition, `slot.state_banks.get(req_bank)` at `verifier.py:360` executes *before* `if not isinstance(reported_banks, dict):` at `L373`, making `L373-374` unreachable dead code (`state_banks=None` crashes with `AttributeError`), and `state_banks["ssm_recurrent"] = None` crashes with `AttributeError` in both `verifier.py:387` and `canary.py:445`.
> 5. **Uncaught 4,300-digit `ValueError` crashes, `NaN` in `weft_body_sha256`, & lone-surrogate `adapter_id` (`siliquant_bridge.py:104-113, 160-163, 187-191, 200-224`):** `_exact_integer("9"*4301, ...)`, `codebook_receipt_sha256` (`"9"*4301` / `10**5000`), `generate_fixed_radix_certificate` (`L203`/`L212` raw `{exp2}`/`{spec}`/`{frob}` f-strings on `10**5000`), and `weft_body_sha256` (`10**5000`) all raise raw `ValueError` instead of `CertificateError`; `weft_body_sha256` omits `allow_nan=False` and accepts `float("nan")`; and `adapter_id="mde:\ud800"` is accepted.
> 6. **`SiliquantExpectations` missing `quant_dtype`/`arm` coherence, negative `budget`, & unpinned `radix_scale_exp2` (`siliquant_bridge.py:58-82, 116-122, 310-339`):** Against real `check_certificate.py`, `(quant_dtype="siliquant_e8", arm="X")` passes `verify_siliquant_bridge`, `_validate_budget` accepts negative numerators like `(-5, 1)`, and `radix_scale_exp2=48` relabeling of an inflated `100 * 2**32` payload passes when `radix_scale_exp2` isn't pinned (for production Stage 2, deriving exact integer Frobenius + Bareiss PSD spectral bounds directly from GGUF adapter bytes as in `siliconcordat/warp#18` closes self-attested norms permanently).
>
> *(Non-blocking: `docs/alpha-readiness.md:10`'s `unittest discover -s tests` hits `ModuleNotFoundError: pytest` on pre-existing `tests/test_experiment_controller.py:14` when `pytest` isn't installed; commits `1f20bd91`/`f49a149b` have `ci <ci@example.invalid>` author metadata.)*
