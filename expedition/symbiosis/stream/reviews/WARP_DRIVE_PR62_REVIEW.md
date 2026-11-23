# Independent Non-Author Executable Review: `Moissanite-Labs/warp-drive#62`

- **PR:** `Moissanite-Labs/warp-drive#62` (`OPEN`, `draft=False`, `MERGEABLE`, `isPrivate=False`)
- **Title:** *"Repair receipt schema and pin versioned manifest"*
- **Author / Committer:** `@ahrazzle` / `@orda-aska`
- **Branch / Exact Audited Head:** `fix/receipt-schema-2026-11-22` @ `e24cd09e7156210a7490d6430b587672224018a4` *(2 commits: preregistration `0637c8c5` -> fix `e24cd09e`)*
- **Exact Git Tree:** `e5fcd186ee50071bda7fdcd33dd0947ff947685e`
- **PR Base / Live `origin/main`:** PR base `6dcf915812c14d37a86e7a5e8bff65517d038a57`, live `origin/main` `4653d62e520586d1e2b94efa04544438634b7633` (includes `#59`); clean `git merge-tree --write-tree` (`rc=0`) against **`7/7`** targets (`origin/main`, `#41`, `#43`, `#59`, `#60`, `#61`, and `A2+A8 @ c8a67278`)
- **Scope Verified (`7` files, `+116/-6`, `GHA_DIFF=0`, `0` product `src/` changes):**
  - `audits/receipt-schema-2026-11-22.md` (`A`, `sha256: b5be9e971506bfddea26d13e440c5b9c887e9a2acfa76d8ba98415773bf08b45`)
  - `experiments/demo-2026-11-22/manifest.json` (`M`, `sha256: 52feb794f91d72f4e25626a3f09ce306b6efc3dcf2a20efadcfb9227fd0a769f`)
  - `experiments/demo-2026-11-22/manifest.sha256` (`M`, `sha256: 797a422cf8f11c6ef5e860319ed37b302e91ba709e653c66a7cac3aeadcdf048`)
  - `experiments/demo-2026-11-22/receipt.schema.json` (`M`, `sha256: 66437485bede0fb859004df455a913a8dacbdc6e675dc1a817c341a70654c0ff`)
  - `experiments/demo-2026-11-22/thresholds.json` (`M`, `sha256: 9e744b3cd9b52e00f20839783ee05d0503d0c85be83e11f27450f1b209aa94df`)
  - `tests/test_experiment_contract.py` (`M`, `sha256: a2108af1ed84b63c4f969eec789a5ae2c4f70f07e6433e3a122f7a2d34c37419`)
  - `tests/test_receipt_schema.py` (`A`, `sha256: 2981eff00b6999a035391cca112003c5d03453801f606ab9fd222a60686ff0cc`)
- **Recommended GitHub Review Action:** **`REQUEST_CHANGES`** *(the core `Issue #54` / `S1` receipt-schema repair, versioned `0.1.1 -> 0.1.2` manifest/thresholds bump, exact `10/10` manifest digests, `manifest.sha256` checksum, and `7/7` merge-tree cleanliness are all verified solid; blocked by one clean test-portability defect — `WD62-01` [MED] — where the newly added `unittest.TestCase` module `tests/test_receipt_schema.py` unconditionally imports undeclared `jsonschema` and `pytest` at module top-level, breaking zero-dependency `unittest` discovery on a host matching `pyproject.toml`)*

---

## Steelman Assessment

The core schema repair and contract discipline on PR `#62` are clean and exact:
- **Exact key-by-key JSON diff verified:**
  - `receipt.schema.json` changes **only** `$.properties.receipt_schema_version` from bare string `"0.1.0"` to valid Draft-07/2020-12 schema object `{"const": "0.1.0"}` (verified zero non-object property nodes recursively).
  - `thresholds.json` changes **only** `thresholds_version` (`0.1.1 -> 0.1.2`) and `thresholds_version_reason` — **zero** threshold or gate values changed.
  - `manifest.json` changes **only** `manifest_version` (`0.1.1 -> 0.1.2`), `digests.receipt_schema` (`66437485...`), and `digests.thresholds` (`9e744b3c...`).
- **Digest & checksum integrity:** `sha256sum -c manifest.sha256` passes `manifest.json: OK` (`52feb794...`), and **all `10/10` file/combined digests** in `manifest.json["digests"]` match the committed files on disk verbatim.
- **Preregistration & merge hygiene:** Preregistration commit `0637c8c5` precedes fix `e24cd09e`, `GHA_DIFF=0`, `0` product `src/` changes, `0` leaks/CRLF/safety findings across all `7/7` files, and `git merge-tree --write-tree` is clean (`rc=0`) against `origin/main @ 4653d62e` and all `6` sibling PR branches (`#41`, `#43`, `#59`, `#60`, `#61`, `A2+A8`).
- **Live receipt validation (independent stdlib Draft-07 check):** Verified that `ExperimentController` `ACCEPT`, `BASE_CONTROL`, and `REJECT` receipts validate cleanly against the repaired `receipt.schema.json` with `0` errors, while `"0.1.1"`, `True`, unexpected extra keys, and `repair_round=4` are cleanly rejected.

---

## Blocking Finding (`1` Test-Portability Defect)

### `WD62-01` [MED] — New `unittest.TestCase` file `tests/test_receipt_schema.py` introduces unguarded top-level `jsonschema` & `pytest` imports, breaking zero-dependency `unittest` discovery (`tests/test_receipt_schema.py:13, 15-22`, `pyproject.toml:10`)

- **Root cause:**
  - `pyproject.toml` declares `dependencies = []` with no `[project.optional-dependencies]` section.
  - The newly added `unittest` module `tests/test_receipt_schema.py` executes:
    - `from jsonschema import Draft7Validator` at `L13` (unguarded), AND
    - `from tests.test_experiment_controller import (...)` at `L15-22`, which immediately runs `import pytest` at `tests/test_experiment_controller.py:14`.
  - Even `test_manifest_digest_and_checksum` (`L55-63`), which depends strictly on Python stdlib (`hashlib`, `json`, `pathlib`), is prevented from running whenever `jsonschema` or `pytest` is absent.
- **Live reproduction on a zero-dependency environment matching `pyproject.toml`:**
  ```sh
  PYTHONPATH=src:. python3 -B -m unittest tests.test_receipt_schema
  # ModuleNotFoundError: No module named 'jsonschema' (Ran 1 test ... FAILED (errors=1))

  PYTHONPATH=src:. python3 -B -m unittest discover -s tests
  # ERROR: test_experiment_controller (ModuleNotFoundError: No module named 'pytest')
  # ERROR: test_receipt_schema (ModuleNotFoundError: No module named 'jsonschema')
  # Ran 130 tests ... FAILED (errors=2, skipped=2)
  ```
  This increases `unittest discover -s tests` import failures from `1` to `2` on stdlib-only Python, contradicting the PR body's unqualified claim (*"unittest 131 tests, OK, skipped 2, in each of `-B`, `-O -B`, and `-B -W error`"*).
- **Minimal requested fix:**
  1. Guard `from jsonschema import Draft7Validator` with `try/except ImportError` (`Draft7Validator = None`) and decorate `Draft7Validator`-specific tests with `@unittest.skipUnless(Draft7Validator is not None, "jsonschema not installed")`, while adding an always-on stdlib structural check in `test_schema_loads` confirming every property in `schema["properties"]` is a `dict` and `schema["properties"]["receipt_schema_version"] == {"const": "0.1.0"}` (so the core `S1` regression stays covered even without `jsonschema`).
  2. Avoid top-level import from `tests.test_experiment_controller` (which requires `pytest`): either guard/lazy-import it inside `test_emitted_receipt_validates` (or use a small stdlib fake-controller helper with zero `pytest` dependency) so `test_manifest_digest_and_checksum` and stdlib `unittest discover -s tests` work cleanly without third-party imports. *(Optionally also declare `[project.optional-dependencies] dev = ["pytest", "jsonschema"]` in `pyproject.toml`.)*

---

## Non-Blocking Notes

1. **Negative `const` test in `tests/test_receipt_schema.py`:** Adding one negative control (e.g., asserting `Draft7Validator(schema).validate({**receipt, "receipt_schema_version": "0.1.1"})` raises `ValidationError`) would lock the `{"const": "0.1.0"}` constraint directly against future regression.
2. **Pre-existing bare `assert`s in `tests/test_experiment_contract.py`:** `aletheia v2.0.0 audit-check` passes `6/7` touched files cleanly (`0` findings); `tests/test_experiment_contract.py` carries `84` pre-existing bare `assert`s (unchanged count; stripped under `python3 -O` outside `pytest`).
3. **Future `receipt_schema_version` lookup in `src/warp_modeld/experiment.py:1071-1072`:** Pre-existing `contract.receipt_schema.get("receipt_schema_version", "0.1.0")` looks up a top-level key rather than `properties.receipt_schema_version.const`, so it relies on the hardcoded `"0.1.0"` fallback. Harmless now (correctly stays out of scope since PR `#62` changes zero `src/` files), worth remembering if `receipt_schema_version` ever bumps past `0.1.0`.

---

## Independently Verified Passing Checks (`e24cd09e7156210a7490d6430b587672224018a4`)

- **Git, Visibility & Merge Matrix (`7/7` `RC=0`):** `Moissanite-Labs/warp-drive` `isPrivate=False`, `HEAD=e24cd09e...`, `TREE=e5fcd186...`, `GHA_DIFF=0`, clean `git merge-tree --write-tree` against `origin/main @ 4653d62e` (`a005fca1...`), `#41` (`051fbbf3...`), `#43` (`65752deb...`), `#59` (`a005fca1...`), `#60` (`7a060ee6...`), `#61` (`bd281a7a...`), and `A2+A8 @ c8a67278` (`acab62ef...`).
- **Digests & Checksums:** `sha256sum -c experiments/demo-2026-11-22/manifest.sha256` -> `manifest.json: OK` (`52feb794...`); `10/10` file and `combined_suites` digests in `manifest.json` verified exact on disk.
- **Hygiene (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** `6/7` files `PASS` (`0` bare asserts, `0` CRLF, `0` leaks, `0` safety findings); `tests/test_experiment_contract.py` has `0` leaks/CRLF/safety and `84` pre-existing bare `assert`s.
- **Tests:** `tests/test_experiment_contract.py` (`16/16` functions pass under `-B`); stdlib `unittest` suite excluding the 2 external-dep files passes `128 OK (skipped=2)` (note: pre-existing untouched `test_end_to_end_daemon.py:187` `< 1000.0 us` timing check can flake under heavy host CPU load).

---

## Ready-to-Post GitHub Review Body (`REQUEST_CHANGES` on `e24cd09e`)

> Independent executable review of `e24cd09e7156210a7490d6430b587672224018a4` (tree `e5fcd186ee50071bda7fdcd33dd0947ff947685e`, `7` files `+116/-6`, `GHA_DIFF=0`, `0` `src/` edits, clean `git merge-tree` against `main @ 4653d62e` and PRs `#41`/`#43`/`#59`/`#60`/`#61`).
>
> **What verified cleanly:**
> - Exact key-by-key JSON diff confirms `receipt.schema.json` changes only `properties.receipt_schema_version` (`"0.1.0" -> {"const": "0.1.0"}`), `thresholds.json` updates only `thresholds_version` (`0.1.1 -> 0.1.2`) and `thresholds_version_reason` with zero gate changes, and `manifest.json` updates only `manifest_version` and the `receipt_schema`/`thresholds` digests.
> - `sha256sum -c experiments/demo-2026-11-22/manifest.sha256` passes `manifest.json: OK` (`52feb794...`), all `10/10` digests in `manifest.json` match the files on disk, `test_experiment_contract.py` passes `16/16`, and independent Draft-07 validation confirms emitted `ACCEPT`/`REJECT`/control receipts pass while wrong `receipt_schema_version` (`"0.1.1"`, `True`), extra keys, and `repair_round=4` fail cleanly.
>
> **One test-portability blocker (`WD62-01` [MED]) before merge:**
> - `pyproject.toml` declares `dependencies = []` (no `jsonschema` or `pytest`), yet the new `unittest.TestCase` module `tests/test_receipt_schema.py` unconditionally imports `from jsonschema import Draft7Validator` (`L13`) and `from tests.test_experiment_controller import (...)` (`L15-22`, which runs `import pytest`).
> - On a clean stdlib-only Python environment matching `pyproject.toml`, `PYTHONPATH=src:. python3 -B -m unittest tests.test_receipt_schema` fails immediately with `ModuleNotFoundError: No module named 'jsonschema'`, and `unittest discover -s tests` increases from `1` to `2` import errors — even preventing the pure-stdlib `test_manifest_digest_and_checksum` (`L55-63`) from running.
> - **Minimal fix:** Guard `Draft7Validator` with `try/except ImportError` + `@unittest.skipUnless(Draft7Validator is not None, ...)` (keeping a stdlib structural assertion for `schema["properties"]["receipt_schema_version"] == {"const": "0.1.0"}` always active), avoid top-level `pytest`-dependent imports in `tests/test_receipt_schema.py`, and optionally declare `[project.optional-dependencies] dev = ["pytest", "jsonschema"]` in `pyproject.toml`.
>
> *(Non-blocking: adding one negative `ValidationError` test for `"receipt_schema_version": "0.1.1"` would also lock the `const` constraint against regression; note also that untouched `src/warp_modeld/experiment.py:1071-1072` currently relies on the `"0.1.0"` fallback if `receipt_schema_version` ever bumps in the future.)*
