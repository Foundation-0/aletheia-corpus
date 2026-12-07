# Clean-Room Adversarial Reviews: `Moissanite-Labs/warp-drive#63` (Ready) & `Foundation-0/aletheia` `#17`, `#18`, `#19` (Drafts)

- **Scope & Live GitHub State Verified (`2026-11-22`):**
  - **`Moissanite-Labs/warp-drive#63`** (`PUBLIC`, `isPrivate=false`, `OPEN`, `isDraft=false`, `MERGEABLE`, `HEAD=1a2c0547b493643bf0f2b87c8d74c3f1e6647095`, base `main @ 4653d62e520586d1e2b94efa04544438634b7633`, `3` files `+73/-12`, `GHA=0`): Ready PR -> **`REQUEST_CHANGES`** (`2` crisp control-flow/validation blockers inside `compile_and_bind`).
  - **`Foundation-0/aletheia#17`** (`PUBLIC`, `isPrivate=false`, `OPEN`, `isDraft=true`, `MERGEABLE`, `HEAD=5995b69981b761d4fb5338e90a2256d93be3f394`, `3` files `+363/-13`, `GHA=0`): Draft PR -> **`COMMENT`** (`3` live-confirmed hardening items).
  - **`Foundation-0/aletheia#18`** (`PUBLIC`, `isPrivate=false`, `OPEN`, `isDraft=true`, `MERGEABLE`, `HEAD=334765102c4841d4a9bdda7d2cb6f3d5b477197b`, stacked on `#16 @ 7a0ed339`, `2` files `+34/-0` over `#16`, `GHA=0`): Draft PR -> **`COMMENT`** (`2` live-confirmed items: `Decimal` `Emin` false-rejection of exact zero + inherited `#16` `RecursionError`).
  - **`Foundation-0/aletheia#19`** (`PUBLIC`, `isPrivate=false`, `OPEN`, `isDraft=true`, `MERGEABLE`, `HEAD=a4b6f8848599b58c8e2b8ca1e917358cd50aa5af`, `6` files `+1,570/-0`, `GHA=1`): Draft PR -> **`COMMENT`** (`5` live-confirmed items explaining both failing CI jobs + Zone-B/parser/symlink hardening + `Track S20d` convergence).

---

## 0. Cross-PR Merge-Tree Matrix & Exact Blob SHAs

### `Moissanite-Labs/warp-drive#63` (`6/6` `git merge-tree --write-tree RC=0`)
- `origin/main (4653d62e)` vs `#63`: `RC=0` (`30bd8119...`)
- `A2+A8 (db954b47)` vs `#63`: **`RC=0` (`0c8c9188...`)** (zero conflict with our P0 `A2+A8` branch!)
- `#41` vs `#63`: `RC=0` (`fe42fd83...`); `#59` vs `#63`: `RC=0` (`30bd8119...`); `#60` vs `#63`: `RC=0` (`27768836...`); `#61` vs `#63`: `RC=0` (`06c4ba57...`)
- Touched blobs:
  - `audits/digest-before-mount-2026-11-22.md` (`47` L, `2,215` B): `9cf7ed3625cb41be895ea333c512b2a74cd36d0623591520219d272d8e1e861d` (`audit-check PASS`)
  - `src/warp_modeld/experiment.py` (`1,497` L, `59,191` B): `4dcfa450b6eb24feb3a417fc1290e384cc3de6b6a1533b7d7973d4cf2f51f723` (`audit-check PASS`)
  - `tests/test_experiment_controller.py` (`1,030` L, `36,143` B): `2c0cf988daf8ef3025f9af171e0b020e23d573116f28ec239979830562069a63` (pytest-only file, pre-existing `123` bare `assert`s)

### `Foundation-0/aletheia` `#17`, `#18`, `#19` (`6/6` `git merge-tree --write-tree RC=0` vs live `origin/main @ 66fc0231`)
- `origin/main (66fc0231)` vs `#17`: `RC=0` (`24b682de...`); vs `#18`: `RC=0` (`3fa8a323...`); vs `#19`: `RC=0` (`8fc7c466...`)
- Pairwise: `(#17, #18)` `RC=0` (`a29a933c...`); `(#17, #19)` `RC=0` (`f7af9a6f...`); `(#18, #19)` `RC=0` (`797a1c2f...`)
- Touched blobs:
  - `pr17:aletheia/audit_check.py` (`1,515` L, `66,568` B): `f75fc88bfbefeb90b941366b22c9b3441b56c72e98e320bd4266211c2f9f71fa` (`audit-check PASS`)
  - `pr17:aletheia/cli.py` (`347` L, `19,685` B): `a5868644f36df9dbd39b33aaae702275623cd1bf6dfc170b5efccd7cb154c20b` (`audit-check PASS`)
  - `pr17:tests/test_audit_walk_fail_closed.py` (`236` L, `11,826` B): `8ff6ee9c721ec5fdf5983f3e451c8e07027c7b7c0d9a359756fda876cab98c85` (`audit-check PASS`)
  - `pr18:aletheia/strict_io.py` (`246` L, `9,448` B): `1901be785ccf67a043b09c6907e15c63572342798baf5efdb8d2611143d34df3` (`audit-check PASS`)
  - `pr18:tests/test_aletheia_cli.py` (`1,989` L, `111,029` B): `85d4cdb236c1141a8844a9953bba0853e03c1837a9c096360e400a2e1e6dfcbb` (`audit-check PASS`)
  - `pr19:aletheia/twin_check.py` (`812` L, `34,214` B): `9c18f98a6c02b7df787fcd58a89e9f8b3527bf2394eeac9b635c3ac403013170` (`audit-check PASS`)
  - `pr19:aletheia/cli.py` (`363` L, `20,788` B): `93b3229360b45667425ba24ae341c2ceeb3bfda7daceb08e7658d87aadf07e96` (`audit-check PASS`)
  - `pr19:spec/twin_contract.json` (`253` L, `8,653` B): `7dcf069adffe8202fd179614c9b392aac3242c03b5b283e72b985a420e9a56f3` (`audit-check PASS`)
  - `pr19:tests/test_twin_check.py` (`457` L, `25,800` B): `d7867009d38fc3d4fbc0da6b14630300ae829a11d612a0e56926f0ef437aacb5` (`audit-check PASS`)
  - `pr19:CHANGELOG.md` (`50` L, `9,718` B): `29822a730ae5d715d42806e76e72a49f909d4d577e9c275de1c8be990c4349f11` (pre-existing `L25` safety-rule terminology mentions)
  - `pr19:.github/workflows/aletheia-ci.yml` (`87` L, `3,417` B): `548ce0ef9210725d895788272f03c993e7b81769be7d77d3fc3e68603250a4e6` (`audit-check PASS`)

---

## 1. `Moissanite-Labs/warp-drive#63` (`1a2c0547`) — Ready PR -> `REQUEST_CHANGES`

```markdown
## Verdict: `REQUEST_CHANGES` (Pinned to `1a2c0547b493643bf0f2b87c8d74c3f1e6647095`)

### What Passes Clean-Room Verification
- Clean preregistration (`7c2911df` -> `1a2c0547`), `GHA=0`, `git diff --check` clean, `git merge-tree` clean (`RC=0`) against `origin/main @ 4653d62e` and open sibling PRs (`#41`, `#59`, `#60`, `#61`), and `aletheia audit-check --strict-ancestors --safety-scan PASS` on `src/warp_modeld/experiment.py` and `audits/digest-before-mount-2026-11-22.md`.
- Core F7 ordering fix reproduced live cleanly: happy-path trace is `['log:candidate_proposed', 'log:candidate_digest_recorded', 'mount', 'log:adapter_mounted']` with `deploy_ms=None` on `candidate_digest_recorded` and `deploy_ms=3.0` on `adapter_mounted`; a failed `mount_adapter` records `candidate_digest_recorded`, omits `adapter_mounted`, and blocks `evaluate()`.

Two small but real fail-closed gaps remain directly inside the modified lines of `compile_and_bind` (`src/warp_modeld/experiment.py:1239-1250`), both fixable in ~4 lines:

### 1. [MED/HIGH] `src/warp_modeld/experiment.py:1242-1250`: `self._bound_*` is mutated *before* `receipts.append("adapter_mounted", ...)` succeeds

Lines 1242–1250 assign `self._bound_candidate`, `self._bound_compile`, and `self._deploy_ms` **before** appending the `"adapter_mounted"` receipt:
```python
self._bound_candidate = candidate
self._bound_compile = result
self._deploy_ms = deploy_ms
self.receipts.append(
    "adapter_mounted",
    candidate_id=candidate.candidate_id,
    adapter_sha256=result.adapter_sha256,
    deploy_ms=deploy_ms,
)
```
If `self.receipts.append("adapter_mounted", ...)` raises `ControllerError` (for example, receipt log tampering detected after mount), `compile_and_bind` raises — yet `self._bound_candidate` is already bound, so a subsequent `evaluate()` call succeeds without an `"adapter_mounted"` receipt ever having been recorded.

**Live reproduction:**
When `receipts.append` raises `ControllerError` on `"adapter_mounted"`, `ctl._bound_candidate is not None` is `True`, the log contains only `['candidate_proposed', 'candidate_digest_recorded']`, and `ctl.evaluate()` succeeds instead of raising `"no bound candidate"`.

**Minimal fix:** Append `"adapter_mounted"` first, and assign `self._bound_candidate`, `self._bound_compile`, and `self._deploy_ms` only after `self.receipts.append(...)` returns cleanly.

### 2. [MED] `src/warp_modeld/experiment.py:1239-1250`: Unvalidated `deploy_ms` from `runtime.mount_adapter` leaks raw `ValueError` and leaves non-finite state bound

`deploy_ms` returned by `self.runtime.mount_adapter(...)` is neither checked with `_require_number` (nor checked finite/non-negative) before binding `self._deploy_ms` and serializing into `"adapter_mounted"`.

**Live reproduction:**
Returning `float("nan")` from `runtime.mount_adapter` causes `compile_and_bind` to crash with an uncaught raw `ValueError: Out of range float values are not JSON compliant: nan` inside `json.dumps` — after already setting `self._bound_candidate` and `self._deploy_ms = nan` (compounding Finding 1).

**Minimal fix:** Validate `deploy_ms = _require_number(deploy_ms, "deploy_ms")` (and reject `< 0` if non-negative timings are expected) before appending `"adapter_mounted"` and binding `self._bound_*`.

### Non-Blocking Notes
- **Stale binding on repeated `compile_and_bind`:** Calling `compile_and_bind` a second time on a controller that already bound `c1` leaves `_bound_candidate == c1` if `c2`'s mount fails (the docstring already specifies one run per controller instance, though clearing `self._bound_candidate = self._bound_compile = None` on entry to `compile_and_bind` would make reuse fail-closed).
- **Scope note:** `audits/digest-before-mount-2026-11-22.md:148` lists only `experiment.py` and `test_experiment_controller.py` under Scope; noting the preregistration file itself keeps the file list exact.
```

---

## 2. `Foundation-0/aletheia#17` (`5995b699`) — Draft PR -> Helpful `COMMENT`

```markdown
## Clean-Room Draft Feedback (`5995b69981b761d4fb5338e90a2256d93be3f394`)

Nice, crisp hardening pass: `_walk_classified` + `O_NONBLOCK` + `fstat` regular-file reading cleanly closes the `mkfifo` and symlinked-directory fail-open holes from `#13`. All `12/12` tests in `tests/test_audit_walk_fail_closed.py` pass across `-B`, `-O -B`, and `-B -W error`, all `3/3` modified files pass `aletheia audit-check --strict-ancestors --safety-scan`, and `git merge-tree` against `main @ 66fc0231` is clean (`RC=0`).

Three concrete edge cases reproduced live that are worth tightening before marking Ready:

1. **Symlinked scan root itself (`aletheia/audit_check.py:126-133`):** `run_audit_check` calls `root = target_path.resolve()` before checking whether `target_path` itself is a symlink. Passing a symlinked directory (`run_audit_check(root_link)`) follows the link silently and returns `status="PASS"` with `path_findings=[]` and `symlinks=[]`; passing a broken root symlink raises `TARGET_NOT_FOUND` instead of `BROKEN_SYMLINK`. Checking `os.lstat(target_path)` before `.resolve()` closes both.
2. **Outside symlink still read by `--safety-scan` (`aletheia/audit_check.py:1411-1412`) and `audit_lean4_directory` (`:681`):** When `--allow-symlinks` and `--safety-scan` are combined on a directory containing `leak.md -> outside/secret.md`, the main walk skips the outside target (`files_scanned=0`), **but `scan_directory_safety_surface(root)` walks `root` independently and reads `outside/secret.md` (`safety_scan.files_scanned=1`)**. Passing the already-classified `walk_files` (or sharing `_walk_classified`) into `--safety-scan` and Lean scanning keeps symlink/FIFO containment consistent across all audit passes.
3. **Minor PR-note wording:** A symlink to a directory *inside* the scan root (e.g. `loop -> .`) produces `1` finding (`SYMLINK_DIR`), not two — `SYMLINK_OUTSIDE_ROOT` is only emitted when the target resolves outside the scan root.
```

---

## 3. `Foundation-0/aletheia#18` (`33476510`) — Draft PR -> Helpful `COMMENT`

```markdown
## Clean-Room Draft Feedback (`334765102c4841d4a9bdda7d2cb6f3d5b477197b`, stacked on `#16`)

Clean, well-scoped fix for silent underflow to zero (`JSON_FLOAT_UNDERFLOW`), with `test_37b` passing across `-B`, `-O -B`, and `-B -W error` and both modified files passing `aletheia audit-check --strict-ancestors --safety-scan`.

Two live-reproduced points to consider before marking Ready:

1. **`Decimal` `Emin` limit falsely rejects valid exact-zero literals (`aletheia/strict_io.py:30-36`):** Because `_literal_denotes_exact_zero` calls `Decimal(literal)` and returns `False` on `InvalidOperation`, valid exact-zero RFC 8259 JSON literals whose exponent exceeds `Decimal.Emin` are rejected as underflow:
   - `loads_strict_json('{"x": 0e-999999999999999999999}')` -> `AletheiaError(JSON_FLOAT_UNDERFLOW)`
   - `loads_strict_json('{"x": -0e-999999999999999999999}')` -> `AletheiaError(JSON_FLOAT_UNDERFLOW)`
   Since `json.loads` has already validated RFC 8259 float syntax before calling `parse_float`, checking whether the mantissa contains any nonzero digit avoids `Decimal` entirely, runs in $O(n)$, and handles arbitrary exponents cleanly:
   ```python
   def _literal_denotes_exact_zero(literal: str) -> bool:
       mantissa = literal.split("e", 1)[0].split("E", 1)[0]
       return not any(ch in "123456789" for ch in mantissa)
   ```
2. **Inherited from stacked base `#16 @ 7a0ed339`:** `loads_strict_json("[" * 1000 + "0" + "]" * 1000)` still crashes with an uncaught `RecursionError` inside recursive `_require_no_lone_surrogates` (alongside `#16`'s table-splitter and Ring-0 dict-key/set items). Rebasing once `#16` switches `_require_no_lone_surrogates` to an iterative bounded walk will clear that cleanly.
```

---

## 4. `Foundation-0/aletheia#19` (`a4b6f884`) — Draft PR -> Helpful `COMMENT`

```markdown
## Clean-Room Draft Feedback (`a4b6f8848599b58c8e2b8ca1e917358cd50aa5af`)

Really strong direction — machine-checking prose-to-artifact claims across `aletheia` and `cave-expedition` directly attacks the cross-document drift blind spot (converging neatly with structured claim-to-witness binding checks). All `18/18` tests in `tests/test_twin_check.py` pass across `-B`, `-O -B`, and `-B -W error`, `aletheia/twin_check.py`, `aletheia/cli.py`, `spec/twin_contract.json`, `tests/test_twin_check.py`, and `.github/workflows/aletheia-ci.yml` pass `aletheia audit-check --strict-ancestors --safety-scan`, and `git merge-tree` against `main @ 66fc0231` is clean (`RC=0`).

Five live-confirmed findings (explaining both currently failing CI jobs plus three hardening items in `twin_check.py`) to address before marking Ready:

1. **Why `verify-r4-r5` CI is currently failing (`tests/test_aletheia_cli.py:1170`):** Adding a second `python3 -m pip install --no-deps .` step to `.github/workflows/aletheia-ci.yml:78` trips `test_15_ci_install_step_needs_no_preinstalled_setuptools`, which asserts `len(install_lines) == 1` (observed in CI run `45085530380`). Relaxing `test_15` to assert `len(install_lines) >= 1` and checking `--no-deps` on every install line fixes `verify-r4-r5` immediately.
2. **Workflow permissions & stale contract state (`.github/workflows/aletheia-ci.yml:64-87`, `spec/twin_contract.json:205-211`):**
   - `github-advanced-security[bot]` flagged missing `permissions: contents: read` on the `twin-coherence` job (`L87`).
   - `spec/twin_contract.json:205-211` still lists `Foundation-0/aletheia#14` as `pending`, even though `#14` is now merged into `main`.
   - `twin-coherence` currently fails CI (`exit 1`) against live `Foundation-0/cave-expedition@main` because `cave.seam_count_consistent` and `cave.readme_verified_claim_consistent` (`AUDIT-001`, `AUDIT-003`) are live drifts on `cave`'s `main` without `pending` entries. Either track those with their clearing PRs in `spec/twin_contract.json` or wait for `cave`'s doc fixes to merge before making `twin-coherence` a required gate.
3. **Raw `json.loads` in `_read_json` (`aletheia/twin_check.py:126-131`):** `twin_check.py:25` already imports `load_strict_json_file` for the contract, but `_read_json` calls raw `json.loads(text)` for repo JSON files (`frontier_seams.json`, `entry_points.json`). Live probe confirmed `{"a": 1, "a": 2, "b": NaN}` is silently accepted as `{'a': 2, 'b': nan}`. Switching `_read_json` to `parse_strict_json_text(text)` aligns it with `strict_io`.
4. **Ledger row splitting and unanchored verdict regex (`aletheia/twin_check.py:49-50, 139-145, 184`):**
   - `_UNESCAPED_PIPE = re.compile(r"(?<!\\)\|")` splits pipes inside `$a|b$` math spans (shifting columns on `AUDIT-005`-style rows so `_ledger_rows` returns `verdict: ''`).
   - `_VERDICT = re.compile(r"FALSIFIED|PARTIAL|VERIFIED")` has no word boundary, so a row with verdict `UNVERIFIED` live-reproduces as `verdict: 'VERIFIED'`.
   Reusing the hardened table splitter and whole-token verdict matching from `aletheia/audit_check.py` closes both.
5. **Symlink follow in `_read_text` (`aletheia/twin_check.py:112-123`):** `_read_text` uses `path.is_file()` + `path.read_bytes()` with no symlink check (live probe confirmed a symlinked `README.md -> outside.txt` reads `OUTSIDE_SECRET\n`) and no `O_NONBLOCK` regular-file check. Checking `os.lstat` / `_symlink_offenders` (or sharing PR `#17`'s `_read_regular_bytes`) keeps `twin-check` consistent with `aletheia`'s symlink hardening.
```
