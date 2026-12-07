# External & Deterministic Delta-2 Audit — `quotient-lp-bounds` Time-Cut Duality (`#4082`)

- **Timestamp (UTC):** `2026-11-26T19:02:00Z`
- **Target Repo / Branch / Commit:** `publish/quotient-lp-bounds-timecut-duality` (`feat/cleanroom-timecut-lp-duality-lean4 @ d97b6be79b78a33f5f3998ae86812d9174daf01f`)
- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` -> `RC=0`
- **External Auditor Provenance:** `hermes v0.23.4` (`-t file` static read-only audit of all `9` branch files; zero prompt leakage of model/harness identity), cross-checked with independent live execution, AST/I/O exploit probes, and deterministic gates under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`.
- **Verdict:** **`NEEDS-FIX`** (`1 HIGH`, `4 MED`, `4 LOW` after live verification)

---

## 1. Audited Manifest (`9` Files at `d97b6be79b78a33f5f3998ae86812d9174daf01f`)

| File | SHA-256 |
|---|---|
| `timecut_duality/README.md` | `e051ac82692d878acfc10d3c6f269bacc06820d63561b2d185a505a22340a7d3` |
| `timecut_duality/lean/AxiomAudit.lean` | `67bf4fd74ead82790d2072b68f81b7e5a801a2bc1fed70c336d8d29ee26ddf04` |
| `timecut_duality/lean/CleanRoomTimeCutDuality.lean` | `63b1d4995dffd148c3973719b29f4f0cff72b137f4cc9744f4fd29558499cb05` |
| `timecut_duality/lean/lake-manifest.json` | `6b8f8f994fad868af7aebe620a2431332757369d66d84988a6b592b1c1b08edc` |
| `timecut_duality/lean/lakefile.toml` | `73f9d0f11938a8bcd6c303c9f6c5f2f4f3b35f326c3030c5939587ca965f2e09` |
| `timecut_duality/lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `timecut_duality/test_timecut_duality_r5.py` | `4df56dffdb79c6a5b8f5e9b00c519b3f706e707e46a021135e00dc3e29a5eb33` |
| `timecut_duality/timecut_duality_certificate.json` | `e01e5928d1bf81553dc145210e63fed679218ae77341e0e4c1e2ee744d78dc96` |
| `timecut_duality/verify_timecut_duality.py` | `2364f075e079de3a9e8302afcb8532c30ea95f61d5ffc1183fb865f404cabad2` |

## 2. Deterministic Gates

| Gate | Command / Scope | Observed Result |
|---|---|---|
| `aletheia audit-check` | `audit-check timecut_duality --lean-audit --allow-project-import CleanRoomTimeCutDuality --strict-ancestors --safety-scan --strict-unseeded --scripts verify_timecut_duality.py test_timecut_duality_r5.py` | **`PASS`** (`passed: True`) |
| `3× -I --check` | `-I -B`, `-I -O -B`, `-I -B -W error` on `verify_timecut_duality.py --check` | **Bit-identical** (`a6fd627cc4d926ab529ec48a8706ce45b9de626aaef2c8fecdf9acb74f62866e` ×3) |
| R5 Test Suite | `python3 -I -B timecut_duality/test_timecut_duality_r5.py` | **`11/11 OK`** (`50.905s` / `57.499s`) |
| Cold `--live-lean` | `python3 -I -B timecut_duality/verify_timecut_duality.py --live-lean` | **Failed (`MED`)**: unhandled `subprocess.TimeoutExpired` (`180s`) traceback at `verify_timecut_duality.py:1232` (`leanchecker --fresh CleanRoomTimeCutDuality`) |
| Git Mergeability | `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** |

## 3. Verified Scope Alignment & Digest Closure (`PASS`)

- External static audit (`hermes v0.23.4`) confirmed exact alignment across `README.md` (`:11,:15-24,:26-34,:68`), `CleanRoomTimeCutDuality.lean` (`30` `theorem` declarations, matching `AxiomAudit.lean:8-37` and `EXPECTED_30_THEOREMS` at `verify_timecut_duality.py:120-151`), zero external imports (`AxiomAudit.lean:6` imports only `CleanRoomTimeCutDuality`), zero `Classical`/`sorry`/`bv_decide`/`native_decide`/`set_option`/`unsafe`/`admit` outside comments, and exact match of `witnessTree18_attains_35`, `eight_bank_diophantine_sublinearity`, `five_clause_gadget_exact_multiplicity`, `universal_laminar_tree_upper_bound`, and `universal_weak_duality`.
- All `7` SHA-256 digests tabulated in `README.md:40-46` match `timecut_duality_certificate.json` and the live `sha256sum` measurements on disk (`67bf4fd7...`, `63b1d499...`, `6b8f8f99...`, `73f9d0f1...`, `582a63f8...`, `payload_sha256`, `certificate_sha256`).
- **Low Attribution Nit:** `README.md:16` attributes the general adjacent-rectangle domination implication solely to `balanced_core_dualMass_le`, omitting the companion steps `balanced_core_charge_eq` and (for `N=18`) `dual18_covers_every_valid_rect18`.

## 4. Blocking Findings (`HIGH` + `MED`, Live-Reproduced)

### F1 (`HIGH`) — Two-Step `type(...)` Call Bypasses `verify_pure_q_source_ast` (`verify_timecut_duality.py:66-91, 430-445`)
- **Mechanism:** `type` is excluded from `FORBIDDEN_BARE_NAMES` (`:70-91`, used internally at `:66`), and the `ast.Call` check (`:430-445`) only inspects `isinstance(node.func, ast.Attribute) and node.func.attr == "Fraction"`. An outer call whose `func` is itself `ast.Call` (`type(fractions.Fraction(1, 1))('1.5')`) is ignored.
- **Live Repro:** `verify_pure_q_source_ast("import fractions\nx = type(fractions.Fraction(1, 1))('1.5')\n")` **PASSED (`None`)**, reopening string/float `Fraction` construction. (`fractions.Fraction(1, 2).__class__('1.5')` is correctly rejected by the dunder-attr rule at `:403-405`.)

### F2 (`MED`) — Unrestricted `json.loads` Allows Default `float` Parsing (`verify_timecut_duality.py:47-64, 93-110, 402-445`)
- **Mechanism:** `json` is allowlisted in `ALLOWED_STDLIB_IMPORTS`, while attribute/call validation (`:402-445`) restricts only `math` and `fractions`. Neither `json.loads('1.5', parse_float=None)` nor `json.loads('1.5')` is blocked.
- **Live Repro:** Both `import json\nx = json.loads('1.5', parse_float=None)` and `import json\nx = json.loads('1.5')` **PASSED** `verify_pure_q_source_ast` (`None`), permitting runtime `float` creation inside AST-audited code.

### F3 (`MED`) — Leaf-Only Symlink Check Accepts Grandparent Symlinks & Lacks `O_NOFOLLOW` / `O_NONBLOCK` (`:21-34, 304-307, 1086-1091, 1611-1613`)
- **Mechanism:** The verifier does not import `os` (`:21-34`). `require_not_symlink` (`:304-307`) checks only `not path.is_symlink()` on the final path component before `.is_file()` and `.read_bytes()` (`:1611-1613`, `:1087-1089`).
- **Live Repro:** Passing `--cert-path <symlink_dir>/c.json` returned **`PASS` (`RC=0`)** because ancestor components are never checked. While a resting FIFO is statically rejected as non-file via `.is_file()` (`stat`), the `is_file()` -> `read_bytes()` gap lacks `O_NOFOLLOW | O_NONBLOCK` / `dir_fd` anchoring, leaving a TOCTOU swap window for leaf symlinks or FIFOs.

### F4 (`MED`) — Unbounded File Reads Can Raise Uncaught `MemoryError` (`:1089, 1474, 1613, 1667-1681`)
- **Mechanism:** `cert_path.read_bytes()` (`:1613`), Lean `fpath.read_bytes()` (`:1089`), and `SELF_SOURCE_PATH.read_text()` (`:1474`) read unboundedly with no byte cap. `main()` (`:1667-1681`) catches only `(ValueError, OSError, RecursionError)`, so `MemoryError` escapes as an unhandled traceback rather than `RC=2`.

### F5 (`MED`) — Cold `--live-lean` Leaves `subprocess.TimeoutExpired` Uncaught (`:1218-1275, 1655-1681`)
- **Mechanism:** `verify_lean_package_live` invokes `subprocess.run(..., timeout=180)` (`:1218-1271`), and `subprocess.TimeoutExpired` inherits from `subprocess.SubprocessError`, **not** `OSError`. `main()` (`:1667-1681`) does not catch `subprocess.SubprocessError` or `TimeoutExpired`.
- **Live Repro:** Running `python3 -I -B timecut_duality/verify_timecut_duality.py --live-lean` under concurrent CPU load hit `TimeoutExpired` after `180s` at `:1232` (`leanchecker --fresh CleanRoomTimeCutDuality`) and exited with a full Python traceback instead of structured `RC=2`.

## 5. Non-Blocking `LOW` Notes

1. `verify_pure_q_source_ast` leaves `ast.Mod` allowed (`%.2f` string formatting `'%.2f' % (1,)` passes statically, though not a float source on integer operands; integer `%` is used at `:763,:799,:800`).
2. `_check_json_depth` (`:267-288`) runs *after* `json.loads`; inputs at `34` and `1500` levels cleanly raised `ValueError: JSON nesting depth exceeds 32`, while deeper pathological nesting that trips Python's C stack (`RecursionError`) falls into the generic `"filesystem or recursion error"` `RC=2` handler without the specific diagnostic.
3. Closed stdout (`QLP_STDOUT_EPIPE`) and closed stderr (`QLP_STDERR_EPIPE`) exit `RC=120` via interpreter exit-flush `BrokenPipeError` / silenced diagnostics.
4. `SELF_SOURCE_PATH.read_text()` (`:1474`) audits on-disk source text rather than running bytecode (and omits bounded/nofollow reading).
