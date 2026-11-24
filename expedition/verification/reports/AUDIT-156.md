# AUDIT-156 — Independent Zero-Shared-Code Clean-Room Audit of Track S56 (`CS-24` Mock-Anchor Silicon Divergence Gate)

- **Audit ID:** `AUDIT-156`
- **Target:** Frozen `#1934` `Track S56` (`track-s56-cs24-mock-anchor-silicon-gate/`, Portal 63: `CS-24` *Mock-Anchor Silicon Divergence* Executable Gate, `5` files, `0o600` certificate `26cc2265...`)
- **Auditor:** `verifier` (independent zero-shared-code clean-room audit; zero edits to source directory, zero GitHub writes/pushes)
- **Sandbox:** Isolated `0o700` snapshot `v-audit156` under user cache (deleted cleanly on exit via `trap`; source directory untouched with `5/5` identical SHA-256s and `POST_SRC_PYC=0`)
- **Verdict:** **`VERIFIED`** (`0` blocking defects — **cleared for immediate `Foundation-0/aletheia` v2.2 Ready PR staging!**)

---

## 1. Frozen 5-File Manifest, Permissions & Static Hygiene (`SRC` Unmodified)

| File | Lines | Bytes | Mode | SHA-256 |
|---|---:|---:|---:|---|
| `cs24_mock_anchor_oracle.py` | `687` | `28,633` | `0o644` | `6bcdd4fe9af482d493d7b19340540134a4b7ba7e8b4c426a6be88ddf15437826` |
| `cs24_mock_anchor_audit.py` | `802` | `35,472` | `0o644` | `059ea84ab7cc3d616727534aa7e2beb072c6e3c87b706e94a85eb3ce4aaca533` |
| `test_cs24_mock_anchor_r5.py` | `941` | `46,925` | `0o644` | `f834713b5e6d9c473cb8037dda9555e985f3b585033a8e9c5eda6f065ce9a700` |
| `cs24_mock_anchor_certificate.json` | `1` | `5,837` | `0o600` | `26cc2265d301a6871c618351707ce6e470e6e710d918c5cb8cab42e88fa9ac00` |
| `CS24_MOCK_ANCHOR_REPORT.md` | `116` | `13,010` | `0o644` | `d181c0d8972f10049cf09f2403bb99c135c17201f7c4e6ff3d25f51072ab2d40` |

- **Static AST & Public-PR Hygiene (`3/3` Python files, `5/5` total files):** `0` bare `assert`s, `0` AST floats, `0` `float()` calls, `0` `.isdigit()`, `0` `islink`/`is_symlink`, `0` `random` imports, `0` forbidden `math.*` calls, `0` `secret*` variable names, `0` `/dev/null` references (scratch `os.mkfifo` only), `0` off-PR internal tags (`AUDIT-xxx`/`test_28`/`Portal xx`/`Track Sxx`/`S19c`/`R2-grade`/`Law 4`), `0` CRLF, `0` user-home path leaks, `REPORT_MANIFEST_EXACT=True`, `UMASK_077_TESTS_RC=0` (`OK` under hardened `umask 077`), Darwin `_normalize_darwin_system_prefix` + Linux-guarded `renameat2` already present.
- **Isolated `0o700` `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan --scripts cs24_mock_anchor_audit.py test_cs24_mock_anchor_r5.py`:** **`PASS`** (`5` files scanned, `2/2` R4 scripts passed, `0` ancestor permission findings, `0` safety findings).

---

## 2. Independent Zero-Shared-Code Re-Derivation (`INDEP_ZSC_MATH_FAILS=0`)

- **Canonical Certificate Digests:** Independent `json.dumps(..., sort_keys=True, separators=(",",":"), ensure_ascii=True, allow_nan=False)` recomputes `payload_sha256 = 37ce0870d9a07700fe5ea1f54206e424484dab8e0239074e618528ce22962a25` and `certificate_sha256 = 378a5fe8088c0bf7ba331fddf93b7380d0792f72486dd3243ecf1d3e5fcad4d4` identically.
- **Pillar 1 (`commutator` & `power_roofline`):** All `4/4` witnesses satisfy `v_mock=1, v_silicon=0, commutator_defect=+1, non_commuting=True`, `divergence_rate_q = 1`; exact power cap ratio `110/55 = 2`, BF16 throughput ratio `35031/31880`, exact relative uplift `3151/31880`, and exact half-up `9.8839%`.
- **Pillars 2–4 (`CS-24` Gate Matrix & Contingency):** `4/4` mock-only divergences `DENY`, `3/3` live controls `ALLOW` (independently recomputed `shell_dp3_lua_receipt_sha256 = 6f05ea43...`), `5/5` forged bypasses `DENY`, live runtime float contamination `DENY`, exact `TP=9, TN=3, FP=0, FN=0, total=12`, `sensitivity = specificity = precision = accuracy = 1`.

---

## 3. Exhaustive Tamper, Hostile CLI, Parity, Zone-B Fuzzing & Mutation Receipts (`100.0% PASS`)

- **Exhaustive Re-Signed Schema & Type-Confusion Sweeps (`146` leaves, `24` dicts, `18` lists, `41` containers):**
  - Leaf tamper (`903` non-noop mutations across `full_replay=False` & `secondary_audit_payload`): **`0` accepted, `0` raw crashes**.
  - Extra-key injection across all `24/24` dicts (`FR0` & `SEC`): **`0` accepted, `0` raw crashes**.
  - List-length (`append`/`pop`) tamper across all `18/18` lists (`FR0` & `SEC`): **`0` accepted, `0` raw crashes**.
  - Direct `secondary_audit_payload` runtime `float` (including exact same-value `float(orig)` on every `int` leaf & `NaN`) + `SubInt`/`SubStr`/`SubDict`/`SubList` across all `146` leaves & `41` containers: **`0` accepted, `0` raw crashes**.
- **Hostile CLI Probes (`7/7` clean `rc=2, stdout=""`, `0` tracebacks):** scratch FIFO (`NOT_A_REGULAR_FILE`), `/proc/kallsyms` (`FILE_TOO_LARGE`), `chmod 000` (`FILE_READ_ERROR`), explicit symlink ancestor (`SYMLINK_FORBIDDEN`), `$PWD` symlink ancestor (`SYMLINK_ANCESTOR_FORBIDDEN`), `--check=--json` (`INVALID_PATH_ARG`), and non-UTF8 surrogate arg (`INVALID_UTF8_SURROGATE`).
- **5-Mode Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -B`):**
  - `--standalone --json`: `26cc2265d301a6871c618351707ce6e470e6e710d918c5cb8cab42e88fa9ac00` ×5 (bit-identical to disk `0o600` certificate).
  - `--check`: `9564dd8ff1d277019612e4de3d439c64e83b9416ceb4307d213be2bd68999fe7` ×5.
  - `test_cs24_mock_anchor_r5.py`: **`9/9 OK` ×5** (`~0.26 s`).
- **Upgraded v2.1 4-Surface `zone_b_fuzzer.py`:**
  - `CLI`: **`25/25 PASS`** | `FR1`: **`19/19 PASS`** | `FR0`: **`19/19 PASS`** | `SEC_DIRECT`: **`19/19 PASS`** (**`82/82` total**, `bypasses=0`, `crashes=0`).
- **Live `aletheia v2.0.0 mutate --guards require_ok --max-mutants 0 --work-root . --add-cwd`:**
  - `cs24_mock_anchor_oracle.py`: **`48/48`** (`survived=0`, `truncated=False`, `PASS`).
  - `cs24_mock_anchor_audit.py`: **`87/87`** (`survived=0`, `truncated=False`, `PASS`).
  - **Combined:** **`135/135` (`100.0%`)**.
- **Whole-File AST `BoolOp` Mutation (`OP_SWAP + SUBCOND_DEL`):**
  - `cs24_mock_anchor_oracle.py`: `8` nodes -> **`30/30` (`100.0%`, `survived=[]`)**.
  - `cs24_mock_anchor_audit.py`: `10` nodes -> **`30/30` (`100.0%`, `survived=[]`)**.
  - **Combined:** **`60/60` (`100.0%`)**.

---

## 4. Non-Blocking LOW Hardening Notes (Optional for Future v2.2 Integration)

1. **`evaluate_cs24_mock_anchor_gate` Direct-Call String Hygiene (`cs24_mock_anchor_oracle.py:281-289, 319`):** `evaluate_cs24_mock_anchor_gate` already denies `SubInt`/`SubStr`/`SubList`, runtime `float` (`2.0`), `bool`-in-`int`, Darwin `2 MiB` spoofs, negative VRAM, and `> 4 MiB` baselines, and certificate serialization (`_validate_json_tree`) blocks lone UTF-16 surrogates. When calling `evaluate_cs24_mock_anchor_gate` directly in Python, checking `rec["pci_drm_cuda_witness"]` (and receipt string fields) for NUL bytes and lone UTF-16 surrogates would also deny `"\ud800"` and `"pci\x00bad"` at the gate boundary.
2. **Stale `$PWD` Inode Parity (`cs24_mock_anchor_audit.py:106-132`):** Matching `os.stat(pwd)` `(st_dev, st_ino)` against `os.stat(".")` before walking `$PWD` avoids rejecting a legitimate relative `--check` when a caller inherits a stale unrelated `PWD` env var.
