# External & Deterministic Delta-5 Audit — `aletheion#16` Path & Receipt Guards (`#4164`)

- **Timestamp (UTC):** `2026-11-26T20:57:00Z`
- **Target Repo & Branch / Commit:** `publish/aletheion-issue16-path-guards` (`fix/issue-16-path-and-receipt-guards @ 69362fb63f34744ae9db81cd8586f4b692b9174a`, parent `origin/main @ 6453ed0457b75618fde8f6431a8a2304218cc6f3`, `TREE = 933b00446c5889122ac4267db46ef9cbe041de84`, `git merge-tree --write-tree origin/main HEAD -> RC=0`, `8` changed PR files / `30` total tracked files)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Disjoint External Collaborator (from Delta-3 `vibe`/`mistral-large-4-0` and Delta-4 `claude 2.1.332`): **`hermes v0.23.4`** (`--yolo -t file --ignore-rules`, read-only archive snapshot `/dev/shm/cr_aletheion16_d5`, `6,206 B` / `38` lines, `RC=0`)
  - Independent Local Deterministic & Live Probes (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`): `38/38` changed + tracked SHAs match `aletheion16_delta5_manifest.txt` and repo <-> archive, `bash -n bin/restore-and-verify.sh`, `aletheia audit-check . --strict-ancestors --safety-scan --strict-unseeded` (`30` files), `3× -I` (`8/8` exoskeleton R5, `7/7` shell R5, `--help ×12`), zero Google Fonts CDN check, `PYTHONINTMAXSTRDIGITS=0` (`4400`-digit int / `depth 70` refused `RC=2` across `plug`/`gov`/`hud`), `hostX:bundle` & `-leading` refused `RC=2`, plus live forged `MIGRATION_RECEIPT.json` + unlisted `expedition/unlisted_evil.txt` & `badprefix/x.txt` preflight probes (`RC=2`, zero target creation)
- **Overall Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 2` non-blocking notes in direct `--root-dir` API helper)

---

## 1. Changed File SHA-256 Manifest (`8` Changed vs `origin/main` + `22` Unchanged Tracked Match Repo == Archive)

| Changed File | SHA-256 |
|---|---|
| `bin/aletheion_exoskeleton_plugins.py` | `71f283198e948d660ffd771cab68969b0b0ce6eac60c35870707f67233c95828` |
| `bin/aletheion_hysteresis_governor.py` | `2bd68e86cfa5918704128f306fc27f99f806c306c910c46b459ad386bbcceda0` |
| `bin/hyperspheric-hud.py` | `08fb0ec195e269d5308141d5fb111e11d732afb1f367d0e2dc3aa0758c9dcb8f` |
| `bin/restore-and-verify.sh` | `4bdcdab17368f0d9df67768c0ab817b5f6bbbb14c46fc263d9fcfd3cceceabac` |
| `docs/HYPERSPHERIC_EXOSKELETON.md` | `0ac80fc239fc827309194f85a2fb1e3e58f55bc03293769129dfc5c6a2eba646` |
| `docs/index.html` | `cc7112b418e4c414609169aada5bd6ebe4e9509836f500ce72d88262ac4d2592` |
| `tests/test_aletheia_shell_r5.py` | `57be4ac0cfd7796591200a327c8909095999467f7277fb18287f01e742445cb0` |
| `tests/test_hyperspheric_exoskeleton_r5.py` | `7078236dfa5dd8e9389653fe84f7233af98709883d1bbcd238e27691240d1887` |

*(All `22` remaining tracked files including `bin/verify_epistemic_integrity.py` [`a0fbb9ee...`] match `aletheion16_delta5_manifest.txt` and `/dev/shm/cr_aletheion16_d5` identically.)*

---

## 2. Deterministic & Live Reproduction Matrix (`100% PASS`)

| Gate | Scope / Command | Observed Result |
|---|---|---|
| Git Topology & Hygiene | `git merge-tree --write-tree origin/main HEAD`; `bash -n bin/restore-and-verify.sh`; `aletheia audit-check . --strict-ancestors --safety-scan --strict-unseeded` | **`RC=0`**, `BASH_N=0`, **`PASS`** (`30` files, `0` leaks/bare-asserts/safety/path findings) |
| `3× -I` Suites & `--help` | `python3 {-I -B, -I -O -B, -I -B -W error}` (`test_hyperspheric_exoskeleton_r5.py`, `test_aletheia_shell_r5.py`, `--help ×12`) | **`8/8 OK ×3`**, **`7/7 OK ×3`**, `--help RC=0 ×12` |
| `PYTHONINTMAXSTRDIGITS=0` Probes | `4400`-digit JSON integer & `depth 70` nesting on `plugins`, `governor`, `hud` | All refused **`RC=2`** (`INT_TOO_LONG` / `JSON_DEPTH`) |
| Live Restore Tamper Probes | (1) `hostX:bundle` & `-evil`; (2) forged `MIGRATION_RECEIPT.json` + unlisted `expedition/unlisted_evil.txt`; (3) `badprefix/x.txt` w/ valid receipt; (4) `docs/index.html` CDN check | All tamper probes exited **`RC=2` BEFORE writing targets** (`evil_written=False`, `e2_exists=False`); `NO_GOOGLE_FONTS=OK` |

---

## 3. Closure of Prior Delta-4 Findings (`hermes v0.23.4`, `PASS`)

1. **MED-1 (Full Receipt Seal + Payload Inventory Parity, `NONE`):** `bin/restore-and-verify.sh:381-399` validates `schema` (`aletheia.migration_receipt.v1`), `cid` regex, `manifest_sha256` via `hmac.compare_digest`, `file_count`, and `total_bytes`, matching `bin/freeze-for-migration.sh:222-231`. `inventory_payload_nofol` (`:278-304`) traverses payload via `O_DIRECTORY | O_NOFOLLOW` + `follow_symlinks=False` `stat` and refuses unlisted (`:367-370`) or missing (`:371-373`) payload entries before writing (`R5:1658-1683,:1755-1782`).
2. **MED-2 (Pre/Post Verification Symmetry Without Partial Writes, `NONE`):** Preflight runs at `:79-80,:307-416` strictly before `mkdir` (`:471`), and both pre-restore (`:440-457`, before `--dry-run` exit `:460-468`) and post-restore (`:519-527`) omit `--root-dir` so `verify_epistemic_integrity.py:218-227` enforces identical allowed prefixes (`R5:1623-1645,:1685-1712`).
3. **MED-3 (Canonical Paths & `--` Separators, `NONE`):** `check_safe_path` (`:140-166`) blocks control chars/`//`/leading `-`/colons/`..`/leaf symlinks/forbidden prefixes (`/dev/shm/` carve-out `:135`) and emits canonical paths (`:405-416`), paired with `mkdir -p --` (`:471`) and `rsync ... --` (`:488-497`, `R5:1719-1753`).
4. **MED-4 (Zero External CDN + Size Metadata, `NONE`):** `docs/index.html:6,:9-10` uses strict CSP (`font-src 'self'`, `connect-src 'none'`, zero `fonts.googleapis.com`/`fonts.gstatic.com`/`cdn.tailwindcss.com`) and accurate `19.9 KB` size label (`:701-702,:2147` vs `19,898 B`, asserted `R5:1850-1853`).
5. **LOWs & Py3.11 Depth/Digit Parity (`NONE` + `2 LOW`):** `--dry-run` pre-verifies (`:445-468`); `64`-digit/`64`-depth + `RecursionError -> JSON_DEPTH`, binary reads, `${arr[@]+"${arr[@]}"}` under `set -u`, and `PRAGMA trusted_schema = OFF` before `conn.deserialize()` (`hyperspheric-hud.py:511-513`, doc `:7,:18`) all verified. Non-blocking **`2 LOW`** notes in `bin/verify_epistemic_integrity.py` when `--root-dir` is passed directly (`:216-217` skips `ALLOWED_MANIFEST_PREFIXES`; `:230-267` lacks unlisted-file inverse scan — unused by `restore-and-verify.sh`).

---

## 4. Verdict

**`PASS`** — All `4` Delta-4 MED findings and LOW/Py3.11 gaps are closed and live-verified across `hermes v0.23.4` disjoint external audit (`HIGH 0 · MED 0 · LOW 2`), `3× -I` suites, `PYTHONINTMAXSTRDIGITS=0`, live forged-receipt/unlisted/`badprefix`/`hostX:`/`-leading` refusal probes (`RC=2`, zero writes), and `audit-check PASS` (`merge-tree RC=0`). Cleared to push/ship PR.
