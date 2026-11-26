# External & Deterministic Delta-3 Audit Report — `AUDIT-ALETHEION-ISSUE16-DELTA3`

- **Audit ID / Queue Item:** `AUDIT-ALETHEION-ISSUE16-DELTA3` (`#4033`)
- **Repository / Branch / Commit:** `publish/aletheion-issue16-path-guards` (`fix/issue-16-path-and-receipt-guards`, `HEAD = 13d6d0831c445e54b06527e6859d470d3b3dec84`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T18:04:00Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only external review via **`hermes v0.23.4` (`-t file --ignore-rules --source tool --max-turns 20`)** (`5,500 B`), with every finding cross-checked against `bin/restore-and-verify.sh`, `bin/aletheion_exoskeleton_plugins.py`, `bin/hyperspheric-hud.py`, `docs/HYPERSPHERIC_EXOSKELETON.md`, `docs/index.html`, and `tests/test_hyperspheric_exoskeleton_r5.py`, plus live deterministic `aletheia audit-check`, `7/7` R5 tests, `NaN` JSON injection probes, and tampered-bundle `restore-and-verify.sh` reproduction (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`8` Files Changed vs `origin/main`)

| File | SHA-256 |
|---|---|
| `bin/aletheion_exoskeleton_plugins.py` | `14c148de1b24da63a33b5a3ec4897bd3e5741272e1fb46626e25b0b9474ba4ab` |
| `bin/aletheion_hysteresis_governor.py` | `0f66c3b172f88779d63a9b7942d25141450314a18032b559a6c166b1f30e3aac` |
| `bin/hyperspheric-hud.py` | `7b5c349bace3e22c297844a7179fa8bbb3f7010289412317fdf63c89570040ff` |
| `bin/restore-and-verify.sh` | `f7f10baae29aef135a4803351eaf2e30f78d65bbb2277ad7a2fa9259a48384bd` |
| `docs/.nojekyll` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `docs/HYPERSPHERIC_EXOSKELETON.md` | `faa508f7b7ebb3793b506623ed0cfbbe2dc2aaa84bbed25798a0bc8565c45bcf` |
| `docs/index.html` | `7ae0444952ada73b850b5ad381723e6b23a12afc6484aef34faa1cf79246a4bc` |
| `tests/test_hyperspheric_exoskeleton_r5.py` | `1b883b2aafd5eba0ece96e44a40a7e367bea6ffc0c013ac01aa63379b9c8bde1` |

---

## 2. Deterministic & Security Gate Results

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0`.
- **Tests (`python3 -I -B tests/test_hyperspheric_exoskeleton_r5.py`):** `Ran 7 tests in 0.916s — OK`.
- **Hygiene & Safety Scan (`aletheia audit-check . --strict-ancestors --safety-scan --strict-unseeded --scripts ...`):** `PASS` (`leak_count = 0`, `safety_findings_count = 0`, `r4_scripts_passed = 4`; `PASS` under `--strict-ancestors` on the publish checkout).
- **Verified Positives:** DOM XSS sinks in `docs/index.html` are clean (hardcoded arrays only; `#atlas-search` filters only); `bin/restore-and-verify.sh` enables `set -euo pipefail`, quotes variables cleanly, and refuses symlinked `presence` dirs (`:138-157`); Python `dir_fd` `O_DIRECTORY | O_NOFOLLOW` + `O_NOFOLLOW | O_NONBLOCK` + `S_ISREG` + `fsync`/`os.replace` atomics and size caps are consistently applied in `_check_safe_path` / `aletheion_hysteresis_governor.py`.

---

## 3. Blocking Findings (External Audit + Live Reproductions)

### Finding 1 (HIGH): `bin/restore-and-verify.sh` Overwrites Target Directories BEFORE Verification (`MIGRATION_SHA256SUMS` Unchecked Pre-Restore)
- **Locations:** `bin/restore-and-verify.sh:110-136` vs `:160-167`; `docs/index.html:2177-2178`
- **Live Reproduction & Mechanics:**
  1. `bin/restore-and-verify.sh` executes `mkdir -p` (`:110`) and three `rsync -a` writes (`:127-136`) into `${TARGET_AG}`, `${TARGET_CFG}`, and `${EXPEDITION_DIR}` **before** invoking `verify_epistemic_integrity.py --manifest "${MANIFEST}"` (`:160-167`), and never validates `MIGRATION_SHA256SUMS` pre-restore (contrary to `docs/index.html:2177-2178` `"Cryptographic bundle hash matched pre-freeze seal"` / `"Verifying archive cryptographic seal... MATCH"` before hydrating).
  2. Live reproduction with a tampered bundle (`deadbeef...` vs `TAMPER.txt` containing `'pwned_before_verify'`) exited **`RC=2`**, while **leaving `TAMPER.txt` written into the target `--expedition-dir` (`'pwned_before_verify'`)**.

### Finding 2 (MED): `bin/restore-and-verify.sh` Symlink & Receipt Validation Gaps
- **Locations:** `bin/restore-and-verify.sh:81-96, :98-99, :110, :127-140`
- **Details:**
  1. Only `${TARGET_AG}/presence` is checked for symlinks (`-L` at `:140`). `${GEMINI_DIR}`, `${TARGET_AG}`, `${TARGET_CFG}`, and `${EXPEDITION_DIR}` are passed directly to `mkdir -p`/`rsync -a` without canonicalization or symlink guards, and `rsync -a` (`-l`) preserves symlinks inside the restored payload (`--no-links` / `--safe-links` absent).
  2. Auto-detecting `cid` (`:81-91`) uses bare `json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))` (`:85`) without symlink/`O_NOFOLLOW`/size/depth/schema checks and accepts any non-empty `str` (`:86-87`); when `--cid` is passed manually, `MIGRATION_RECEIPT.json` is skipped entirely.

### Finding 3 (MED): `_load_json` (`plugins`) & `_load_json_file` (`hud`) Accept `NaN`/`Infinity`/Dup Keys; `org_counts` Values Unchecked
- **Locations:** `bin/aletheion_exoskeleton_plugins.py:566`; `bin/hyperspheric-hud.py:304-311, :701-707`
- **Live Reproduction & Mechanics:**
  1. Unlike `aletheion_hysteresis_governor.py` (`validate_governor_certificate`), both `plugins._load_json` (`:566`) and `hud._load_json_file` (`:704`) call bare `json.loads(...)` with neither `parse_constant` (`NaN`/`Infinity`) nor `object_pairs_hook` rejection. Live probes returned **`{'x': nan}`** on both loaders (`_load_json(fp)` and `_load_json_file(fp, "t")`).
  2. In `summarize_epistemic_web_index` (`hud.py:304-311`), `org_counts` is checked only as a non-empty `dict` (`:307`) with no type validation on its values (unlike `bridge_matrix` at `:316`).

### Finding 4 (LOW): `docs/index.html` CDN SRI/CSP & Prose Consistency with `TEMPERATURE_AND_CHATTER_ONLY`
- **Locations:** `docs/index.html:9-14, :1566, :1753, :2018, :2034, :2068`; `docs/HYPERSPHERIC_EXOSKELETON.md:5`
- **Details:**
  1. `docs/index.html:9-14` loads `cdn.tailwindcss.com` and Google Fonts without `integrity=` or a `<meta http-equiv="Content-Security-Policy">`.
  2. Alongside `docs/HYPERSPHERIC_EXOSKELETON.md:5`'s `TEMPERATURE_AND_CHATTER_ONLY` scope statement, `docs/index.html` retains `"OLED power guard"` (`:1566`), `"ALERT MODE · FAN & POWER CAP"` (`:1753`), `"every watt"` (`:2018`), `"additional wattage"` (`:2034`), and `SmoothClamp(P_OLED, P_SM86)` (`:2068`).
