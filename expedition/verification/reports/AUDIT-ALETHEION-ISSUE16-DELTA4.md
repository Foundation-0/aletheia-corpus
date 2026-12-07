# External & Deterministic Delta-4 Audit — `aletheion#16` Path & Receipt Guards (`#4079`)

- **Timestamp (UTC):** `2026-11-26T18:50:00Z`
- **Target Repo & Commit:** `publish/aletheion-issue16-path-guards` (`fix/issue-16-path-and-receipt-guards @ c709cfc3f658f498eaa3e4dab4d0c0c820b3a695`, `+1` off `origin/main @ 6453ed0457b7`, `7` files)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - External collaborator: `claude 2.1.332` (`--tools "Read,Grep,Glob"`, `10,777 B` read-only static audit — disjoint family from prior `#4033` external run)
  - Independent local deterministic & adversarial verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`): `git merge-tree`, `aletheia audit-check --strict-ancestors`, `3× -I`, R5 suite, `bash -n`, and live bundle/CLI/JSON/HTML probes
- **Verdict:** **`NEEDS-FIX`**

---

## 1. Audited Artifact SHA-256 Manifest (`7` Files)

| File | SHA-256 |
|---|---|
| `bin/aletheion_exoskeleton_plugins.py` | `7f01e0ab588e9e174509e5cc8eaff1a47237ef9a86c29ab8800b849bb07b7eaa` |
| `bin/aletheion_hysteresis_governor.py` | `587b9e9dbb228bcfde2a88fba5f73825933e98c2c27b4edd20fb560153b6cdae` |
| `bin/hyperspheric-hud.py` | `6cce55add3e70984f215ebe760bab00c5866f94666b09ca7ae2f9fd9b79ee7c3` |
| `bin/restore-and-verify.sh` | `86801815dc817e1dfed1d5773306847eb9b88c530e6a00dc297016ca9ca696d2` |
| `docs/HYPERSPHERIC_EXOSKELETON.md` | `faa508f7b7ebb3793b506623ed0cfbbe2dc2aaa84bbed25798a0bc8565c45bcf` |
| `docs/index.html` | `d3e83c744a6d1b36cd1d302120ac65443738cad3c619e983402ab9290a999410` |
| `tests/test_hyperspheric_exoskeleton_r5.py` | `1a803b6228bc07bfdf6cbf9559320a28422ec7238e0824c899e3a74b34c956b0` |

---

## 2. Deterministic & Baseline Verification Gates (`PASS` Baseline)

| Gate | Result | Evidence |
|---|---|---|
| `git merge-tree --write-tree origin/main HEAD` | **`PASS`** | `MERGE_TREE=0` |
| `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded` | **`PASS`** | `status: PASS`, `passed: True` |
| `bash -n bin/restore-and-verify.sh` & `3× -I --help` (`4` scripts) | **`PASS`** | `BASH_N=0`; `RC=0` across `-I -B`, `-I -O -B`, `-I -B -W error` for `verify_epistemic_integrity.py`, `governor`, `hud`, `plugins` |
| `python3 -I -B tests/test_hyperspheric_exoskeleton_r5.py` | **`PASS`** | `Ran 8 tests in 3.608s` -> `OK` |
| Closed prior findings (verified live) | **`VERIFIED`** | Pre-verify ordering prevents target creation on mismatched `MIGRATION_SHA256SUMS`; `_loads_strict_json` rejects `NaN` (`[NON_FINITE_JSON]`), `Infinity`, `1.5` (`[FLOAT_FORBIDDEN]`), and duplicate keys (`[DUPLICATE_JSON_KEY]`) across `plug`/`gov`/`hud` |

---

## 3. Confirmed Findings (Cross-Family Review + Live Repro)

1. **[MED] Receipt seal fields ignored & unlisted `payload/` files restored unverified (`bin/restore-and-verify.sh:268-275,:333-342`, `bin/verify_epistemic_integrity.py:247-266`):**
   - `restore-and-verify.sh` checks only `cid` inside `MIGRATION_RECEIPT.json` (`manifest_sha256`, `file_count`, `total_bytes`, and `schema` are never verified), and `verify_manifest_sha256` checks only entries listed in `MIGRATION_SHA256SUMS`.
   - **Live Repro:** A bundle carrying forged `MIGRATION_RECEIPT.json` (`schema="WRONG_SCHEMA"`, `manifest_sha256="0"*64`, `file_count=999`, `total_bytes=999999`) AND an unlisted `payload/expedition/unlisted_evil.txt` file **restored `unlisted_evil.txt` onto disk and exited `RC=0`**.

2. **[MED] Pre- vs post-restore verification asymmetry writes partial targets before failing (`bin/restore-and-verify.sh:299-369`, `bin/verify_epistemic_integrity.py:216-227`):**
   - With `--root-dir "${PAYLOAD}"`, `_resolve_manifest_target` returns `root_dir / relpath` before checking `gemini-antigravity-cli/`, `gemini-config/`, or `expedition/` prefixes (`verify_epistemic_integrity.py:216-217`), whereas post-restore verify omits `--root-dir` (`:365-372`).
   - **Live Repro:** Including a valid hash for `badprefix/x.txt` passed pre-restore verification, **`mkdir -p` + `rsync` wrote target files (`target_README_written=True`)**, and then failed post-restore `RC=2` with no rollback.

3. **[MED] Shell invokes raw `--src`/target strings without `--` or `:` / leading-`-` guards (`bin/restore-and-verify.sh:280,:316,:333-342`):**
   - Python preflight checks raw path strings and prints only `CID`, after which `mkdir` and `rsync` reuse unnormalized strings without `--` or local-path guards.
   - **Live Repro:** Passing a valid local relative bundle `--src hostX:bundle` passed preflight, then triggered **`rsync` remote SSH (`RC=255`, `ssh: Could not resolve hostname hostx`)**.

4. **[MED] `docs/index.html` still loads external Google Fonts CDN despite zero-external-CDN posture (`docs/index.html:6,:10-12`):**
   - While Tailwind Play CDN was replaced with inline CSS, lines `:10-12` load `https://fonts.googleapis.com` and `https://fonts.gstatic.com`, explicitly permitted in the CSP meta tag (`:6`), and `:706`/`:2152` retain the stale `4.8 KB` size label.

5. **[LOW] Additional static/live edge gaps (`plugins.py:553-597`, `governor.py:540-622`, `hud.py:296-485`, `restore-and-verify.sh:284-292`, `test_hyperspheric_exoskeleton_r5.py:1732-1746`):**
   - `--dry-run` on tampered `MIGRATION_SHA256SUMS` exits `RC=0` live (`L1_DRY_RUN_TAMPER: RC=0`).
   - All three `_loads_strict_json` implementations rely on CPython's default `4300`-digit integer limit — under `PYTHONINTMAXSTRDIGITS=0`, `4400`-digit integers AND `200`-level nesting pass live (`plug_4400d: ALLOWED`, `gov_4400d: ALLOWED`, `hud_4400d: ALLOWED`, `depth200: ALLOWED`).
   - Character-mode `fh.read(MAX)` cap vs raw bytes; empty bash array expansion under `set -u` on bash < 4.4; SQLite `deserialize()` without `PRAGMA trusted_schema=OFF` / doc vs code mismatch; CSP test checks substring tags rather than Google Fonts hosts or full CSP.

---

## 4. Required Fixes Before Ready

- Enforce `MIGRATION_RECEIPT.json` (`schema`, `manifest_sha256`, `file_count`, `total_bytes`) and reject unlisted `payload/` files; align pre-restore and post-restore prefix/exclusion rules.
- Return/use resolved absolute paths from preflight, pass `--` before paths to `mkdir`/`rsync`, and reject relative paths starting with `-` or containing `:` (`./` prefix for local paths).
- Self-host or remove the remaining Google Fonts CDN `<link>`/CSP hosts in `docs/index.html` (`:6,:10-12`), update stale `4.8 KB` metadata (`:706,:2152`), and add explicit `parse_int` digit/depth caps to `_loads_strict_json`.
