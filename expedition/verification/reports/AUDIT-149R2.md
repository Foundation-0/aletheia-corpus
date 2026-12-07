# Independent Clean-Room R2 Sign-Off Report: `AUDIT-149R2` (`Track S49` R2 & `Moissanite-Labs/siliquant` Staged Ready PR)

- **Audit ID:** `AUDIT-149R2`
- **Targets Audited:**
  - Staged `Moissanite-Labs/siliquant` Ready PR: `publish/siliquant-s49-rtx3080-a16/` (branch `studies/rtx3080-siliquant-a16`, `HEAD = ff6c4c3e27fde2a30f714e0ad650814ed9029a8b`, parent `origin/main @ ed5fbd540e8fd4332aff333e40d6e3f5a6554e7e`, tree `4c78738961bdc600138cad4e022dbccc1b666034`, DCO `1/1`, strictly additive `+6,092 / -0` across `10` files in `studies/rtx3080-siliquant-a16/`)
  - Source track cross-check: `track-s49-rtx3080-siliquant-a16-cuda-tomography/` (`5/5` frozen core files `cmp -s` bit-identical!)
- **Auditor:** `session-cartographer` (zero shared code with target; executed strictly inside isolated `0o700` snap `sc-audit149r2`, deleted post-audit `SNAP_EXISTS=NO`; both source repos strictly untouched: `STAGE_HEAD=ff6c4c3e27fde2a30f714e0ad650814ed9029a8b`, `STAGE_DIRTY=0`, `PYC_STAGE=0`, `PYC_TRACK=0`; `0` GitHub pushes; `AUDIT_LOG.md` untouched)
- **Overall Verdict:** **`VERIFIED`** (`0` defects; ALL `4/4` `AUDIT-149` findings `S49-VER-01..04` CLOSED `100.0%` — **cleared for immediate `Moissanite-Labs/siliquant` Ready PR push!**)

---

## 1. Frozen Core & Staged 10-File Manifest Verification

All `5/5` frozen core artifacts from `AUDIT-149` (`oracle.py`, `.cu`, empirical JSON, `0o600` `mlos` Zone-B receipt, and `0o600` certificate `3a3ed2ac...`) verified **`cmp -s` bit-identical** between `track-s49-rtx3080-siliquant-a16-cuda-tomography/` and `studies/rtx3080-siliquant-a16/`. Diffs on the non-frozen files (`audit.py`, `test_r5.py`, `benchmark.py`, `RTX3080_SILIQUANT_A16_REPORT.md`) consist strictly of removing off-PR internal tags for the public PR (`0` off-PR tags in `README.md`, `RTX3080_SILIQUANT_A16_REPORT.md`, `audit.py`, `test_r5.py`, or `benchmark.py`; the only remaining `Track Sxx`/`Portal xx` comments sit inside the two frozen bit-identical files `oracle.py` & `kernels.cu`).

| File (`studies/rtx3080-siliquant-a16/`) | Lines | Bytes | Mode | SHA-256 | Frozen / Manifest Check |
|---|---:|---:|---:|---|---|
| `rtx3080_siliquant_a16_oracle.py` | `630` | `27,362` | `0o644` | `c5a9383a56d970f99f1b2352d2f30ce2aaa779910937dc6f982e07dd7d2cf4de` | `cmp -s` FROZEN + EXACT |
| `rtx3080_siliquant_a16_kernels.cu` | `2,074` | `91,268` | `0o644` | `0bd8df2e79f64ea2bed48c83ee11b6b597b816d458228a0f2420e2b3092f593d` | `cmp -s` FROZEN + EXACT |
| `rtx3080_siliquant_a16_empirical_results.json` | `914` | `28,722` | `0o644` | `62fff8638cae3158fa3394a4c8be24b8827c7251be5c6ebb1d481bc8acbb13dd` | `cmp -s` FROZEN + EXACT |
| `mlos_zone_b_receipt.json` | `91` | `2,627` | `0o600` | `d79ccc851ba80e33fb1b0db21c7eb8998eb1a3563d28e6304be8e1e307f68738` | `cmp -s` FROZEN + EXACT |
| `rtx3080_siliquant_a16_certificate.json` | `1` | `4,136` | `0o600` | `3a3ed2ac2a6bcb59bd215ffe0abc48f5651adffc19c80d620ceb32d7c0dac789` | `cmp -s` FROZEN + EXACT |
| `rtx3080_siliquant_a16_audit.py` | `469` | `19,013` | `0o644` | `9786f8e4bf0a7b4a8daa685e96487327a25e4dd692508b3f9f7a69c4aa4cc7a3` | REPORT & README EXACT |
| `rtx3080_siliquant_a16_benchmark.py` | `916` | `41,064` | `0o644` | `b8ff97bdd9ba8cff172a05b10498404abb2e95f9716b84b620ae8a5514149f3b` | REPORT & README EXACT |
| `test_rtx3080_siliquant_a16_r5.py` | `799` | `40,727` | `0o644` | `aab15f6b837304153c6a68f820a01afc4528c190a25a06b23dc7a1419265a403` | REPORT & README EXACT |
| `RTX3080_SILIQUANT_A16_REPORT.md` | `159` | `21,884` | `0o644` | `d64a1f543ae16bb75d1fbd42a358a323d25998d86993a2543cf4dd3e00d92dfa` | README EXACT (`8/8` table exact) |
| `README.md` | `39` | `4,371` | `0o644` | `863a56681d629ae53b0994e6ed257c35cb0dacac9f4f9113a612e3cc6371e3ff` | `9/9` manifest rows exact |

---

## 2. Independent Closure Verification of All `4/4` `AUDIT-149` Findings (`S49-VER-01..04`)

1. **`S49-VER-01` [HIGH] — CLOSED (`0` Bypasses):**
   - Re-signed `"0": True, "16": True` bool-in-int forgery on `pillar_1_exact_hamming.a16_weight_enumerator`: **REJECTED (`SCHEMA_TYPE_MISMATCH`)** under both `verify_certificate_payload(..., full_replay=False)` and direct `secondary_audit_payload`.
   - Re-signed forged ratios (`hampack_18b_f64_margin=[41,1]`, `hammingindex_72b_f64_margin=[11,1]`, `preenc_over_hammingindex_72b_gemv_speedup=[999999,1]`): **REJECTED (`INVARIANT_MISMATCH`)** under both `full_replay=False` and `secondary_audit_payload`.
   - Runtime same-value `float` (`2272.0`) and `SubInt`/`SubStr`/`SubDict`/`SubList` subclasses: **ALL REJECTED (`INVALID_VALUE_TYPE`)**; injected extra key: **REJECTED (`SCHEMA_KEY_MISMATCH`)**.
   - Exhaustive re-signed leaf tamper walk across all body leaves: **`131/131` killed (`0` bypasses, `0` raw exceptions)**.
2. **`S49-VER-02` [HIGH] — CLOSED (`0` Crashes / Bypasses):**
   - `ZB09` non-dict roots (`[]`, `"str"`, `123`, `True`, `None`) on both `secondary_audit_payload` and `verify_certificate_payload(..., full_replay=False)`: **ALL REJECTED cleanly (`INVALID_ROOT`)**.
   - CLI `--check` with `"a\x00b"` and `"bad\ud800.json"`: **structured `rc=2` (`INVALID_CLI_PATH`), zero tracebacks**.
   - CLI `--verify-receipts` on empty `{}` JSON receipts: **structured `rc=2` (`RECEIPT_SCHEMA_ERROR`), zero tracebacks**.
   - Nested dicts at depth `65`, `200`, and `2,000` in `parse_strict_certificate_bytes`: **ALL REJECTED (`DEPTH_EXCEEDED`)**.
   - `write_certificate_atomic` with `float("nan")` and `float("inf")`: **REJECTED (`INVALID_VALUE_TYPE`)**, zero output file created; local `_strict_canonical_json_bytes` enforces `allow_nan=False`.
3. **`S49-VER-03` [MED] — CLOSED:**
   - Relative `--check cert.json` from `real_dir` with `PWD=<sym_dir>` symlink ancestor: **REJECTED (`rc=2`, `SYMLINK_FORBIDDEN`)**.
   - Hardlinked targets (`st_nlink == 2`) and scratch `os.mkfifo` targets on both `read_regular_file_bytes` and `write_certificate_atomic`: **ALL REJECTED cleanly**.
   - Verified `fstat(fd).st_nlink == 1` (`TEMP_TAMPERED`) and bounded `EEXIST` retry (`MAX_TMP_RETRIES = 8`) plus `try/except OSError` cleanup on temp unlink in `write_certificate_atomic`.
4. **`S49-VER-04` [LOW] — CLOSED:**
   - Verified `RTX3080_SILIQUANT_A16_REPORT.md:49` states exact `9,002,801,208,229,888 <= 2^53` and `9,143,469,977,108,480 > 2^53` (stale typos absent); all `8/8` report manifest rows and `9/9` README manifest rows match on-disk line counts, byte sizes, and SHA-256 digests identically.

---

## 3. Full Verification, Parity, Fuzzer, Mutation, Repo Checks & Mergeability Receipts

- **4-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`):**
  - `rtx3080_siliquant_a16_audit.py --standalone --json`: `3a3ed2ac2a6bcb59bd215ffe0abc48f5651adffc19c80d620ceb32d7c0dac789` ×4 (`== 0o600` disk cert).
  - `rtx3080_siliquant_a16_audit.py --check rtx3080_siliquant_a16_certificate.json`: `58a7d302...` ×4.
  - `rtx3080_siliquant_a16_audit.py --verify-receipts .`: `53ee8c8a...` ×4.
  - `test_rtx3080_siliquant_a16_r5.py`: **`6/6 OK` ×4**.
- **Live `aletheia mutate --max-mutants 0 --work-root . --add-cwd`:** `oracle.py` **`2/2`** + `audit.py` **`49/49`** = **`51/51` (`100.0%`, `survived=0`, `truncated=False`, `PASS`)**.
- **Whole-File AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`):** `oracle.py` **`92/92`** + `audit.py` **`38/38`** = **`130/130` (`100.0%`, `surv=[]`)**.
- **Upgraded v2.1 4-Surface `zone_b_fuzzer`:** **`25/25 CLI + 19/19 VCD_FR1 + 19/19 VCD_FR0 + 19/19 SEC_DIRECT = 82/82 PASS` (`bypasses=0, crashes=0`)**.
- **Repository Checks (`Moissanite-Labs/siliquant`):** `checks/claim_ledger.py` `RC=0`, `checks/number_trace.py` `RC=0`, `checks/plan_before_data.py` `RC=0` (`0` violations).
- **`aletheia audit-check --strict-ancestors --safety-scan --scripts rtx3080_siliquant_a16_audit.py test_rtx3080_siliquant_a16_r5.py`:** **`PASS`** (`10` files, `2/2` R4, `0` findings, `0` leaks, `0` bare `assert`s, `0` CRLF, `PYC=0`).
- **Read-Only `git merge-tree --write-tree origin/main HEAD`:** **`RC=0`** (`4c78738961bd`).
