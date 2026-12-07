# AUDIT-149B — Independent Clean-Room Audit of Frozen Track S49b (Live Real-Weight Open LLM `Qwen2.5-0.5B` & `SmolLM2-360M` RTX 3080 `sm_86` `A_16` / `Block-H2` / `H_16` / `E8_Had` Evaluation & CUDA Transcode Serving)

- **Audit ID:** `AUDIT-149B`
- **Auditor:** `gravity-probe` (independent zero-shared-code clean-room audit; executed exclusively inside isolated `0o700` snap)
- **Target:** Frozen `Track S49b` (`track-s49b-rtx3080-live-llm-a16-eval/`, `9` files; `measured_live_model_weights: true`)
- **Pinned Certificate (`rtx3080_live_llm_certificate.json`, `0o600`, `4,027` B):**
  - File SHA-256: `44aa3ea84bcedc9b81f125708dc9da105ce80e1fe469636947d14cf9cadc22bb`
  - `certificate_sha256`: `10cb2b78b00f7473e1f5a0927c79f9ed243688995b0968c2ce38ce412ca05da0`
- **Verdict:** **`VERIFIED`** (`0` blocking defects; `0` mathematical, hardware, provenance, schema, concurrency, or mutation errors; all `4/4` `S49-VER-01..04` defects from `Track S49` absent/closed; `3` non-blocking LOW staging notes logged in Section 4 for public `Moissanite-Labs/siliquant` PR preparation).

---

## 1. Frozen 9-File Manifest, On-Disk Provenance Pins & `audit-check`

| File | Lines | Bytes | Mode | Exact SHA-256 | Report Manifest Match |
| :--- | ---: | ---: | :---: | :--- | :---: |
| `rtx3080_live_llm_transcode_kernels.cu` | `970` | `44,640` | `0o644` | `b83b0a2a517eafb17c747e851b76f68fe4bd7457a0db90a5879f4ce9bf7fb36e` | EXACT |
| `rtx3080_live_llm_eval.py` | `991` | `42,101` | `0o644` | `54a875e95128a7fe4d3640f011cc6305d5da9e5bd97c34f274e6b787ccf3a028` | EXACT |
| `rtx3080_live_llm_empirical_results.json` | `959` | `30,089` | `0o644` | `42ad90b1ddfba30d3d99b9d0a7a624770192b084dbe86b1e51c3a747cb7181e7` | EXACT |
| `mlos_zone_b_receipt.json` | `91` | `2,629` | `0o600` | `5f9710c7bb200a4d399dea7c375b802cd69dca92f439f68258ef302549014b15` | EXACT |
| `rtx3080_live_llm_oracle.py` | `510` | `23,436` | `0o644` | `25d176187529b69c9a15249fc9a15345a247d90ccf448018ecfd2ac33d656523` | EXACT |
| `rtx3080_live_llm_audit.py` | `450` | `17,811` | `0o644` | `d144ffe91265fd87fb9617168a7784e6fac6f0c785c7b7d94432c4d0b847b67d` | EXACT |
| `rtx3080_live_llm_certificate.json` | `1` | `4,027` | `0o600` | `44aa3ea84bcedc9b81f125708dc9da105ce80e1fe469636947d14cf9cadc22bb` | EXACT |
| `test_rtx3080_live_llm_r5.py` | `709` | `37,513` | `0o644` | `7bb0e7f31cc8ce1a8b227137094c5e7b7e9c7760e173d212a7855d015ca329c0` | EXACT |
| `RTX3080_LIVE_LLM_A16_REPORT.md` | `156` | `21,815` | `0o644` | `5eaf561d04b58bf66430798854dcdee20f8245586aed3530eb7c5af566ef881a` | *(self)* |

- **Independent Live On-Disk Model & Corpus SHA-256 Pin Verification (`7/7` EXACT):**
  - `Qwen/Qwen2.5-0.5B` `model.safetensors` (`988,097,824` B, rev `060db649...`): `88c142557820ccad55bb59756bfcfcf891de9cc6202816bd346445188a0ed342` (**EXACT**).
  - `Qwen/Qwen2.5-0.5B` `tokenizer.json` (`7,031,645` B): `c0382117ea329cdf097041132f6d735924b697924d6f6fc3945713e96ce87539` (**EXACT**).
  - `HuggingFaceTB/SmolLM2-360M` `model.safetensors` (`723,674,912` B, rev `f8027fd0...`): `7aaff6661428bed033abba9522bec81938678642cca3181fe752b6ca9e1e540f` (**EXACT**).
  - `HuggingFaceTB/SmolLM2-360M` `tokenizer.json` (`2,104,556` B): `9ca9acddb6525a194ec8ac7a87f24fbba7232a9a15ffa1af0c1224fcd888e47c` (**EXACT**).
  - `wikitext2_val.txt` (`1,146,708` B): `93abc2e0cd803097893a176fd0de13e75c77a1414c5e64af7bbcf705068938c5` (**EXACT**).
  - `wikitext2_test.txt` (`1,290,546` B): `430983e5a711fbc4c6576edffecacf47ff23d58f62f3923d2386d798e0a794c9` (**EXACT**).
  - `python_stdlib_sha256` (`6` modules under `aletheia-py` CPython 3.12.16): `fe8ff0f94937ebd41e55f9880dd19bbaa4bbeadec791a6544bbafcb9cd2ee609` (**EXACT**).
- **Ring-0 `mlos_zone_b_receipt.json` (`0o600`):** Independently recomputed `receipt_sha256 = 20735cb7c5f65ad548b029d747565951b3cd21632fb559dd0185722ddfce75fe` (**EXACT MATCH**); confirmed `clean_hardware_run=true`, `anomalies=[]`, `determinism_zone="B"`, `exit_code=0`, `duration_ms=307043.442`, `graphics_processes=[]`, `linux_kmd_baseline_vram_mib=2`, `pstate="P0"`, `6001 MHz` GDDR6, `1710 MHz` SM, `64 °C`.
- **Live `aletheia audit-check --strict-ancestors --safety-scan --scripts rtx3080_live_llm_audit.py test_rtx3080_live_llm_r5.py`:** **`PASS`** (`9` files scanned, `2/2` R4 scripts bit-identical, `0` safety findings, `0` ancestor permission findings, `0` bare `assert`s, `0` leaks, `0` CRLF, `0` `.pyc`; independent AST check confirmed `0` floats/`float()`/`.isdigit()` across `oracle.py`, `audit.py`, and `test_r5.py`).

---

## 2. Independent Zero-Shared-Code Math, Token-Parity & Live `nvcc` Silicon Receipts

- **Live `nvcc -O3 -arch=sm_86 -Xptxas -v` Re-Compilation (compiled outside snap into `/tmp`, immediately cleaned):**
  - Compiled **`10/10` CUDA kernels** (`20–72` registers, `0` barriers) with **`0 bytes stack frame, 0 bytes spill stores, 0 bytes spill loads`** on every single kernel (`stream_triad_kernel` 20 regs, `transcode_hampack_18b_to_int8_soa_kernel` 30 regs, `transcode_hammingindex_72b_to_int8_soa_kernel` 72 regs, `gemv_4_5bpw_block_h2_dp4a_kernel` 36 regs, `gemv_4_5bpw_a16_preencoded_dp4a_kernel<false/true>` 37/37 regs, `gemv_int8_a16_soa_dp4a_kernel<32/128, false/true>` 43/31/43/31 regs).
- **Zero-Shared-Code Pure-$\mathbb{Z}/\mathbb{Q}$ Re-Derivation & Full Empirical Cross-Check:**
  - Independently verified exact certificate canonical SHA-256 (`10cb2b78...`), exact model block parameter totals (`Qwen2.5-0.5B`: `168` mats / `357,826,560` wts; `SmolLM2-360M`: `224` mats / `314,572,800` wts; combined `392` mats / `672,399,360` wts), `12`-layer stacked `down_proj` (`10,752 × 4,864 = 52,297,728` wts, `29,417,472 B` at `9/2 bpw`), lossless `int8` ball bounds (`isqrt(1207) = 34 <= 127`, `isqrt(5213) = 72 <= 127`), and `2^(5/8)` rational determinant brackets (`(5213/3380)^8 in (31.9, 32.1)`, `(1207/782)^8 in (31.9, 32.5)`).
  - Cross-checked ALL **`74/74`** `FROZEN_REAL_LLM_TOKENS` values (plus `73/95` & `121/103` anisotropy counts) against `rtx3080_live_llm_empirical_results.json` (`parse_float=Fraction`) -> **`0` mismatches**, and independently recomputed sampled ratios (`A16_H16/A16_axis`, `E8_H8/E8_axis`, combined GPU+RAPL `J/token = 0.050786 + 0.032616 = 0.083402`) -> **`0` mismatches**.
  - Cross-checked ALL **`26/26`** model-arm table rows in `RTX3080_LIVE_LLM_A16_REPORT.md` Sections 1.1–1.2 against `rtx3080_live_llm_empirical_results.json` -> **`0` discrepancies** (`REPORT_ARM_TABLE_MISMATCHES = []`); `8/8` report manifest rows match disk bit-for-bit.
  - Verified `rtx3080_live_llm_eval.py` non-block tensor snapshotting (`_snapshot_non_block_tensors` / `_count_non_block_diffs`), disjoint calibration vs. held-out evaluation splits (`12` cal / `8` eval chunks × `512` tokens), and `0` syndrome errors across all `26/26` arms and CUDA transcode/serving benchmarks.

---

## 3. Parity, Mutation, `BoolOp`, v2.1 Fuzzer & Adversarial Zone-B Receipts (`0` `S49-VER-01..04` Regressions)

- **4-Mode Isolation Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`):**
  - `--standalone --json`: `44aa3ea84bcedc9b81f125708dc9da105ce80e1fe469636947d14cf9cadc22bb` (`== disk 0o600`) ×4.
  - `--check rtx3080_live_llm_certificate.json`: `valid=true` (`10cb2b78...`) ×4.
  - `--verify-receipts .`: `all_verified=true` (`11/11` checks `true`) ×4.
  - `test_rtx3080_live_llm_r5.py`: **`5/5 OK`** (`0.041–0.044 s`) ×4.
- **Upgraded v2.1 4-Surface `zone_b_fuzzer.py`:**
  - **`19/19` `FR1` + `19/19` `FR0` + `19/19` `SEC` + `25/25` `CLI` = `82 / 82` (`100.0%`, `bypasses=0, crashes=0`, `baseline_ok=True`) PASS**.
- **Exhaustive Programmatic Tamper Sweep (`FR0` + `SEC`):**
  - **`760 / 760`** leaf, container-collapse, extra-key, `bool`-in-`int`, runtime-float, and builtin-subclass mutations (re-signed where JSON-serializable) cleanly rejected: **`bypassed = 0, raw = 0`** (confirming `S49-VER-01` & `S49-VER-02` completely absent).
- **Live Official `aletheia mutate --max-mutants 0 --work-root . --add-cwd` (`origin/main @ e750006`):**
  - `rtx3080_live_llm_oracle.py`: **`2 / 2` (`100.0%`, `survived=0`, `truncated=False`, `PASS`)**.
  - `rtx3080_live_llm_audit.py`: **`63 / 63` (`100.0%`, `survived=0`, `truncated=False`, `PASS`)**.
  - Combined: **`65 / 65` (`100.0%`) KILLED**.
- **Exhaustive Whole-File DFS AST `BoolOp` Sweep (`OP_SWAP + SUBCOND_DEL`):**
  - `rtx3080_live_llm_oracle.py`: **`27/27` `OP_SWAP` + `111/111` `SUBCOND_DEL` = `138 / 138` (`100.0%`, `SURVS=[]`)**.
  - `rtx3080_live_llm_audit.py`: **`12/12` `OP_SWAP` + `26/26` `SUBCOND_DEL` = `38 / 38` (`100.0%`, `SURVS=[]`)**.
  - Combined: **`176 / 176` (`100.0%`) KILLED**.
- **Live Kernel Race, Concurrency & Hostile Filesystem Probes:**
  - Live Linux `renameat2(RENAME_EXCHANGE)` atomic write race: **`11,387` swaps / `400` writes -> `decoy_hit = False, raw = 0`**.
  - `32T` barrier-synchronized concurrent atomic `0o600` writes to shared target: **`errs = 0, mode = 0o600, nlink = 1, leftovers = []`**.
  - Deleted CWD -> `FILE_OPEN_FAILED`; `/proc/kallsyms` -> `FILE_TOO_LARGE`; `chmod 000` parent dir -> `DIR_OPEN_FAILED`; `surrogateescape` `$PWD` (`\udc80`) -> `DIR_OPEN_FAILED`; `write_certificate_atomic` with `NaN` -> `INVALID_VALUE_TYPE`; scratch `os.mkfifo` -> `NON_REGULAR_FILE`; hardlink -> `HARDLINK_FORBIDDEN`; symlinked `$PWD` -> `SYMLINK_FORBIDDEN`.

---

## 4. Non-Blocking LOW Staging Notes for Public `Moissanite-Labs/siliquant` PR

Zero blocking defects exist in frozen `Track S49b`. When staging into a public `Moissanite-Labs/siliquant` PR (preserving certificate `44aa3ea8...` and all silicon receipts bit-identically):
1. **Unmatched-Inode `$PWD` Guard (`rtx3080_live_llm_audit.py:110-113`):** Check `(os.stat(logical_pwd).st_dev, st_ino) == (os.stat(".").st_dev, st_ino)` before walking `logical_pwd` so a stale/unrelated `$PWD` does not reject a clean CWD.
2. **UTF-8 Surrogate Guard in `_validate_json_tree_iter` (`rtx3080_live_llm_audit.py:78-79`):** Add `node.encode("utf-8", "strict")` on `str` nodes (and dict keys) so direct programmatic `write_certificate_atomic(path, {"x": "\ud800"})` rejects lone UTF-16 surrogates instead of ASCII-escaping them (CLI `--write` and all verification paths already reject surrogates cleanly).
3. **Public PR Hygiene:** Add Darwin `_normalize_darwin_system_prefix` if macOS CI runs, switch line `328` `!=` to `hmac.compare_digest`, and strip internal tags (`Track S49b`, `Portal 59`, `S19c`, `Law-4`, `Zone-B`, `4-Mode`) in public report prose.

---

## 5. Clean-Room Hygiene Receipt

- Isolated `0o700` snap `gp-audit149b` deleted (`SNAP_GONE=True`).
- Source directory `track-s49b-rtx3080-live-llm-a16-eval/` verified untouched (`9/9` SHAs bit-identical, `PYC=0`).
- Zero GitHub pushes/writes; `AUDIT_LOG.md` untouched.
