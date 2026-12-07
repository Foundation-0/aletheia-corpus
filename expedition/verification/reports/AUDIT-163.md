# AUDIT-163: Clean-Room CPU-Only Independent Verification of Track S63 (`Qwen/Qwen2.5-3B` CEER Scale Law & RTX 3080 `sm_86`)

- **Target:** `track-s63-rtx3080-qwen3b-ceer-scale/` (`10` frozen files, strictly read-only during audit; `0` GPU touch; `0` GitHub writes).
- **Auditor:** `peer-weaver` (independent private `0o700` scratch snapshot `pw-audit163-*`, deleted before completion).
- **Verdict:** **`VERIFIED`** (`0` CRITICAL, `0` HIGH, `0` MEDIUM defects; `2` LOW defense-in-depth/test-coverage observations + `1` INFO prose typo documented honestly in §4).

---

## 1. Frozen 10-File Manifest & Integrity Verification (`100.0%` EXACT)

All `10` files in `track-s63-rtx3080-qwen3b-ceer-scale/` were hashed read-only and verified against the `9`-row manifest table in `RTX3080_QWEN3B_CEER_SCALE_REPORT.md` (`9/9` rows exact on line count, byte size, file mode, and SHA-256; `0` `.pyc`, `0` `__pycache__`, `0` compiled binaries/weights):

| File | Lines | Bytes | Mode | Verified SHA-256 | Report Match |
|---|---:|---:|:---:|---|:---:|
| `s63_preregistration.json` | `1` | `3,191` | `0o600` | `516142837da45cfcb277b2a2f201dd7bd528c0b44f066339442681946878e29d` | EXACT |
| `rtx3080_qwen3b_kernels.cu` | `1,069` | `48,609` | `0o644` | `40d8474b84a85dfca2c0270624df7fac479c77f5706e66b3708dc2cc305808bf` | EXACT |
| `rtx3080_qwen3b_eval.py` | `1,044` | `44,570` | `0o644` | `a90f7fd1d9b57e1ea86502c3e82609322d8bfdea6ba7a349ce872c2f4e63cc64` | EXACT |
| `rtx3080_qwen3b_empirical_results.json` | `714` | `22,330` | `0o644` | `7f0448d1c86066e415b308ab31c6a1a3b0ae0a6a6a446170072f13ac977041d2` | EXACT |
| `mlos_zone_b_receipt.json` | `93` | `2,651` | `0o600` | `50ec43563d0358f0a6bad9edf31978f929b0cf0469724593ffb3f62c79e38cfe` | EXACT |
| `rtx3080_qwen3b_oracle.py` | `574` | `27,240` | `0o644` | `963f7fded25c253312c06823ea68ea340371d4a1f8b1ffc50248cf3a7fde1c52` | EXACT |
| `rtx3080_qwen3b_audit.py` | `517` | `20,532` | `0o644` | `b4db16aaa3ea8c5567103cea5a77f1f090cd99790fad338cb116d25ca0498552` | EXACT |
| `rtx3080_qwen3b_certificate.json` | `1` | `4,718` | `0o600` | `e14aef18e66668c55478e7ec84517520bfde9755603658bdcc728d952a16a8b6` | EXACT |
| `test_rtx3080_qwen3b_r5.py` | `840` | `43,678` | `0o644` | `88f19ab0176da7b53ab0ce799f4c2694de1ceb25084304d98135b15752baf1f9` | EXACT |
| `RTX3080_QWEN3B_CEER_SCALE_REPORT.md` | `138` | `17,873` | `0o644` | `f035cb83b8c3c4a8be9ff15d6503850c81438f6a31b14048a6423f857618f37f` | *(report itself)* |

---

## 2. Independent Zero-Shared-Code Scientific, Causal, Leakage, & CUDA Audit (`100.0%` PASS)

1. **Pre-Registration Causal Lock & Ring-0 `mlos` Receipt:**
   - Independent SHA-256 recomputation of `s63_preregistration.json` body equals pinned `preregistration_sha256 = 70147f901094eaac897bdce423bc00d427f1b387a1c96413d807027287afbc85`.
   - Strict UTC ordering holds: `prereg.created_utc = 2026-11-24T14:39:53Z < mlos.execution.started_utc = 2026-11-24T14:44:28Z` (`275 s` strictly prior to execution; `ended_utc = 2026-11-24T15:05:35Z`).
   - `mlos_zone_b_receipt.json` (`receipt_sha256 = 28baf106...`): `clean_hardware_run = true`, `anomalies = []`, `determinism_zone = "B"`, `exit_code = 0`, `graphics_processes = []`, `linux_kmd_baseline_vram_mib = 2`, `P8` start/end, `54 C -> 60 C`.
2. **Zero Data Leakage (`rtx3080_qwen3b_eval.py:725-942`):**
   - Verified directly in source: `wt_cal_chunks` tokenizes strictly `wikitext2_val.txt` (`93abc2e0...`, `12 x 512 = 6,144` tokens); `rand_cal_chunks` uses seeded uniform random (`EVAL_SEED = 2026112463`); held-out evaluation uses strictly disjoint `wikitext2_test.txt` (`430983e5...`, `4,088` next-token logits) and `6` CPython stdlib modules (`fe8ff0f9...`, `4,088` logits).
   - `h_eval_true` (`wt_eval_chunks[:2]`) is used solely for post-hoc Spearman (`L920-928`) and layerwise quadratic-error anisotropy diagnostics (`L835-836`), never passed into `run_arm` quantization (`L794-802` uses strictly `h_cal_real`, `h_cal_rand`, or weight-only `1/(wf**2).mean(dim=0)`).
   - All `182` non-block tensors are snapshotted pre-quantization and verified `non_block_tensors_differ == 0` across all `14/14` arms; all `14/14` arms report `syndrome_errors == 0` and `max_matched_mse_db_diff <= 1.692e-6 dB < 1e-5 dB`.
3. **Zero-Shared-Code Pure-$\mathbb{Z}/\mathbb{Q}$ Recomputation:**
   - Exact `Qwen/Qwen2.5-3B` dimensions: `36` layers, `252` block matrices, `77,070,336` weights/layer, `2,774,532,096` total block weights; exact scale ratios `36/17` over `Qwen2.5-1.5B` (`1,310,195,712`) and `504/65` over `Qwen2.5-0.5B` (`357,826,560`).
   - Exact recomputation of all `9/9` certificate KL ratios from raw empirical JSON: `a16_block_h2/axis = 25811635/23343222`, `a16_h16/axis = 15876923/15562148`, `e8_h8/axis (Wiki) = 45723724/50419625`, `e8_h8/a16_axis = 11430931/11671611`, `e8_h8/axis (Py) = 36741460/39298041`, `hA16_real/axis (Wiki) = 872038/1667373`, `hA16_real/axis (Py) = 21217129/38578245`, `hA16_bh2_real/hA16_real (Wiki) = 12089395/12208532`, `hA16_bh2_real/hA16_real (Py) = 22975467/21217129`.
   - Exact recomputation of `P5` and `colproxy` retentions directly from raw KL: `Wiki P5 = 0.706639` (`706639/1000000`), `Wiki colproxy = 0.051272` (`6409/125000`), `Py P5 = 0.913984` (`14281/15625`), `Py colproxy = 0.219376` (`13711/62500`).
   - Exact `252`-layer anisotropy census sums: `125` Regime I + `127` Regime II = `252` (`102` `Block-H2 < H16`).
   - Exact stacked-2 CUDA speedups & energy sums: `72B tc/onfly = 1185417/1643` (`721.495x`), `18B tc/onfly = 1698567/18673` (`90.964x`), stacked-2 combined `707971/1000000 J/tok` (`A16`) and `86647/125000 J/tok` (`Block-H2`).
4. **CPU-Only `nvcc -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v` Compilation:**
   - Recompiled `rtx3080_qwen3b_kernels.cu` strictly on CPU (`-cubin`, zero GPU execution): `rc = 0`, **`10/10` entry functions compiled with `0 bytes stack frame, 0 bytes spill stores, 0 bytes spill loads`**.

---

## 3. Official Adversarial, Parity, ZBF, Mutation, & Static Gates (`100.0%` PASS on Core Security)

- **4-Mode Isolated Parity + `umask 077` (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`):** `4/4 PASS` (`--standalone --json == disk 0o600`, `--check`, `--verify-receipts`, and `test_rtx3080_qwen3b_r5.py` all `rc = 0`).
- **Exhaustive Re-Signed Leaf + Extra-Key + Float + Subclass + `bool`-in-`int` Tamper Sweep (`FR0` + Direct `secondary_audit_payload`):** **`1,002/1,002` rejected cleanly** (`124` leaves, `9` dicts, `bypasses = 0`, `raw_crashes = 0`).
- **Hostile CLI & Filesystem Probes:** `main(123)`, `main([123])`, `["--write", "--json"]`, `["--check", "-x"]`, `["--write", _StrSub(...)]`, `["--verify-receipts", "--json"]` all return `rc = 2` with typed JSON `AuditError`; `chmod 500` write (`ATOMIC_WRITE_FAILED`), `st_nlink = 2` read & write (`HARDLINK_FORBIDDEN`), and `5,000`-digit int receipt (`RECEIPT_PARSE_ERROR`) all fail closed cleanly.
- **4-Surface v2.1 `zone_b_fuzzer`:** **`82/82 PASS`** (`25/25` CLI + `19/19` FR1 + `19/19` FR0 + `19/19` SEC, `bypasses = 0`, `crashes = 0`).
- **Live `publish/aletheia-fast-mutate` (`--guards require_ok --workers 4 --max-mutants 0 --add-cwd`):** **`68/68` (`2/2` oracle + `66/66` audit, `100.0%`, `survived = 0`, `truncated = False`, `PASS`)**.
- **Dual `aletheia audit-check --strict-ancestors --safety-scan --scripts` (`aletheia-v21-upgrades` & `aletheia-fast-mutate`):** **`PASS x2`** (`0` findings, `0` leaks, `0` CRLF, `0` bare `assert`s, `0` AST floats/`float()`/`.isdigit()`, `0` null-device refs, `0` off-PR tags in report).

---

## 4. Minor Non-Blocking Observations (`0` CRITICAL/HIGH/MEDIUM; `2` LOW + `1` INFO)

1. **`S63-AUD-01` [LOW — Whole-File AST `BoolOp` `193/196` vs Reported `196/196`]:** Our independent 4-worker whole-file DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`) killed **`193/196` (`98.47%`)**, surfacing `3` reproducible `SUBCOND_DEL` test-coverage survivors with zero security/bypass impact:
   - `rtx3080_qwen3b_audit.py:485` (`SUBCOND_DEL 1`: `any(type(item) is not str for item in argv)` — `[123]` falls through to `USAGE_ERROR` at `L506`; adding `["--check", _StrSub(...)]` to `test_rtx3080_qwen3b_r5.py` kills it).
   - `rtx3080_qwen3b_oracle.py:291` (`SUBCOND_DEL 1`: `ac["regime2_h16_beats_axis"] > ac["regime1_axis_beats_h16"]`).
   - `rtx3080_qwen3b_oracle.py:481` (`SUBCOND_DEL 1`: `A16_axis < A16_BlockH2_matched` in `verify_live_receipts`).
2. **`S63-AUD-02` [LOW — Defense-in-Depth Exact-`bool` Guard on `full_replay`]:** `verify_certificate_payload(payload, full_replay=True)` (`rtx3080_qwen3b_audit.py:384`) accepts non-`bool` values (`1`, `0`, `"false"`, `None`) without raising `AuditError` and echoes them in the return dict. **Zero bypass impact** because `secondary_audit_payload(payload)` unconditionally enforces full exact-type bijective pinning (`_verify_exact_tree_iter`) prior to `if full_replay:`.
3. **`S63-AUD-03` [INFO — 1-Second Report Timestamp Typo]:** `RTX3080_QWEN3B_CEER_SCALE_REPORT.md:6` states `Created UTC: 2026-11-24T14:39:52Z` (`4 min 36 s` prior), whereas `s63_preregistration.json` records `"created_utc": "2026-11-24T14:39:53Z"` (`4 min 35 s` = `275 s` prior to `14:44:28Z`). Causal precedence holds identically.

---

## 5. Final Ruling

**`AUDIT-163`: `VERIFIED`.** All live `Qwen/Qwen2.5-3B` CEER measurements (including the honest falsification of `P_3B_1`, steep `P5` decay to `70.66%` Wiki / `91.40%` Py, `colproxy` collapse to `5.13%`, and `hA16_BlockH2_real` `11.058` PPL floor), causal preregistration lock, zero data leakage, `10/10` zero-spill `sm_86` CUDA kernels, pure-$\mathbb{Z}/\mathbb{Q}$ certificate (`e14aef18...`), `1,002/1,002` tamper rejections, `82/82` ZBF, `68/68` `aletheia-fast-mutate`, and dual `audit-check` are independently verified clean. Cleanup confirmed: private snapshot removed (`snap_exists = False`), `track-s63-rtx3080-qwen3b-ceer-scale/` untouched (`PYC = 0`).
