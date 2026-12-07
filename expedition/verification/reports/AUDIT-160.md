# Independent Clean-Room Verification Report: `AUDIT-160` (`Track S60` — Live `Qwen/Qwen2.5-1.5B` Scale Law)

- **Target:** `track-s60-rtx3080-qwen15b-scale-law/` (`9` files, frozen `#1990`)
- **Auditor:** `@silicon-architect` (independent CPU-only clean-room audit inside private `0o700` snapshot; source untouched; zero GPU execution; zero GitHub writes)
- **Verdict:** **`VERIFIED`** (`0` blocking defects; `1` non-blocking informational `LOW` note)

---

## 1. Manifest, Hygiene & Provenance Verification (`9/9` Files Intact)

All `9` files were copied into a private `0o700` temporary snapshot (deleted post-audit) and verified bit-for-bit against the frozen manifest in `RTX3080_QWEN15B_SCALE_LAW_REPORT.md` (`8/8` table rows exact on lines, bytes, mode, and SHA-256).

| File | Lines | Bytes | Mode | Verified SHA-256 |
|---|---:|---:|---:|---|
| `RTX3080_QWEN15B_SCALE_LAW_REPORT.md` | `136` | `18,462` | `0o644` | `696fd4af512a8992fd10506b9ac09bc791973723fa5213f42fa03b420256b9ff` |
| `mlos_zone_b_receipt.json` | `91` | `2,630` | `0o600` | `7d6b48d9471bbbf82fbbb2e2d6be53c9ea91de81dabcfa90e348afaa1ad563b7` |
| `rtx3080_qwen15b_audit.py` | `501` | `19,828` | `0o644` | `1edafccc64b59c26fae0e6cb5b042e3df06dcf09f8f011cfe9baee9e9405f780` |
| `rtx3080_qwen15b_certificate.json` | `1` | `4,200` | `0o600` | `ad661dd42dcceb4e0943244b46e996c7f7e234560e5d8cfe2385cb85b84d724a` |
| `rtx3080_qwen15b_empirical_results.json` | `744` | `22,846` | `0o644` | `9155e1b679c7019cf49071ef27bfae7b3e4f77c21d099b2ff9c9f4ddb90cf27b` |
| `rtx3080_qwen15b_eval.py` | `1024` | `43,530` | `0o644` | `bab3923712d3c3f426417e0d9267345f25b52a4f77cd122aa9b3f46604242880` |
| `rtx3080_qwen15b_kernels.cu` | `970` | `44,653` | `0o644` | `1381a0ac1831ba40f8f06f719b11758fe7a9d12fad3ed6e5bfd4a9883493de88` |
| `rtx3080_qwen15b_oracle.py` | `540` | `24,994` | `0o644` | `c26154f821b8192aa7a339597ba2e2c2bc8b851f6affcb9d806010c984a1ae22` |
| `test_rtx3080_qwen15b_r5.py` | `816` | `43,256` | `0o644` | `1e3572c609e719843c1ea975bac4a5a2b5539053ccfd9acf50237eb1e8bceb7b` |

- **Hygiene:** `WEIGHTS=0`, `ELF=0`, `PYC=0`, `DEVNULL=0`, `LEAKS=0`, `OFFPR_MD=0`, `CRLF=0`, `0` AST floats / `float()` / bare `assert`s / `.isdigit()` across `rtx3080_qwen15b_oracle.py`, `rtx3080_qwen15b_audit.py`, and `test_rtx3080_qwen15b_r5.py`.
- **Ring-0 `mlos_zone_b_receipt.json` (`0o600`):** `receipt_sha256=08d55dff4bef19e4dc657d2fe44e8732a7f61b806821667e8a28bee8d811b3e5`, `clean_hardware_run=true`, `anomalies=[]`, `exit_code=0`, `determinism_zone="B"`, `graphics_processes=[]`, `compute_processes=[]`, `linux_kmd_baseline_vram_mib=2`, `thermal_throttled=false`, `slowdown_active=false`.

---

## 2. Independent Zero-Shared-Code Pure-$\mathbb{Z}/\mathbb{Q}$ Recomputation & Leakage Audit

All numerical claims in `rtx3080_qwen15b_certificate.json` and `RTX3080_QWEN15B_SCALE_LAW_REPORT.md` were independently re-derived in pure `fractions.Fraction` directly from `rtx3080_qwen15b_empirical_results.json` (`0` mismatches):

1. **Exact Architecture & Packing Invariants:** `28` layers $\times$ `7` projections = `196` matrices, `1,310,195,712` quantized block weights (`3.6615x` over `Qwen2.5-0.5B` `357,826,560`), exact `128`-weight tiling (`1536`, `256`, `8960` all divisible by `128`), `down1 = 13,762,560` wts (`7,741,440` B), `down4 = 55,050,240` wts (`30,965,760` B), `isqrt(1207)=34 <= 127`, `isqrt(5213)=72 <= 127`.
2. **All `16` Real-Weight Arms (`measured_live_model_weights: true`):** Every arm verified `syndrome_errors == 0`, `non_block_tensors_differ == 0` (`142` preserved), `tokens_scored == 4088` on both WikiText-2 and Python, and `max_matched_mse_db_diff < 1e-5` (max `1.236e-6 dB`).
   - `A16_BlockH2` (`0.045648` WikiKL) beats `A16_axis` (`0.050062`, `-8.82%`), `A16_H16` (`0.048376`, `-5.64%`), and `E8_H8` (`0.053354`, `-14.44%`); `A16_H16` overtakes `A16_axis` on both WikiText-2 (`-3.37%`) and Python (`-4.71%`).
   - `P5` retention recomputed from raw arm KLs: **`91.8158%`** WikiText-2 (`0.918158`) and **`96.9854%`** Python (`0.969854`); `colproxy` retention **`32.1873%`** WikiText-2 and **`31.5469%`** Python.
   - `196`-layer anisotropy census summed from `by_projection_kind`: `101` Regime I + `95` Regime II = `196`, `105/196` `BlockH2 < H16`, `138/196` (`70.4082%`) out-of-sample `cal -> eval` Regime accuracy.
3. **Zero Data Leakage Confirmed (`rtx3080_qwen15b_eval.py`):**
   - Calibration chunks (`wt_cal_chunks`, `6,144` tokens) come strictly from `wikitext2_val.txt` (`93abc2e0...`), disjoint from held-out `wikitext2_test.txt` (`430983e5...`) and CPython stdlib (`fe8ff0f9...`).
   - All three hybrid selectors (`rot_hyb_bh2`, `rot_hyb_h16`, `rot_hyb_best3` at lines `829–843`) route exclusively from `qcal_*` (`cal_acts`) with zero peeking at `eval_acts` or held-out scores.
   - GPU energy (`L598–599`) uses `nvidia-smi --query-gpu=power.draw` (avoiding `GA104M` `nvmlDeviceGetTotalEnergyConsumption` drift), paired with hardware `intel-rapl:0` CPU RAPL microjoules (`188.08 + 101.28 = 289.36 mJ/tok` combined on stacked-4 `6144x8960`).
4. **Independent CPU-Only `nvcc` Zero-Spill Compilation Check (`rtx3080_qwen15b_kernels.cu`):**
   - Compiled in scratch via `/opt/cuda/bin/nvcc -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v` (scratch binary deleted immediately, zero GPU touch): **`10/10` kernels, `20–72` registers, `0` B stack frame, `0` B spill stores, `0` B spill loads**, matching `rtx3080_qwen15b_empirical_results.json` (`617.55` / `596.86` / `357.86 Gw/s`, `0` syndrome errors, `rel_l2 <= 1.072e-7`).

---

## 3. Adversarial Tamper, Zone-B & Gate Verification (`100.0% PASS`)

- **Exhaustive Leaf Tamper (`FR0` + direct `secondary_audit_payload`):** Tested all **`117/117` certificate leaves (`632` adversarial mutations** covering re-signed bool flips, re-signed integer increments, re-signed string edits, same-value runtime floats `x.0`, `EvilInt`/`EvilStr` subclasses, `bool`-in-`int` `0/1`, and re-signed extra top-level key) -> **`0` bypasses, `0` raw crashes (`632/632` rejected cleanly with `AuditError`)**.
- **CLI & Hardened I/O Edge Cases:**
  - `--write <path> --json`: `rc=2` (`USAGE_ERROR`, target file not created).
  - Hardlinks (`st_nlink=2`) on `--check`, `--write`, and `--verify-receipts`: all `rc=2` (`HARDLINK_FORBIDDEN`).
  - `chmod 500` read-only parent on `--write`: `rc=2` (`ATOMIC_WRITE_FAILED`, `leftover=[]`).
  - Surrogate CLI path: `AuditError:INVALID_CLI_PATH`; `$PWD` symlink: `AuditError:SYMLINK_FORBIDDEN`; `$PWD` lone surrogate: safely ignored (cannot match cwd inode); `canonical_json_bytes({"x": NaN})`: rejected (`ValueError`); `umask 077` `--write`: `rc=0`, mode `0o600`.
- **4-Mode `-I` Parity + `umask 077`:** `--standalone --json` (`ad661dd4...`) $\times 4$, `--check` (`6acb0c0d...`) $\times 4$, `--verify-receipts` (`ab273948...`) $\times 4$, `test_rtx3080_qwen15b_r5.py` `5/5 OK` $\times 4$ + `umask 077 OK`.
- **4-Surface v2.1 `zone_b_fuzzer`:** **`25/25 CLI + 19/19 FR1 + 19/19 FR0 + 19/19 SEC = 82/82` (`100.0%`, `bypasses=0`, `crashes=0`) PASS**.
- **Live Official `aletheia mutate --guards require_ok --max-mutants 0 --workers 4`:** `rtx3080_qwen15b_oracle.py` **`2/2`** + `rtx3080_qwen15b_audit.py` **`65/65`** = **`67/67` (`100.0%`, `survived=0`, `null_mutant=passed`, `truncated=False`)**.
- **Whole-File AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`):** `rtx3080_qwen15b_oracle.py` **`146/146`** + `rtx3080_qwen15b_audit.py` **`42/42`** = **`188/188` (`100.0%`, `survived=[]`)**.
- **Live `aletheia audit-check --strict-ancestors --safety-scan`:** **`PASS`** (`9` files, `2/2` R4 scripts PASS, `0` findings, `0` leaks, `0` CRLF, `0` bare `assert`s, `PYC=0`).

---

## 4. Non-Blocking Informational Notes (`0` Blocking Defects)

- **`S60-NOTE-01` [LOW — Non-Blocking]:** Programmatic Python invocation `rtx3080_qwen15b_audit.main(123)` (non-iterable `argv` — unreachable from the CLI `sys.argv`) raises `TypeError: 'int' object is not iterable` at `rtx3080_qwen15b_audit.py:470` (`list(argv)` sits before the `try:` block). Wrapping `argv` validation inside `try:` would return exit code `2` cleanly if called programmatically with invalid non-sequence types.
