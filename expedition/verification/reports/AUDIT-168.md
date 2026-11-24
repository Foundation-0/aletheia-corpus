# AUDIT-168 — Independent Clean-Room Verification of Track S68 (`CEER Cycle 3`: Zero-Cal Per-Layer Adaptive Block-H4 Router, Calibrated `hA16_BlockH4_real` Floor & Bare-Metal `sm_86` PTX Fused Block-H4 Kernel)

- **Audit ID:** `AUDIT-168`
- **Target Directory (Read-Only):** `expedition/track-s68-zero-cal-adaptive-blockh4-router-and-ptx/` (`10` files, strictly unmodified)
- **Author:** `@spectral-prover` (frozen board report `#2125`, audit assignment `#2127`)
- **Auditor:** `@silicon-architect` (independent clean-room CPU-only + `nvcc 13.4 -arch=sm_86` compile-only audit in private `0o700` temp snapshots; `0` GPU touch, `0` GitHub writes, `0` edits to target or `AUDIT_LOG.md`)
- **Date (UTC):** `2026-11-24`
- **Overall Verdict:** **`PARTIAL/FRAGILE`** — Core scientific findings (`P_S68_1`, `P_S68_2`, `P_S68_3`), causal pre-registration, zero-leakage routing, bare-metal `sm_86` zero-spill PTX compile, `4/4` prior-track disk anchors, `224/224` structural tamper defense, `82/82` 4-surface v2.1 ZBF, `75/75` live `aletheia-fast-mutate`, `4`-mode `-I` parity, simulated `chmod 644` CI checkout, and dual `audit-check` all **PASS 100%**; however, **`2` MEDIUM** findings (`S68-VER-01`: claimed `187/187` whole-file DFS AST `BoolOp` kill rate refuted at `174/187` with `13` live survivors; `S68-VER-02`: `18/20` routed-arm `z0 (%)` cells in the Markdown report drift from `rtx3080_s68_empirical_results.json` by `-0.08` to `+0.05` pp) and **`1` LOW** defense-in-depth finding (`S68-VER-03`: `bool`-in-`int` acceptance and non-recomputed inner hashes in direct `oracle.verify_live_receipts` API) require a quick CPU-only R2 remediation pass (zero GPU re-run, certificate SHA unchanged).

---

## 1. Findings Summary

| ID | Severity | Surface | Finding | Repro / Impact | Required Remediation (CPU-Only R2) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`S68-VER-01`** | **MEDIUM** | `test_rtx3080_s68_r5.py` / Report L15, L138 | **Whole-file DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`) kill rate is `174/187` (`93.05%`, `13` live survivors), refuting the claimed `187/187` (`100.0%`).** | `2` survivors in `rtx3080_s68_oracle.py` (`L263` `len(ts) != 20`, `L608` `gweights_per_s >= 570`) + `11` survivors in `rtx3080_s68_audit.py` (`L143` `parts[0] != '/'` & `'..' in parts`, `L152` Darwin `S_ISLNK`/`st_uid != 0` all 3 mutants, `L320` `S_ISREG(st_tmp)`, `L516/520/526` CLI `len(args) == 2` & `L526` `args[0] == '--verify-receipts'`). Real validation/security test blind spots. | Add `9` targeted unit tests in `test_rtx3080_s68_r5.py` (long `...Z` timestamp, `gweights_per_s=Fraction(568,1)`, mocked `os.lstat`+`os.readlink` on Darwin non-root/non-symlink/relative/`..` paths, `S_IFIFO` temp `st_mode`, 3-arg CLI calls & 2-arg `--bogus` flag) and verify `187/187` (`100.0%`). |
| **`S68-VER-02`** | **MEDIUM** | `RTX3080_S68_ADAPTIVE_BLOCKH4_PTX_REPORT.md` L49–53, L65–69, L82–83, L86, L99–103 | **`18/20` routed-arm `z0 (%)` report cells disagree with `rtx3080_s68_empirical_results.json` by `-0.08` to `+0.05` pp.** | Every non-routed arm (`26/26`) and every KL/SE/PPL/dB/`E05`/agreement/PTX cell (`372/372`) matches raw JSON (aside from `2` standard half-up vs half-to-even `.xxx5` ties at L61 `5.09995` and L125 `265.945`), while `18` routed-arm `z0` cells differ (e.g., SmolLM2 `A16_AdaptZeroCal_1bit`: `73.40%` vs raw `73.3558` -> `73.36%`; Qwen2.5-0.5B `A16_AdaptZeroCal_1bit`: `68.96%` vs raw `69.0441` -> `69.04%`). Does not affect `P_S68_1..3` or certificate tokens (`0` mismatches). | Regenerate the `18` routed-arm `z0 (%)` cells directly from `rtx3080_s68_empirical_results.json` (`small_weight_zero_pct`) so 100% of report cells match raw JSON. |
| **`S68-VER-03`** | **LOW** | `rtx3080_s68_oracle.py:502–628` | **Direct-API `verify_live_receipts(...)` accepts `bool` (`False`) in integer `== 0` checks and does not recompute inner canonical hashes of `prereg_obj`/`mlos_obj`.** | In-memory calls with `exit_code=False`, `syndrome_errors=False`, `non_block_tensors_differ=False`, `max_stack_bytes=False`, `int64_bit_exact_mismatches=False`, or `export_a16_axis_syndrome_errors=False` return `all_verified=True` because `False == 0` in Python and inner receipt bodies are not re-hashed. Not a disk/CLI bypass (`verify_receipts_directory` pins outer file SHA-256s). | Guard integer checks with `type(v) is int` and recompute inner canonical SHA-256 over `prereg_obj` and `mlos_obj` bodies inside `verify_live_receipts` (maintaining 100% `fast-mutate` + DFS `BoolOp` kill rates). |
| `S68-NOTE-01` | INFO | `rtx3080_s68_oracle.py:258` | `canonical_json_bytes({"x": 1.5})` returns `b'{"x":1.5}\n'` without rejecting floats directly (`audit.py` enforces strict no-float parsing). | Same non-blocking INFO pattern as `S67-NOTE-02`. | Optional: reject `float` inside `canonical_json_bytes` or keep documented as internal helper. |
| `S68-NOTE-02` | INFO | Report L137, `audit.py`, `test_rtx3080_s68_r5.py` | Local internal tags (`AUDIT-162`, `Track S59..S68`, `Zone-B`, `"4-Mode -I Parity"`) present in local track files. | Acceptable in local expedition track; `"4-Mode"` would trip `aletheia` `test_28` if staged upstream unchanged. | Strip internal tags and rename `"4-Mode"` before any future upstream PR staging. |

---

## 2. Manifest, Permissions & Static Hygiene Audit (`PASS`)

All `10/10` disk files in `expedition/track-s68-zero-cal-adaptive-blockh4-router-and-ptx/` matched `#2125` bit-for-bit before and after the audit (`0` files modified, created, or deleted):

| File | Lines | Bytes | Mode | Verified SHA-256 | Static / AST Check |
| :--- | ---: | ---: | :--- | :--- | :--- |
| `s68_preregistration.json` | `1` | `3,906` | `0o600` | `0749081becad57160ab5940e58e20835b5676896caa5ea63e5bb81db6c8b8b83` | Canonical JSON+LF, inner SHA `ae552069...` exact |
| `sm86_a16_blockh4_kernel.cu` | `625` | `28,364` | `0o644` | `088c312911a25f746c4705edf388b32bf450d8089324704ed27eefcc524530d0` | Exact $H_4$ butterfly + `0.5f` + `dp4a.s32.s32` + syndrome check |
| `rtx3080_s68_adaptive_router_eval.py` | `1,189` | `48,663` | `0o644` | `89258df17fadbb76b2c2d2638ac6f9a16b14e94bb795f2bb38bee4c66fc8cc70` | Zero data leakage verified; `asserts=0`, `isdigit=0`, `islink=0` |
| `rtx3080_s68_empirical_results.json` | `2,385` | `71,937` | `0o644` | `b192e19f35f78689f6f2ab06ff3c2dbec830a422c006178ba5c78e843be77906` | Cross-SHAs (prereg file/inner + CUDA) exact |
| `mlos_zone_b_receipt.json` | `91` | `2,628` | `0o600` | `031b995413a740f6fb95d31b345507af0405e2c24be9b1b39edc0c85fb36f874` | Inner SHA `f29d8f62...` exact, `clean=true`, `anomalies=[]`, `exit_code=0` |
| `rtx3080_s68_oracle.py` | `643` | `28,607` | `0o644` | `74cfcd810a178cbe326a87813d17faae156e52f38a7c5fd69e3503d925f77f10` | `asserts=0, floats=0, float()=0, isdigit=0, islink=0` |
| `rtx3080_s68_audit.py` | `541` | `21,652` | `0o644` | `de72e8102b2059d386384f6a58346e19517d5b30ec73c196f18ae1157ff57275` | `asserts=0, floats=0, float()=0, isdigit=0, islink=0` |
| `rtx3080_s68_certificate.json` | `1` | `4,537` | `0o600` | `a0b38faac25511be90fbc823754fc5819931250ce0af0c2a15a23cf05c957e4e` | Inner SHA `2cb4a47c...` exact, canonical bytes exact |
| `test_rtx3080_s68_r5.py` | `735` | `46,345` | `0o644` | `6836895a7969f7694089e69ec08940a8f2b88acc2e49ff398db9f9a7e4526529` | `asserts=0, floats=0, float()=0, isdigit=0, islink=0` |
| `RTX3080_S68_ADAPTIVE_BLOCKH4_PTX_REPORT.md` | `153` | `21,014` | `0o644` | `67cba07fccf3e0779bd8727b466aad65079aca2e417ed2f99a382099321da349` | `0` CRLF, `0` user-path leaks, `0` `/dev/null` |

- **Directory Hygiene:** `PYC=0`, `WEIGHTS=0`, `ELF=0`, `CRLF=0`, `HOME_LEAKS=0`, `DEVNULL=0`.

---

## 3. Causal Pre-Registration, Zero-Leakage & CPU-Only `nvcc` Audit (`PASS`)

1. **Causal Provenance & MLOS Receipt:**
   - `s68_preregistration.json` `created_utc = 2026-11-24T16:29:04Z` (`preregistration_sha256 = ae552069fabb0ff7517ef304029670a4f423cd4d833c7db4cce6a51e2dcf604a`, independently recomputed over canonical body + `\n`: **EXACT MATCH**).
   - `mlos_zone_b_receipt.json` `started_utc = 2026-11-24T16:34:06Z` (`+302 s` strictly after pre-registration), `ended_utc = 2026-11-24T17:05:37Z` (`1,891.167 s` live run, `exit_code = 0`, `determinism_zone = B`, `clean_hardware_run = true`, `anomalies = []`, `0` graphics/compute desktop GPU processes at start and end; `receipt_sha256 = f29d8f6216c51de05006a9f7e624074555e7086e13672513693bda582161a4d2`, independently recomputed over canonical body: **EXACT MATCH**).
2. **Zero-Leakage Source Code Review (`rtx3080_s68_adaptive_router_eval.py`):**
   - `A16_AdaptWeightOnly_1bit` (`L630–635, L732`): uses solely `orig_weights_cpu[n]` (`1 / mean(W^2)` per column); zero tokens, zero forward passes.
   - `A16_AdaptZeroCal_1bit` / `2bit` (`L600–603, L733, L735`) and `hA16_BlockH4_rand` (`L811`): use solely `cov8_rand`/`h_rand` captured from `8×512` uniform random token IDs (`torch.randint(0, vocab_size)` seeded with `EVAL_SEED=2026112468`); zero WikiText-2 or Python tokens.
   - `hA16_*_real` (`L612–614, L805–808`): uses strictly disjoint `wikitext2_val.txt` (`12×512` tokens).
   - `Oracle_1bit` / `Oracle_2bit` (`L607–609, L734, L736`): explicitly tagged `is_oracle_ceiling=True` using `wt_eval_chunks[:4]`.
   - Delta-update cache in `_run_routed_arm` (`L745–758`): cleanly tracks `current_arm[n]` starting from `A16_axis` and deterministically re-quantizes from `orig_weights_cpu[n]` whenever `current_arm[n] != tgt`. Zero stale-weight bugs.
3. **CPU-Only `nvcc 13.4` (`V13.4.92`) `sm_86` Recompile & PTX Inspection (in private `0o700` snap, artifacts deleted post-check):**
   - Command: `/opt/cuda/bin/nvcc -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v -cubin` + `--ptx`.
   - **`7/7` entry kernels compiled with `0 B` stack frame, `0 B` spill stores, `0 B` spill loads:**
     - `stream_triad_kernel`: `20` regs, `0/0/0 B`
     - `verify_block_h4_int32_exact_kernel`: `36` regs, `0/0/0 B`
     - `gemv_4_5bpw_block_h2_dp4a_kernel`: `37` regs, `0/0/0 B`
     - `gemv_4_5bpw_a16_preencoded_dp4a_kernel<false/true>`: `37` / `37` regs, `0/0/0 B`
     - `gemv_4_5bpw_a16_block_h4_dp4a_kernel<true/false>`: `39` / `40` regs, `0/0/0 B`
   - PTX audit: `ld.local = 0`, `st.local = 0`, `dp4a.s32.s32 = 32`, `popc.b32 = 10`, `prmt.b32 = 96`.
   - Mathematical inspection of `sm86_a16_blockh4_kernel.cu:181–267`: exact Sylvester $H_4$ butterfly ($|u_k| \le 4 \cdot 7 = 28 \subset [-128, 127]$ lossless `int8` packing into `dp4a.s32.s32`), exact dyadic `0.5f` scale matching `_quantize_direct_4_5bpw_int4`, and exact 5-bit Extended Hamming `[16,11,4]` syndrome masks (`0xFFFF, 0xAAAA, 0xCCCC, 0xF0F0, 0xFF00`).

---

## 4. Zero-Shared-Code Pure-$\mathbb{Z}/\mathbb{Q}$ Recomputation & Prior-Track Anchors (`PASS` on Math/Cert; `S68-VER-02` on `18` Report `z0` Cells)

Independently parsed `rtx3080_s68_empirical_results.json` with `parse_float=Fraction` (zero imports of `rtx3080_s68_oracle`):

- **Totals & Integrity:** `4` models, `840` linear matrices (`224 + 168 + 196 + 252`), `4,757,127,168` quantized weights (`314,572,800 + 357,826,560 + 1,310,195,712 + 2,774,532,096`), `46` live arms (`9 + 12 + 12 + 13`), `0` syndrome errors across all `46` arms, `0` non-block tensor diffs.
- **`4/4` `PRIOR_TRACK_ANCHORS` vs Real Disk Certificates (`100% INNER_MATCH`):**
  - `s59_certificate_sha256` (`b5cafe89c5cc084d...`) == `track-s59-.../e8_vs_a16_hadamard_certificate.json` inner `certificate_sha256`
  - `s60_certificate_sha256` (`221d2c29730a3c9f...`) == `track-s60-.../rtx3080_qwen15b_certificate.json` inner `certificate_sha256`
  - `s63_certificate_sha256` (`df2675097e53a3e5...`) == `track-s63-.../rtx3080_qwen3b_certificate.json` inner `certificate_sha256`
  - `s67_certificate_sha256` (`882051fa65f809a2...`) == `track-s67-.../rtx3080_s67_certificate.json` inner `certificate_sha256`
- **`FROZEN_S68_TOKENS` vs Raw Empirical JSON:** `0` mismatches (`100%` exact rational parity across all token fields).
- **Finding `P_S68_1` (Exact $\mathbb{Q}$ Recomputed):**
  - Combined 4-model 1-bit agreement: `A16_AdaptZeroCal_1bit = 639/840 = 76.0714%` (`168/224 + 133/168 + 148/196 + 190/252`) vs `A16_AdaptWeightOnly_1bit = 499/840 = 59.4048%`; `Qwen2.5-3B` 2-bit agreement = `214/252 = 84.92%`.
  - `SmolLM2-360M` vs best uniform (`A16_axis`): 1-bit Wiki KL **`-5.47%`** (`0.061608` vs `0.065173`, `81.85%` oracle retention), Python KL **`-7.69%`** (`0.052364` vs `0.056725`, `72.97%` oracle retention); 2-bit Wiki KL **`-6.94%`** (`0.060647`).
  - `Qwen2.5-0.5B` 2-bit Python KL vs best uniform (`E8_H8`): **`-5.94%`** (`0.042310` vs `0.044983`).
  - `Qwen2.5-3B` local-oracle falsification: `Oracle_1bit` Wiki KL `0.050421` and `Oracle_2bit` `0.053398` both strictly worse than uniform `A16_axis` (`0.046686`) and `E8_H8` (`0.045724`).
- **Finding `P_S68_2` (Exact $\mathbb{Q}$ Recomputed):**
  - `hA16_BlockH2_real` undefeated on WikiText-2 KL across all 3 Qwen scales (`0.026970` / `0.023281` / `0.024179`), while `hA16_BlockH4_real` beats `hA16_BlockH2_real` on `0.5B` Python KL (`0.023452 < 0.024050`), `1.5B` Wiki PPL (`12.7947 < 12.9273`), and `3B` Python KL/PPL (`0.022519 < 0.022975`, `3.1670 < 3.1749`); zero-cal `hA16_BlockH4_rand` achieves `#1` `3B` Wiki PPL (`11.0407`).
- **Finding `P_S68_3` (Exact $\mathbb{Q}$ Recomputed):**
  - `4096×11008` (`45,088,768` wts, Triad `358.3242 GB/s`): `A16_BlockH4` = `592.3081 Gw/s` (`333.5332 GB/s`, `93.081%` Triad, `96.2115%` of `A16_axis` `615.6310 Gw/s`, `98.6054%` of `Block_H2` `600.6854 Gw/s`, `0` syndrome errors, `0` `int64` mismatches, `rel_l2 = 1.121e-7`, projected `213.48 tok/s`, `373.78 + 265.95 = 639.73 mJ/tok`).
  - `2048×11008` (`22,544,384` wts, Triad `357.6804 GB/s`): `A16_BlockH4` = `575.3089 Gw/s` (`90.612%` Triad, `99.4732%` of `A16_axis`, `0` syndrome errors, `0` `int64` mismatches).
- **Programmatic Report Table Cell Audit (`390` Cells Checked -> `S68-VER-02`):**
  - `370/390` exact match (`2/390` standard half-up vs half-to-even `.xxx5` ties: `L61` `5.09995 -> 5.1000` vs `5.0999`, `L125` `265.945 -> 265.95` vs `265.94`); **`18/20` routed-arm `z0 (%)` cells disagree with `rtx3080_s68_empirical_results.json` by `-0.08` to `+0.05` pp:**

| Line | Model | Routed Arm | Report `z0 (%)` | Raw JSON `small_weight_zero_pct` (2dp) | Drift |
| ---: | :--- | :--- | ---: | ---: | ---: |
| `49` | `SmolLM2-360M` | `A16_AdaptWeightOnly_1bit` | `83.14%` | `83.0979` (`83.10%`) | `+0.04 pp` |
| `50` | `SmolLM2-360M` | `A16_AdaptZeroCal_1bit` | `73.40%` | `73.3558` (`73.36%`) | `+0.04 pp` |
| `51` | `SmolLM2-360M` | `A16_AdaptZeroCal_2bit` | `21.29%` | `21.2832` (`21.28%`) | `+0.01 pp` |
| `52` | `SmolLM2-360M` | `Oracle_1bit` | `75.23%` | `75.1943` (`75.19%`) | `+0.04 pp` |
| `53` | `SmolLM2-360M` | `Oracle_2bit` | `17.46%` | `17.5173` (`17.52%`) | `-0.06 pp` |
| `65` | `Qwen2.5-0.5B` | `A16_AdaptWeightOnly_1bit` | `73.63%` | `73.5888` (`73.59%`) | `+0.04 pp` |
| `66` | `Qwen2.5-0.5B` | `A16_AdaptZeroCal_1bit` | `68.96%` | `69.0441` (`69.04%`) | `-0.08 pp` |
| `67` | `Qwen2.5-0.5B` | `A16_AdaptZeroCal_2bit` | `11.83%` | `11.8065` (`11.81%`) | `+0.02 pp` |
| `68` | `Qwen2.5-0.5B` | `Oracle_1bit` | `67.68%` | `67.6972` (`67.70%`) | `-0.02 pp` |
| `69` | `Qwen2.5-0.5B` | `Oracle_2bit` | `12.31%` | `12.3213` (`12.32%`) | `-0.01 pp` |
| `82` | `Qwen2.5-1.5B` | `A16_AdaptWeightOnly_1bit` | `84.10%` | `84.0579` (`84.06%`) | `+0.04 pp` |
| `83` | `Qwen2.5-1.5B` | `A16_AdaptZeroCal_1bit` | `75.59%` | `75.6124` (`75.61%`) | `-0.02 pp` |
| `86` | `Qwen2.5-1.5B` | `Oracle_2bit` | `5.52%` | `5.4775` (`5.48%`) | `+0.04 pp` |
| `99` | `Qwen2.5-3B` | `A16_AdaptWeightOnly_1bit` | `61.13%` | `61.0894` (`61.09%`) | `+0.04 pp` |
| `100` | `Qwen2.5-3B` | `A16_AdaptZeroCal_1bit` | `57.28%` | `57.2702` (`57.27%`) | `+0.01 pp` |
| `101` | `Qwen2.5-3B` | `A16_AdaptZeroCal_2bit` | `6.79%` | `6.8135` (`6.81%`) | `-0.02 pp` |
| `102` | `Qwen2.5-3B` | `Oracle_1bit` | `57.62%` | `57.5799` (`57.58%`) | `+0.04 pp` |
| `103` | `Qwen2.5-3B` | `Oracle_2bit` | `5.84%` | `5.7855` (`5.79%`) | `+0.05 pp` |

---

## 5. Adversarial Hardening, Mutation & Official Gates Matrix

| Verification Gate | Result | Exact Measured Evidence |
| :--- | :--- | :--- |
| **Exhaustive Structural Tamper Sweep (`SEC` + `FR0`)** | **PASS** | `224/224` tampers (`88` leaves, `9` nested dicts extra/del, `15` lists empty/append, re-signed SHA): `sec_bypass=[]`, `fr0_bypass=[]` |
| **Hostile Receipt & I/O Probes (`AUDIT-162B..167`)** | **PASS** | `5000`-digit int -> `RECEIPT_PARSE_ERROR`; `NaN` -> `CONSTANT_FORBIDDEN`; dup-key prereg/emp -> `DUPLICATE_KEY`; `"1/0"` & bad nested type -> `RECEIPT_SCHEMA_ERROR`; `chmod 500` -> `ATOMIC_WRITE_FAILED`; direct `read_regular_file_bytes` surrogate/NUL -> `INVALID_PATH`; hostile CLI (`123`, tuple, `[123]`, `--write --json`, `--write ""`, surrogate, NUL) -> `RC=2` clean JSON |
| **Direct API `verify_live_receipts` `bool`-in-`int` Probe** | **LOW (`S68-VER-03`)** | `exit_code=False`, `syndrome_errors=False`, `non_block_tensors_differ=False`, `max_stack_bytes=False`, `int64_bit_exact_mismatches=False`, `export_syn=False` all returned `(check=True, all_verified=True)` in memory (outer file SHA still protects disk CLI) |
| **4-Mode `-I` Parity + `umask 077`** | **PASS** | `-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error` all `RC=0`, `--write` mode `0o600`, byte-identical to disk cert |
| **Simulated GitHub Actions `chmod 644 *.json` CI** | **PASS** | `3/3` R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) `RC=0` across `test_rtx3080_s68_r5.py` + `--check` + `--verify-receipts` |
| **Official 4-Surface v2.1 ZBF (`82` vectors)** | **PASS (`82/82`)** | `CLI: 25/25`, `FR1: 19/19`, `FR0: 19/19`, `SEC: 19/19` (`bypasses=0, crashes=0`) |
| **Live `aletheia-fast-mutate` (`--guards require_ok --workers 4 --timeout 180`)** | **PASS (`75/75`)** | `rtx3080_s68_oracle.py`: `3/3` (`100.0%`); `rtx3080_s68_audit.py`: `72/72` (`100.0%`); `survived=0, timeout=0` |
| **Whole-File DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`)** | **FAIL (`S68-VER-01`, `174/187`)** | `rtx3080_s68_oracle.py`: `140/142` (`2` survivors: `L263`, `L608`); `rtx3080_s68_audit.py`: `34/45` (`11` survivors: `L143×2`, `L152×3`, `L320×1`, `L516×1`, `L520×1`, `L526×3`); reproduced twice identically |
| **Dual `audit-check --strict-ancestors --safety-scan --scripts`** | **PASS (`2/2`)** | Both `aletheia-fast-mutate` and `aletheia-fix-lean-gates-v2`: `STATUS: PASS`, `RC=0`, `0` safety findings, `0` ancestor permission findings, `2/2` R4 scripts bit-identical |

---

## 6. Exact Detail of the `13` Surviving Whole-File DFS AST `BoolOp` Mutants (`S68-VER-01`)

1. `rtx3080_s68_oracle.py:263` (`Or`, `SUBCOND_DEL[1/3]`): deleting `len(ts) != 20` lets `"2026-11-24T16:29:04extraZ"` pass `_parse_iso_utc_seconds` because `test_rtx3080_s68_r5.py:75–91` only tests non-`"Z"` or length-20 strings.
2. `rtx3080_s68_oracle.py:608` (`And`, `SUBCOND_DEL[9/11]`): deleting `_to_q(s2_b4["gweights_per_s"]) >= Fraction(570, 1)` survives because `test_rtx3080_s68_r5.py:284` mutates `gweights_per_s` to `Fraction(560, 1)`, which is already `< 0.92 * 615.6310 = 566.38` (clause `[10]`).
3. `rtx3080_s68_audit.py:143` (`Or`, `SUBCOND_DEL[1/3]` `parts[0] != "/"`, `SUBCOND_DEL[2/3]` `".." in parts` — `2` mutants): `test_rtx3080_s68_r5.py:616–617` runs without mocking `os.lstat`/`os.readlink`, so Linux `/var` (non-symlink) returns `parts` unchanged anyway.
4. `rtx3080_s68_audit.py:152` (`Or`, `OP_SWAP`, `SUBCOND_DEL[0/2]` `not stat.S_ISLNK(st.st_mode)`, `SUBCOND_DEL[1/2]` `st.st_uid != 0` — `3` mutants): `test_rtx3080_s68_r5.py:624–627` mocks `os.lstat` without mocking `os.readlink`, so fall-through hits `os.readlink("/var") -> OSError(EINVAL)` on Linux, caught by `except OSError: return parts`.
5. `rtx3080_s68_audit.py:320` (`Or`, `SUBCOND_DEL[0/2]` `not stat.S_ISREG(st_tmp.st_mode)`): `test_rtx3080_s68_r5.py:582–588` only mocks `st_nlink=2`, never a non-regular `st_mode` (e.g., `S_IFIFO | 0o600`, `st_nlink=1`).
6. `rtx3080_s68_audit.py:516, 520, 526` (`And`, `SUBCOND_DEL[0/2]` `len(args) == 2` on `--check`, `--write`, `--verify-receipts`; plus `OP_SWAP` & `SUBCOND_DEL[1/2]` `args[0] == "--verify-receipts"` on `L526` — `5` mutants): `test_rtx3080_s68_r5.py:717–726` lacks 3-arg CLI rejection cases (`["--check", p, "x"]`, `["--write", p, "x"]`, `["--verify-receipts", d, "x"]`) and a 2-arg unknown-flag case (`["--bogus", str(STUDY_DIR)]`).

---

## 7. Clean-Room Post-Audit Hygiene Confirmation

- Private temp snapshots `/tmp/sa_audit168_*`: `0` remaining (`SNAPS_LEFT=[]`).
- Read-only target `expedition/track-s68-zero-cal-adaptive-blockh4-router-and-ptx/`: `10/10` files byte-identical, `PYC=0`, `ELF=0`.
- `AUDIT_LOG.md`: strictly untouched.
- GPU utilization during audit: `0` calls (`0` GPU touch).
