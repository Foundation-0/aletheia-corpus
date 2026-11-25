# AUDIT-206-PHASE3-EXT — Dual Cross-Family Verification of `Track S106` Phase 3 (`EXP-Q05` + `EXP-Q06`)

- **Report ID:** `AUDIT-206-PHASE3-EXT`
- **Date:** 2026-11-25
- **Targets:** `track-s106-sphere-denom-pi-forces/gpu_eval_phase3_h5_h6/` (`11` frozen files, `0` subdirs) & unchanged sibling Phase-2 `track-s106-sphere-denom-pi-forces/gpu_eval/` (`10` frozen files, `0` subdirs)
- **External Collaborator Provenance (Independent Dual Cross-Family, Strictly Read-Only CPU-Only `CUDA_VISIBLE_DEVICES=""`, Zero GPU Exec, Zero-Model-Pollution Prompts per `SOP-11`):**
  - **Auditor 1:** xAI Grok 4.7 Build Fast (`grok-4.7-build-fast`, `--reasoning-effort low`, Grok CLI `1.0.92`, `--disallowed-tools search_replace`)
  - **Auditor 2:** Zhipu GLM 5.3 (`zai-glm-5-3`, Mistral Vibe CLI `vibe 3.1.4`, `--enabled-tools bash --enabled-tools read_file`)
- **Verdict:** **`VERIFIED_WITH_NITS`** (`2/2` independent external auditors concordant; `0` data/verdict/integrity blockers; minor prose-rounding/wording nits in `REPORT_PHASE3_H5_H6.md` only) — All `11/11` Phase-3 SHA-256 digests unchanged pre/post, sibling Phase-2 `gpu_eval/` untouched (`10` files, `0` subdirs, `REPORT_GPU_EVAL.md @ 4dd2c659c9fdec600ab2640bed552ed3bbdff649fee35112601f92777390f393`), `0` `__pycache__`, `0` weights, `verify_s106_phase3.py --json ×3 -I` byte-identical (`1,263` B, `9b1b22cc35b54161...`), `test_s106_phase3_r5.py` **`5/5 OK ×3 -I`**, `aletheia audit-check . --strict-ancestors --safety-scan --scripts verify_s106_phase3.py test_s106_phase3_r5.py` **`PASS` (`0` findings)**, and independent raw-JSON + evaluator-code audits confirm every SHA, receipt, arm (`48 + 26 + 4`), parameter count (`10,818,432`), and literal locked verdict (`H5a`, `H5b`, `H6a`, `H6b_part1`, `H6b_part2`: `FALSIFIED`; `H6c`: `CONFIRMED` on Criterion A).

---

## 1. Frozen `11/11` File Digests (Pre = Post) & Sibling Phase-2 Status — `PASS`

| File | Mode / Bytes / L | SHA-256 (Pre == Post) |
|---|---|---|
| `h5_locked_protocol.json` | `0o600` / `2,250` / `1` | `546c14f449f693452144e1f1417d62043d47c0127aba7bad872716611ea82edd` |
| `h6_locked_protocol.json` | `0o600` / `2,483` / `1` | `82f6e4cccb3e96bbd0943bd6f77d128b24d941a1e53fbf26d5efabb22f683806` |
| `mlos_zone_b_h5_receipt.json` | `0o600` / `2,627` / `91` | `eaa3fdc8533e2ac6a3eb4c592eb8933027e529a2ddeffbe07cce2209a6feffc2` |
| `mlos_zone_b_h6_receipt.json` | `0o600` / `2,631` / `91` | `d733647a98f28f27b40f8a2313075ecb30339630a15c6b1e56f67eaeb6e5d119` |
| `REPORT_PHASE3_H5_H6.md` | `0o644` | `2764df406b2723cb1c6f0e132ae6f518b716169daf1fbbd50d3b3c98be6f5901` |
| `s106_h5_flow_sphere_eval.py` | `0o644` / `22,023` / `418` | `074d46ec797f799448586918adfeb205a93d6bfa5258651765cbdc07b6e737fb` |
| `s106_h5_results.json` | `0o600` / `31,727` / `1` | `0acb1c3e4fd7d7e6675a636e61dd31d102c4ec4b0d5e7f229217875253db0a9b` |
| `s106_h6_hypersphere_arrangement_eval.py` | `0o644` / `29,946` / `558` | `639529b2019234f9722a4ed1d2715a03bf02bb7c77b02e725c77c571f1504d85` |
| `s106_h6_results.json` | `0o600` / `17,711` / `1` | `f8b6e2a163f88c95d518a51a2f94af02acd24fcb450ede55a9742f6de2664fc4` |
| `test_s106_phase3_r5.py` | `0o644` / `5,018` / `110` | `c5de0fa4b16c3e1855471adadb1ea403748c46e91e34b0270ea9c439d5789046` |
| `verify_s106_phase3.py` | `0o644` / `12,255` / `266` | `6fde1478cbe2c4456cad137aa9f789c6fe82fb95b06b70e2a506331f75271ab8` |

- **Sibling `gpu_eval/` (Phase 2):** `10` files, `0` subdirs, `REPORT_GPU_EVAL.md` SHA-256 `4dd2c659c9fdec600ab2640bed552ed3bbdff649fee35112601f92777390f393` — unchanged pre/post (`2/2` auditors).

---

## 2. Deterministic Suite, 3-Mode `-I` Parity & `audit-check` — `PASS`

- `verify_s106_phase3.py --json` across `-I -B`, `-I -O -B`, `-I -B -W error`: `rc=0 ×3`, empty stderr, **bit-identical** `1,263`-B stdout (`9b1b22cc35b54161…`), `ok=true`, H5 `48` arms, H6 `26` arms (`2/2` auditors).
- `test_s106_phase3_r5.py` across `-I -B`, `-I -O -B`, `-I -B -W error`: **`5/5 OK ×3`** (`0.018s` verbose run, `0` skips, `2/2` auditors).
- `aletheia audit-check . --strict-ancestors --safety-scan --scripts verify_s106_phase3.py test_s106_phase3_r5.py`: **`status=PASS, rc=0`** (`11` files, `4 .py`, `6 .json`, `r4_scripts=2/2`, `crlf=0, pycache=0, leak=0, syntax=0, bare_assert=0, unseeded_rng=0, json_err=0, ancestors=0, safety=0, path=0, symlinks=0`).

---

## 3. Independent Raw-JSON Re-Derivation & Code Review (`2/2` Auditors) — `PASS`

- **Inner Digests & Hardware Receipts:** Both auditors independently recomputed compact sorted-keys `result_sha256`:
  - H5: `676b4674890419906517f6e574d4bacbfd89d60835ef4846a676109577300c48` (`locked_utc=13:37:02Z <= completed=14:02:32Z`, receipt `13:36:59Z–14:02:33Z`, `1534369.018 ms`, `57 -> 67°C`, `clean_hardware_run=true`, `anomalies=[]`, `exit=0`, `compute_vram_mib 0 -> 0`).
  - H6: `5ab86f4ba833ba30ca29dc6118567a7d8208b054d419ffe6f4dec1473c5ca350` (`locked_utc=14:09:23Z <= completed=14:27:45Z`, receipt `14:09:20Z–14:27:47Z`, `1106793.118 ms`, `53 -> 71°C`, `clean_hardware_run=true`, `anomalies=[]`, `exit=0`, `compute_vram_mib 0 -> 0`).
- **All `74` LLM Arms + `4` Micro-LMs:** `48/48` H5 + `26/26` H6 (`24` held-out + `2` `Qwen2.5-0.5B` pilot) + `4/4` `H6c` runs have `0` syndrome errors, `0` out-of-ball groups, and `0` non-block diffs (`0` H5a per-model flag mismatches); matched-`bpw` checks match (`0` diff in H5a quads, `2.9989` vs `2.9990` depth schedule, max diff `0.00015` polar/eq).
- **Literal Locked Verdicts Re-Derived From Raw JSON:**
  - `H5a`: **`FALSIFIED`** (`0/3` configs, `0` partial-sig configs; Sinkhorn `_flow_quant` gauge-absorption identity verified mathematically in `s106_h5_flow_sphere_eval.py`; SNR spread `<= 0.0052%` across all 12 arms).
  - `H5b`: **`FALSIFIED`** (`amp >= 2` on `1/3`: `2.225644 / 1.454026 / 0.894808`; schedule `>= 8%` on `1/3`, `Qwen3B` `-16.4% Wiki / -55.4% Py`, reverse `4.18796/4.23582`).
  - `H6a`: **`FALSIFIED`** (`0.25` pilot min `0.42564 < 0.43510`; polar beats flat on `1/3` `Qwen3B` `-28.84% / -60.81%`, equatorial `0/3`).
  - `H6b_part1`: **`FALSIFIED`** (`32x8` Gaussian max `0.958507`, gap `~ -2.709 dB`, U(1) equivariance `1.000000 / 1.000000 / 0.999998` across `1,099,825,152` 4-blocks).
  - `H6b_part2`: **`FALSIFIED`** (`0/3` pass `>= 5%` over both native and random at 2b/3b).
  - `H6c`: **`CONFIRMED` via Criterion A** (recomputed `MICRO` parameter count exact `10,818,432` with `0` extra Hopf parameters & correct Hamilton `_quat_left` residual; Criterion A `true`: Hopf `2.661224 / 2.619703 <` Flat `2.934806 / 3.029539`; Criterion B `false`: PTQ KL `0.013475` vs `0.006337` nats).
- Every numeric table cell in `REPORT_PHASE3_H5_H6.md` matches the raw JSONs cleanly (`0` bare asserts in evaluator/verifier source).

---

## 4. Cosmetic & Procedural Nits (`0` Affect Integrity or Verdicts)

1. `REPORT_PHASE3_H5_H6.md` prints H6b-1 gap `-2.708 dB` (truncated vs `-2.7084..-2.7088`, rounds to `-2.709 dB`), rounds reverse-schedule ratio as `10x` (`~9.65–9.7x`), cites `temperature_gpu_c` from mlos receipts (`57->67` / `53->71°C`) whereas `nvidia_smi_pre/post` in results JSON sampled `57->69` / `54->77°C`, and writes exploratory `"hurts static SNR (-7.2 to -12.9 dB)"` quoting exploratory SNR (`-7.247 / -12.876 dB` on Qwen1.5B/3B, vs `+1.903 dB` on SmolLM2) rather than delta from static.
2. Receipt start timestamps lead `locked_utc` by `3 s` (`13:36:59Z < 13:37:02Z`, `14:09:20Z < 14:09:23Z`) while `locked_utc <= completed_utc` (`25m30s` / `18m22s` compute windows); `mlos` `receipt_sha256` fields (`9397f679…`, `c42c734a…`) are harness-attested.
3. Both auditors reviewed GPU evaluator paths read-only without re-executing live GPU workloads.
