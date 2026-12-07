# AUDIT-206-GPU-GROK47 — Independent Cross-Family Verification of `Track S106` Phase 1B + Phase 2 Blind Held-Out RTX 3080 Gauntlet

- **Report ID:** `AUDIT-206-GPU-GROK47`
- **Date:** 2026-11-25
- **Target:** `track-s106-sphere-denom-pi-forces/gpu_eval/` (`10` frozen files, `0` subdirs; verified 10/10 SHA-256 unchanged pre/post following `#2865` strict kill-gate update)
- **External Collaborator Provenance:** xAI Grok 4.7 Build Fast (`grok-4.7-build-fast`, `--reasoning-effort low`, Grok CLI `1.0.92`, session `01a212e8-fc0d-7ed0-9333-d3718cf22acd`, strict read-only `--disallowed-tools search_replace`, CPU-only `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, zero-model-pollution clean-room prompt per `SOP-11`)
- **Verdict:** **`VERIFIED_WITH_NITS`** — All 10 frozen files match pre=post SHA-256 (`0` bytes changed, `0` `__pycache__`, `0` weights), 3-mode `-I` verifier + R5 (`5/5`) + `aletheia audit-check --strict-ancestors --safety-scan` (`PASS`, `0` findings) all pass, all `117/117` arms (`syndrome_errors=0`, `oob_groups=0`, `non_block_diffs=0`), CS-08 per-matrix overhead & 90/90 report table rows, inner digests, anti-snooping telemetry, both runner and strict kill-gate verdicts (`H1=FALSIFIED, H2a=FALSIFIED, H3a=PARTIAL, H3b=FALSIFIED, H3c=FALSIFIED, H4=FALSIFIED`), and CPU Layer-1 `dc_max = 44.28125` (`1,960.83×`) reproduce independently. Remaining non-grade-flipping nits recorded below (notably `rt_err` max-abs float32 `2.707e-06` vs unattributed report `3.57e-13`, `pilot_receipt ended_utc` 1s after `locked_utc`, and minor prose/metric detail nits).

---

The bundle is intact, the strict kill-gate grades recompute, `aletheia audit-check` passes, and the Layer-1 column scale is reproduced (`dc_max = 44.28125`). Remaining nits do not flip any strict grade: the pilot lock is 1 second before the pilot receipt ends, and the report’s `rt_err = 3.57e-13` is tighter than the float32 max-abs round-trip measured here (`2.707e-06`).

## 1. Frozen Integrity (`pre = post`)

Ten files, zero subdirs, no `__pycache__`, no `.safetensors` / `.bin` / `.pt` binaries in `gpu_eval/`. Every file's SHA-256 after the tests and Layer-1 load matched the pre-image taken at start (`0` bytes changed).

| File | Bytes | Lines | Mode | SHA-256 |
|---|---:|---:|---|---|
| `mlos_zone_b_gauntlet_receipt.json` | 2,627 | 91 | 600 | `d645834d0d8c596d3490968453a144cb14899971ac3e59905c0e834bfffa2638` |
| `mlos_zone_b_pilot_receipt.json` | 2,630 | 91 | 600 | `b5e57872f3fe1b5e0523aec4603171c8ef1716b7b77394976dc6671711dd5137` |
| `s106_blind_gauntlet_results.json` | 85,198 | 1 | 600 | `ec49d4a76008e1ab968d68d7923e6e9ec7ddd2e18ae8b29917f43adc310a742b` |
| `s106_frozen_pilot_params.json` | 44,105 | 1 | 600 | `b075337a70367408f23f4be5188b1f0c2c73e2ce61dd11b6d94637857bb836ef` |
| `s106_phase1b_pilot_lock.py` | 22,329 | 523 | 644 | `137c6a72be373df3348d95d2c7b46746246ba2a377ff1278196cfcd03198065e` |
| `s106_phase2_blind_gauntlet.py` | 54,421 | 1,202 | 644 | `f066f28b632e83a0e01612e947443c03be560953a0e10d3453371908c2c00921` |
| `s106_quant_ops.py` | 33,725 | 816 | 644 | `9eebf4843f294f7dd279d45668ab58cb4759807362f1c726e5af9a1e74848144` |
| `test_s106_gpu_eval_r5.py` | 7,341 | 161 | 644 | `17f24dc4afb19a5edf63e8382a98bf8ba8ee7c910f093cc620e557889a72aaf3` |
| `verify_s106_gpu_eval.py` | 22,415 | 473 | 644 | `af45d8785ab3c68719a2959c92611d0f36f92e4cc8188eeeb06ca2be4d6acd2c` |
| `REPORT_GPU_EVAL.md` | 20,853 | 176 | 644 | `4dd2c659c9fdec600ab2640bed552ed3bbdff649fee35112601f92777390f393` |

`REPORT_GPU_EVAL.md` §5 lists the 9 sibling files: all 9 SHA-256s, byte counts, line counts, and modes match disk bit-for-bit (`SEC5_BAD 0`; the report does not hash itself). `PREREG_SPHERE_PI_FORCES_V1.md` SHA-256: `ac3e62116bc4841320d2c713787c23568beed1ae738bf9b284b7f0c2a118d72a`.

## 2. Verifier, R5, AST & `aletheia audit-check`

| Invocation | `verify_s106_gpu_eval.py` | `test_s106_gpu_eval_r5.py` |
|---|---|---|
| `python3 -I -B` | exit 0, `S106_GPU_EVAL_OK arms=117` | `5/5 OK`, 0.044 s |
| `python3 -I -O -B` | exit 0, identical JSON | `5/5 OK`, 0.041 s |
| `python3 -I -B -W error` | exit 0, identical JSON | `5/5 OK`, 0.043 s |

Verifier stdout (all 3 modes): runner `H1 FALSIFIED`, `H2a/H3a/H3b/H3c PARTIAL`, `H4 FALSIFIED`; strict `H1/H2a/H3b/H3c/H4 FALSIFIED`, `H3a PARTIAL`.

- **AST & String Hygiene:** 0 bare `assert`s in every `.py`, 0 CRLF, 0 `/home/`, 0 `~/`. Non-ASCII appears only in the report (`429` B) and two phase scripts (`4` B and `6` B). Text substrings `.safetensors`/`.bin`/`.pt` appear only as extension guards in `s106_quant_ops.py` and `test_s106_gpu_eval_r5.py` (`test_05` passed).
- **`aletheia audit-check` (`gpu_eval/` before `--scripts verify_s106_gpu_eval.py test_s106_gpu_eval_r5.py`, `--strict-ancestors --safety-scan`):** **exit 0, `status=PASS`**. `10` files scanned (`5` Python, `4` JSON), `2/2` scripts passed, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `bare_assert_count=0`, `syntax_error_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`, `symlink_count=0`.

## 3. Independent JSON Digests, Anti-Snooping & Zone-B Hardware Receipts

Recomputed from canonical JSON minus digest field without importing `verify_s106_gpu_eval.py`:

| Check | Result |
|---|---|
| `pilot_params_sha256` | `26a40bee5224a77c3580998b6bbe2ae5ede7092e944b58c4df6a36d1d75ef27e` (matches canonical body) |
| `result_sha256` | `dab0b4fd8703cb27545b26bc0965957107600bb577ff9d77d68aeae3a88375c3` (matches canonical body) |
| Cross-file links | Gauntlet links exact pilot file SHA (`b075337a...`) and inner pilot SHA; both pin `PREREG_SPHERE_PI_FORCES_V1.md` SHA |
| Pilot scope & integrity | `pilot_models_used = [synthetic_gaussian_N01, Qwen/Qwen2.5-0.5B]`; `held_out_models_touched = []` |
| Global arm accounting | `117/117` (`39 × 3`), `syndrome_errors=0`, `oob_groups=0`, `non_block_diffs=0` (`global_integrity` agrees) |

| Receipt | Clean | Anomalies | Exit | VRAM | Thermal | Window (UTC) |
|---|---|---|---:|---|---|---|
| Pilot Zone B | `true` | `[]` | 0 | `0 -> 0` | `false` | `2026-11-25T10:57:58Z` → `11:04:42Z` |
| Gauntlet Zone B | `true` | `[]` | 0 | `0 -> 0` | `false` | `2026-11-25T12:23:51Z` → `13:26:25Z` |

`locked_utc = 2026-11-25T11:04:41Z` precedes gauntlet start (`12:23:51Z`) and `gauntlet_completed_utc` (`13:26:23Z`). (Nit: pilot receipt `ended_utc` is 1 second after `locked_utc` — verifier checks `locked < completed`.)

## 4. CS-08 Bit Accounting & `H2a` Speedups

`SphereMap` overhead is `16*(m+n+1)/(m*n)` (FP16 row scales, FP16 column scales, one global RMS), element-weighted across all `model.layers.*_proj.weight` matrices in safetensor headers:

| Model | Matrices | Weights | Mean `SphereMap` Extra `bpw` |
|---|---:|---:|---:|
| `HuggingFaceTB/SmolLM2-360M` | 224 | 314,572,800 | `0.02761556` |
| `Qwen/Qwen2.5-1.5B` | 196 | 1,310,195,712 | `0.01409553` |
| `Qwen/Qwen2.5-3B` | 252 | 2,774,532,096 | `0.01079014` |

Matrix and weight counts match JSON identically. `round(payload + extra [+ LUT], 5)` matched every arm, including per-128 `A16` `2.87403 + 0.125 = 2.99903` (report `2.9990`), `sp_E8_pow07_2b` (`1.97446 + extra`), and `h4_sp_A16_128_hodge_45b` (`4.46976 + extra`). Trained `S³` codebooks include `2048*8/N` amortized bits. `sp_CartLM_3b` is `3 + extra`: `3.02762` (SmolLM2), **`3.01410`** (`Qwen2.5-1.5B`, matching `#2865`'s `3.0141 bpw`, `+0.014` over 3.0), `3.01079` (`Qwen2.5-3B`).

Stored `H2a` throughput ratios recompute verbatim: GPU `2.5292/1.8661 = 1.355×`, CPU `0.0452/0.0407 = 1.111×`, L1 table `36.7443/1.8661 = 19.69×` (report `19.7×`).

## 5. Independent Verdict Re-Derivation & Report Table Check

Both runner verdicts (`preregistered_verdicts`) and strict kill-gate verdicts (`_strict_kill_gate_verdicts` + `REPORT_GPU_EVAL.md`) match independent recomputation:

| Hypothesis | Runner | Strict | Independent Audit Evidence |
|---|---|---|---|
| `H1` | `FALSIFIED` | `FALSIFIED` | `10%` KL at `>=2 SE` fails on `3/3`; bitrate-saving OR fails (Smol save `0.0974 bpw < 0.10`, Qwen saves `0.111`/`0.114` do not match KL within `2 SE`); best static SphereMap lattice WikiKL vs `p128_A16_3b`: `1.014/0.567/15.735` vs `0.437/0.311/0.518`; `H1-P2` Spearman $\rho_{\max}$ = `-0.435` / `+0.332` / `-0.099` (`< 0.60`). |
| `H2a` | `PARTIAL` | `FALSIFIED` | SNR `+2.206/+2.204/+2.195 dB` vs numerator-$\pi$ (`2.5 bpw`) and `+0.027/+0.028/+0.031 dB` vs k-means with `0` LUT bytes, GPU decode `1.355× > 1×`; kill fires because `2.0 bpw EQ(S³)` loses KL to `Cart-LM + SphereMap` on `3/3` (`9.96 vs 6.90`, `6.82 vs 3.40`, `20.17 vs 15.22`). Runner stopped at "near k-means" without checking the KL kill. |
| `H3a` | `PARTIAL` | `PARTIAL` | `E8` typical SNR `+0.247/+0.248/+0.247 dB`, heavy SNR `+0.268/+0.370/+0.347 dB` (`< +0.40 dB` on `3/3`); KL `>=3%` at `>=2 SE` on both texts holds on `2/3` (`SmolLM2 -19.41%/-31.91%`, `Qwen1.5B -8.23%/-13.53%`, not `Qwen3B -1.09%/-3.61%`). |
| `H3b` | `PARTIAL` | `FALSIFIED` | Only `SmolLM2 A16` clears `3%` at `>=2 SE` (`wiki +11.96% z=6.28`, `Py +13.03% z=7.21`); zero improvement on `Qwen1.5B` and `Qwen3B`. Locked kill ("zero KL improvement or degradation across `>= 2/3`") triggers `FALSIFIED`. |
| `H3c` | `PARTIAL` | `FALSIFIED` | SNR beats k-means and Coulomb by `>= +0.075 dB` on `3/3`, but significant KL win vs k-means holds only on `Qwen3B`; `SmolLM2` and `Qwen1.5B` lose KL (`>= 2/3`), firing kill. |
| `H4` | `FALSIFIED` | `FALSIFIED` | `h4_sp_A16_128_hodge_3b` trails `sp_E8_pow07_3b` and `p128_A16_3b` on `3/3` (avg KL `1.279 vs 1.164 vs 0.408`; `0.505 vs 0.464 vs 0.265`; `20.070 vs 16.176 vs 0.617`). |

All `90/90` parsed table rows (`30` arms × `3` models) in `REPORT_GPU_EVAL.md` match raw JSON at printed precision (`TABLE_CHECKED 90`, `MISM 0`). In `h1_p2_per_layer_kurtosis_vs_kl`, `Qwen2.5-3B` Layer-1 `single_layer_wiki_kl = 15.810945` (vs `0.016003` on SmolLM2 Layer 1 and `0.078841` on Qwen1.5B Layer 1; mean excess raw kurtosis `15.9865`). Spearman values match JSON to 3 decimals.

## 6. Live CPU Inspection of `Qwen/Qwen2.5-3B` `model.layers.1.mlp.gate_proj.weight`

Loaded strictly read-only via `safetensors.safe_open(..., framework="pt", device="cpu")` (`torch.cuda.is_available() == False`) from offline `model-00001-of-00002.safetensors`, shape `(11008, 2048)`, `bfloat16`, evaluated with `spheremap_forward` / `spheremap_inverse` in `s106_quant_ops.py` (`n_iter=8`, `H_64`):

| Quantity | Measured (CPU Live) | `REPORT_GPU_EVAL.md` §2 |
|---|---|---|
| Raw kurtosis | `25.8912` | `25.9` |
| Post kurtosis | `3.0641` | `3.06` |
| `dr` min / max (spread) | `8.571e-05` / `9.937e-02` (`1,159.3×`) | `[8.57e-5, 9.94e-2]` (`1,160×`) |
| `dc` min / max (spread) | `1.189e-02` / **`44.28125`** (`3,725.3×`) | `[1.19e-2, 4.43e+1]` (`3,722×`, `dc_max=44.3`) |
| `dc_max²` amplification | **`1,960.83×`** | `1,962×` (`44.3²`) |
| This matrix scale overhead | `0.009267 bpw` | *(model-mean extra `0.01079`)* |
| `rt_err` (max-abs vs float32) | **`2.707e-06`** | `3.57e-13` |

Kurtosis, `dr`, `dc_max = 44.28125`, and `1,960.83×` amplification reproduce directly. The quoted `rt_err = 3.57e-13` does not match max-abs float32 error (`2.707e-06`, due to float32 Hadamard + FP16 scale quantization in `ellipsoid_whiten_sinkhorn`); inverse remains cleanly closed without a broken scale path.

## 7. Nits (None Flip Any Strict Verdict)

1. Pilot receipt ends at `2026-11-25T11:04:42Z`, 1 second after `locked_utc = 11:04:41Z` (wrapper `mlos stamp-run` closes right after inner lock timestamp; gauntlet starts 79 minutes later at `12:23:51Z`).
2. `REPORT_GPU_EVAL.md:30` states `rt_err = 3.57e-13` without norm/dtype qualification; float32 max-abs round-trip measured on `s106_quant_ops.py` is `2.707e-06`.
3. Strict `H1` verifier branch drops the prereg "`OR >=0.10 bpw at matched KL`" clause (irrelevant here because both fail on `3/3` models).
4. Strict `H2a` verifier averages the two text KLs before comparing to `Cart-LM` (`EQ(S³)` loses on both texts individually too, so unchanged).
5. `H3a` sets `"KL passes, heavy SNR misses"` to `PARTIAL`; prereg kill text only spelled out the symmetric `"SNR rises, KL fails"` cell.
6. `H3c` pools standard errors via `hypot(se_a, se_b)`; SmolLM2/Qwen1.5B regressions are large enough that pooling does not change the `FALSIFIED` result.
7. `REPORT_GPU_EVAL.md:20` writes "`(-4.5%/-2.9% degradations)`" pairing `A16` Wiki (`-4.50%`) with `E8` Wiki (`-2.88%`) rather than one arm's `{Wiki, Python}` pair.
