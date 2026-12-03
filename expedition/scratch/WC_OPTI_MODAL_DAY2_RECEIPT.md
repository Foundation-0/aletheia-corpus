# Receipt: `WC-OPTI-MODAL-DAY2` — Live Modal `1x H200` + `16-vCPU` Day-2 Waterfall (`Foundation-0/wc-opti`)

- **Date (UTC):** `2026-12-03`
- **Agent:** `opti-modal-day2` (`CUDA_VISIBLE_DEVICES=""` locally, `0` local GPU, `<= $4.00` cap, `<= 2` GPU runs)
- **Target Repo:** `Foundation-0/wc-opti` (`isPrivate == true`), branch `main`
- **Commit SHA:** `6000a0313885c1a7f2d9c9df104ea81c6be6ce63`
- **Issue #2 Comment:** `https://github.com/Foundation-0/wc-opti/issues/2#issuecomment-7372304916`
- **Pinned Upstream HALO:** `whitecircle/halo@competition` (`v1.3.0`, commit `2e91de0e3aab1387d608845ecc3ec119c7924775`)
- **Experiment Folder (`weft-loom` layout):** `experiments/round_02_modal_h200_day2_waterfall/` (`PREREGISTRATION.md`, `REPORT.md`, `results.json`, `verify.py`) + `experiments/INDEX.md`

## 1. Modal Hardware, Cache Volume & Exact Spend Ledger

| Item | Verified Value |
|---|---|
| Provider & Volume | Modal (`mlabs` profile), warm persistent volume `wc-opti-cache` (`/vol`, `$0` weight re-downloads) |
| Container Image | `public.ecr.aws/whitecircle/halo:hopper-1.3.0` (`PyTorch 2.11.0+cu130`, `CUDA 13.0`, `Triton 3.6.0`, `Transformers 5.24.1`) |
| GPU Hardware | `1x NVIDIA H200` (`sm_90`, `143,771 MiB` VRAM, `700.00 W` cap, Driver `620.70.06`, `$4.54/hr`) |
| CPU-Only `P1` Run (`cpu=16, 32 GiB`) | `163.205 s` -> **`$0.0458`** (`0` GPU cost; also inspected live `Inkling-2-Mini` classes & caught `BatchEncoding` `Mapping` bug) |
| Bundled `H200` Run (`day2-h200-r1`, `1/2` runs) | `846.306 s` -> **`$1.0673`** (`37.39 s` kernel suite + `7` E2E stages across `8192x1` & `1024x1`, `stopped_early=false`) |
| **Total Modal Spend** | **`$1.1131`** (`27.8%` of `$4.00` cap, `1/2` GPU runs used, `0` local GPU) |

## 2. Verified Live `H200` E2E & Kernel Waterfall Summary

### A. Stacked E2E `inkling2-mini-sft-lora-1gpu` (`compare.py measure`, `25` steps, `n=20` steady `6..25`)
- **`8192x1` (`163,840` steady tokens):**
  - `baseline_warm`: `2,740.62 tok/s`, `2,982.48 ms/step` (`mean 2,989.10 +- 30.67`), `84.212 / 87.707 GiB`, `2,159.55 J/step` (`3.793 tok/J`), `exact match`.
  - `day1_glu_head` (`MIN_TOKENS=4096`): `3,039.43 tok/s` (`1.1090x`), `2,662.32 ms/step`, `70.508 / 70.695 GiB` (`-13.70 / -17.01 GiB`), `1,935.30 J/step`.
  - `day2_glu_head_p2a`: `3,063.60 tok/s` (`1.1178x`), `2,662.66 ms/step` — honest `atexit` counter proved `P2a calls=0` (1-GPU Mini recipe loads BF16 expert weights, not `frozen_quantized_experts`, `0` overhead).
  - **`day2_stacked` (`+glu+head+P2b Triton`, `5,376` AttnRes + `4,801` MsgGate calls):** **`3,564.00 tok/s` (`1.3004x`, `+30.04%`)**, **`2,295.47 ms/step`** (`mean 2,298.54 +- 10.45`, **`-687.0 ms/step`**), **`62.483 / 62.705 GiB`** (**`-21.73 GiB` alloc / `-25.00 GiB` res VRAM**), **`1,685.36 J/step` (`-21.96%`, `4.861 tok/J` `+28.2%`)**, `step1_loss` `0.042%` Δ, `mean_loss` `0.098%` Δ, `max|Δloss|=0.002399`, `batch_digests` 100% identical, `exact match`.
- **`1024x1` (`20,480` steady tokens):**
  - `baseline_warm`: `1,100.31 tok/s`, `929.48 ms/step`, `53.628 / 54.490 GiB`, `636.83 J/step`.
  - `day1_glu_head` (`MIN_TOKENS=4096` guard): `1,094.59 tok/s` (`0.9948x`, `-0.52%`, cured Day-1 `-5.82%` regression), `581.80 J/step` (`-8.64%`).
  - **`day2_stacked`:** **`1,108.94 tok/s` (`1.0078x`, `+0.78%`)**, `921.18 ms/step`, **`52.708 / 53.221 GiB` (`-0.92 / -1.27 GiB`)**, **`560.61 J/step` (`-11.97%`, `1.827 tok/J`)**, `step1_loss` `0.690%` Δ, `mean_loss` `0.120%` Δ, `exact match`.
- **2-Point E2E Geomean (`1024x1`, `8192x1`):** **`1.1448x` raw** (`1.1404x` HALO `1%` noise-clamped).

### B. Live `H200` Kernel Waterfall (`P2a`, `P2b`, `P3`, `37.39 s`)
- **`P2a` `TwoTierFrozenBankCache` (`24L` Inkling-2-Mini NVFP4, `48` real banks, `288` calls):** Uncached `3,137.04 ms` (caught HALO `K=1152 % 256 != 0` eager fallback on `down_proj`!) vs Day-1 LRU `16 GiB` `1,958.06 ms` (`1.602x`, `160` evict) vs `P2a 16 GiB` `1,665.98 ms` (`1.883x`, `+17.5%` over Day-1 LRU) vs **`P2a 24 GiB` Step-1 `844.75 ms` (`3.714x`, `72` dequants `-75%`) & Steady Step-2 `521.84 ms` (`6.011x`, `-2,615.2 ms`, `48` dequants `-83.33%`, `0` evict, `0 B` inter-layer Tier-0, `Δ=0.0` BIT-EXACT)**; single-bank 9-pass `[128, 2304, 2304]` **`3.320x`** (`18.43 -> 5.55 ms`, `Δ=0.0`).
- **`P2b` Real Triton `tiled_attnres` & `fused_msg_gate_combine` (`H=2304`, fwd+bwd):** `BlockAttnRes` **`2.13–2.25x`** (`N=1024..12800`, `-254..-3,094 MiB`, up to **`7.73x`** extra VRAM cut); `MsgAttnRes` **`2.36–2.49x`** (`-198..-2,475 MiB`, up to `4.35x` extra VRAM cut, `fwd_cos=1.000000`, `bwd_cos=1.000000`, full `q_grad` `max|Δdq|=1.05e-5`); `MsgGate` **`1.234x` (`1k`) / `1.924x` (`8k`) / `1.984x` (`12.8k`)** (`max|Δbwd|=0.0`). Edge cases `K_prev=0` & weighted FP32 `N=4096` verified.
- **`P3` `GrpoTreePlan` (`G=8, P=1024, L=512`, `12,288 -> 5,120`, `2.40x` cut, `6L` BF16 `H=2304, V=65536`):** **`13.97 ms`** vs `23.88 ms` naive full (`1.709x`, `-3,337.5 MiB`) & `18.53 ms` naive leaf (`1.326x`, `-283.5 MiB`); FP32 `Δlogit=0.0, Δlogp=0.0`; BF16 `Δlogit=9.77e-4, Δlogp=4.88e-4`; **`0.0` sibling leak** (`c1` mutated drift `0.118`).

### C. Real `16-vCPU` `P1` (`arrow_tok_pack.py`, `Inkling-2-Mini` Fast Tokenizer)
- **`pinned_1t`:** **`1.654x`** (`1.9905 -> 1.2037 s`, `3,323.1 rows/s`, `3,920 -> 2` FFI calls, bit-exact `digest_rows()` SHA-256 `c90f2646...`).
- **`rayon_16t_single_proc`:** **`8,521.2 rows/s` (`1.533 M tok/s`, `1.8777 s`, `8` FFI calls)**.
- **`mp_16_workers_pinned_1t` (`spawn` fresh pool/call):** `1.036x` (`19.79 -> 19.11 s`, bit-exact `ed5a5321...`; honest `~18 s` per-call `spawn` import overhead disclosed). Fixed real `transformers` `BatchEncoding` `Mapping` bug in `src/wc_opti/arrow_tok_pack.py`.

## 3. Quality, Hygiene & Parity Gates
- `3x -I -B` (`-I -B`, `-I -O -B`, `-I -B -W error`): `tests/test_opti_v1.py` (`8/8 × 3`, all `src/wc_opti/*.py < 150 LoC`), `tests/test_opti_synth_v2.py` (`5/5 × 3`), `experiments/round_02_modal_h200_day2_waterfall/verify.py` (`PASS × 3`, bit-identical `sha256:b28fe5f128a027f052474c36c16569a80b6cc410937b484b4938ad26ad0f9135`).
- `scripts/check_submission_readiness.py --json`: **`passed: true`** (`53` files, `2` manifests, `0` errors).
- `aletheia audit-check "$HOME/Projects/wc-opti" --safety-scan --include-host-hygiene`: **`status=PASS`** (`54` files, `0` leaks, `0` pycache, `0` CRLF, `0` findings).
- *Energy disclaimer:* Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
