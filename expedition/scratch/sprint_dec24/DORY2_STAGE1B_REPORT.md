# NVIDIA Nemotron Dory 2.0 4B — Stage-1B Option B+ Cloud Build & Local RTX 3080 Verification Report

- **Verdict:** **CLOUD BUILD, QUALITY, EQUAL-BYTE W8, & EXACT LOSSLESS PARITY PASS · OOD `MTP-4` `100+ tok/s` KILL GATE HONESTLY EXPOSED (`CS-06`) · 2 LOCAL SUB-SUITES DEFERRED BY HOST `NVRM 0x62` `[GPU requires reset]`**
- **Exact All-In Cloud Spend (Strictly Under Both Caps, ZERO Retries):**
  - **Nebius Token Factory (`Qwen/Qwen3-30B-A3B-Instruct-2507`, SQLite ledger):** **`$0.827907`** (`$0.822023` main `4,800` calls + `$0.005884` `36`-call smoke; cap **`<= $2.00`**, **`$1.172` under cap**; `0` failed/pending calls).
  - **Modal (`1× H200 141 GB`, `retries=0`, `max_containers=1`, volume deleted post-download):** **`$1.324347`** (`$0.001786` CPU image verify + `8.23 GB` base staging + **`$1.322561`** single H200 run [`836.81 s <= 1,050 s`, cap **`<= $1.80`**, **`$0.476` under cap**]).
  - **Combined Cloud Spend:** **`$2.152254`** (of `$3.80` combined ceiling; `$0.00` ongoing cloud storage).
- **Staged Local Laptop Release (`SOP-13` — NO Public HF Upload Yet, `WEIGHTS=0` in `expedition/`):**
  `$HOME/hf-releases/dory2-4b-crystalspec-stage1b/` (`model.safetensors = 3,049,876,280 B = 2.8403 GiB`, SHA-256 `439fdbb2e8a9ca90...`; `mtp4_sidecar_w8.safetensors = 19,170,192 B = 18.2821 MiB`, SHA-256 `9ed56efa4e5d6a7a...`; `12/12` `SHA256SUMS OK`).

---

## 1. Step 1 — Geometry Patch (`@dory-lyap-su2-probe`) & Sidecar Architecture Upgrade

Patched `dory2_stage1b_kit/{eagle_mtp_dory2.py, stage1b_train.py, test_stage1b_dryrun.py}`:
1. **Respected the `68.7°` `k=3 -> 4` Exit Rotation:** Zero penalty on `||h_4 - h_3||^2`. Folded `0-FLOP` directional readout alignment `0.02 * ||h_hat(k=1) - sg(h_hat(k=4))||_2^2` (`both at p=1.0`) and `25%`-step `k=5` clamped fixed-point stabilizer `0.05 * (||h_hat(5,clamped) - sg(h_hat(4))||_2^2 + 0.5 * ||s_5 - sg(s_4)||_2^2 / (||s_4||_2^2 + 1e-4) + KL(sg(z_4) || z_5))` reusing Prelude `I` (`layers 0..13`) once under `no_grad`.
2. **Fixed Hidden `2.59×` `norm_f.weight` Scale Mismatch + Cumulative Residual Chain in `MTP-4` (`0` Extra Bytes):** Inspection of real `model.norm_f.weight` revealed `mean=2.514, rms=2.590, max=7.625`. Reusing frozen `model.norm_f.weight` (`rms(z) * norm_f_w`) + detached cumulative residual chain `z_0 = rms(h) + up_0(u_0)`, `z_j = sg(z_{j-1}) + up_j(u_j)` preserves the exact `19,170,192 B` (`18.2821 MiB`) 5-tensor W8 sidecar budget while matching Dory's exact logit scale and channel anisotropy. Added `CrystalSampled` exact Leviathan/Chen rejection sampler.
3. **CPU `3× -I` Verification:** `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical (`549c5cdd83f4a030...`), `84/84` finite grads across all 6 loss terms (`sft, kd, mtp, aux, l_align, l_k5`), `reload_max = 0.0`, `7/7` `dory2_stage1b_kit/SHA256SUMS OK`, `0` bare asserts.

---

## 2. Step 2 — Scaled Nebius Token Factory Synthesis (`$0.827907 <= $2.00`)

Synthesized with `dory2_stage1b_run/synthesize_nebius_traces.py` (`Qwen/Qwen3-30B-A3B-Instruct-2507` @ `$0.10/$0.30` per 1M, atomic SQLite `BEGIN IMMEDIATE` spend ledger, key read strictly in-memory from `$HOME/Documents/aletheia/setup/chabi/nebius.txt`, `0` retries):

| Domain | Verified / Attempted | Yield | Total Tokens | Supervised Tokens | Max Len | Verification Witness |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `math` | `786 / 800` | `98.3%` | `311,300` | `252,572` | `740` | Exact integer `ANSWER:` match |
| `code` (Py/C/C++/CUDA) | `567 / 800` | `70.9%` | `279,540` | `227,458` | `778` | `ast.parse` (Py) / balanced block |
| `ifbench` (6 constraint rules) | `739 / 800` | `92.4%` | `253,900` | `197,468` | `600` | Deterministic format/JSON/count checks |
| `tool` (4 typed JSON schemas) | **`800 / 800`** | **`100.0%`** | `380,598` | `53,399` | `495` | Exact JSON + `0` Python literal leaks |
| `long` (`2.2K–7.4K` multi-needle) | `791 / 800` | `98.9%` | `3,787,559` | `148,378` | `7,420` | All 3 codes + exact `TOTAL=` sum |
| `prose` (raw non-chat technical) | `799 / 800` | `99.9%` | `443,879` | `443,080` | `825` | Continuous non-chat fluency (`>=150w`) |
| **Total Main (`800` rounds)** | **`4,482 / 4,800`** | **`93.4%`** | **`5,456,776`** | **`1,322,355`** | `7,420` | **`$0.822023`** (+ `$0.005884` smoke = **`$0.827907`**) |

Dataset JSONL: `dory2_stage1b_run/nebius_traces/stage1b_nebius_traces.jsonl` (`34,932,477 B`, SHA-256 `e1656d0948699613...`).

---

## 3. Step 3 — Single Hard-Capped Modal H200 Training Run (`$1.324347 <= $1.80`, `836.81 s`)

- **Pre-Launch CPU Dry-Run (`$0.001786`, `40.63 s`):** Verified `torch 2.15.0+cu132`, `triton 3.9.0 >= 3.7.1`, `fla-core 0.6.2 >= 0.5.2`, `FLA_TILELANG=0`, `chunk_gated_delta_rule` (native grouped-key `fla_repeat_qk=False` passed fwd+bwd parity at `T=1,8`), and staged pinned Dory 2.0 4B BF16 (`774` tensors, `8.23 GB`, rev `d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be`) onto Modal Volume.
- **Single H200 Run (`stage1b_run1`, `836.81 s`, `$1.322561`, peak HBM `24.68 GiB / 139.8 GiB`, `46/46` FP32 `A_log`/`dt_bias` verified every step):**
  - **Phase 1 (`425.67 s`, `23` opt steps × `grad_accum=4` = `92` examples + `23` `2K-7.4K` `last_loop` windows [`n_cont=8`] + `23` `k=5` clamped steps + `23` disjoint `wt2_cal`/`c4_cal` base-anchor KL steps):** Total loss `7.111 -> 2.385`.
  - **Phase 2 (`~314 s`, `679` frozen-backbone MTP-4 steps = `2,058,728` tokens + `32` batched on-policy `k=4` rollouts + W8 STE QAT final 18%):** MTP KL `6.1227 -> 0.9073`, `train_p1_acc` `26.35% -> 86.35%` (with `fake_w8=True`), W8 export rel-err `0.61%`.
- **H200 BF16 Before vs After (`MODAL_H200_RECEIPT.json`):**

| H200 BF16 Metric | Before (Base) | After (Stage-1B) | Delta / Verdict |
| :--- | :---: | :---: | :---: |
| `WT2` (`512` tok, `k=4`) | `6.3214` | **`6.1191`** | **`-3.20%` BETTER (PASS)** |
| `C4` (`512` tok, `k=4`) | `17.0872` | **`16.2614`** | **`-4.83%` BETTER (PASS)** |
| `k=1 -> 4` Top-1 Agreement (`1,024` tok) | `85.84%` | **`87.89%`** | `+2.05 pp` (`< 93%` gate; 23 P1 steps) |
| `clamped_k4` WT2 (`k=4 / 5 / 6 / 8`) | `6.796 / 8.328 / 12.650 / 32.131` | **`6.505 / 7.958 / 12.114 / 30.757`** | All 4 depths improved `-4.3%..-4.4%` |
| `8K` `last_loop` AR Flip (`128` tok) | `7.03%` | `8.59%` | `+1.56 pp` (23 `last_loop` steps insufficient) |

Downloaded `adapter.safetensors` (`424.6 MB`, SHA-256 `3dbe471522249b36...`), `draft.safetensors` (`37.7 MB`), `mtp-w8.safetensors` (`19,170,192 B`, SHA-256 `9ed56efa4e5d6a7a...`), and `STAGE1B_METRICS.json`; verified 100% SHA-256 match and **deleted Modal volume `dory2-stage1b-vol`** (`$0.00` ongoing burn).

---

## 4. Step 4 — Local RTX 3080 Requantization & Exact Equal-Byte W8 Ablation (`kaizen-delta-13`)

Executed under `systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0` + `host_resource_guard.py --min-mem-gib 12 --require-gpu-idle` (`0 B` teardown, `STAGE1B_W8_ABLATION.json`). Merged base BF16 + `405` Stage-1B adapter tensors on-the-fly (`38.75 s`) and dropped the falsified `72 KiB` `damp_diag_025` gauge adapter.

Tested **two strictly equal-byte (`3,049,760,000 B = 2.84031 GiB`, 0-byte delta!)** W8 allocations on top of the 10 pinned outlier MLP `down_proj` layers (`[3,6,8,10,27,29,34,36,43,51]`):
- **Arm A (`arm_a_blueprint_hdiag`, Winner):** Keeps `L0.out_proj`, `L18.z_proj`, `L21.out_proj`, `L3.up_proj`, `L5.k_proj` in W4; spends exact `+33.51 MiB` on late-layer `hdiag_mse` (`L31.down_proj`, `L35/37/50.out_proj`, `L12.k_proj`) in W8.
- **Arm B (`arm_b_uniq_top6`):** Stage-1A policy promoting `L0.out_proj` (`264.73×`), `L18.z_proj` (`120.07×`), `L21.out_proj` (`114.4×`), `L3.up_proj` (`104.0×`), `L5.k_proj` (`96.2×`) to W8.

| Checkpoint (`k=4` Held-Out PPL, `2.8403 GiB`) | `WT2-256` (vs Base BF16) | `C4-256` (vs Base BF16) | `Math-256` (vs Base BF16) | `WT2-1024` (vs Base BF16) | `k4` Geomean | `k=1->4` Agree (`4,080` tok) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Base BF16 (`8.23 GB`, Stage-1A ref) | `10.5536` (`1.0000×`) | `19.3163` (`1.0000×`) | `2.2761` (`1.0000×`) | `8.2255` (`1.0000×`) | `7.7418` | `87.28%` |
| Stage-1A W4A16 (`2.8405 GiB`) | `10.6905` (`1.0130×`) | `19.3268` (`1.0005×`) | `2.2730` (`0.9986×`) | `8.4779` (`1.0307×`) | `7.7728` | `87.28%` |
| **Stage-1B Arm A (Shipped, `2.8403 GiB`)** | **`10.3515` (`0.9808×`)** | **`19.0282` (`0.9851×`)** | **`2.2070` (`0.9696×`)** | **`8.2830` (`1.0070×`)** | **`7.5753`** | **`87.97%`** |
| Stage-1B Arm B (`uniq_top6` non-MLP, `2.8403 GiB`) | `10.3678` (`0.9824×`) | `18.9683` (`0.9820×`) | `2.2110` (`0.9714×`) | `8.2667` (`1.0050×`) | `7.5759` | `87.84%` |

- **Key Result:** The `2.84 GiB` W4A16 Stage-1B model **strictly beats the unquantized `8.23 GB` base BF16 model** on held-out `WT2` (`-1.92%`), `C4` (`-1.49%`), and `Math` (`-3.04%`), and slashes `WT2-1024` excess from `1.0307×` down to `1.0070×` (`4.4×` reduction). On `kaizen-delta-13`, once the 10 outlier MLP `down_proj` matrices are pinned to W8, Arm A and Arm B tie within `0.008%` geomean (`7.5753` vs `7.5759`), with Arm A shipped (and gaining `L18` fused `vkqz` kernel!).

---

## 5. Step 5 — Real RTX 3080 (`sm_86`) `CrystalSpec v7` + `MTP-4` Benchmark & Honest Law-4 Findings

Measured live on this `8 GiB` RTX 3080 (`task-191`, `task-203`, `task-219`, `task-228`; `CrystalDraft` vs PyTorch `MTP` parity `max_diff = 0.125`, `4/4` top-1 match; peak VRAM **`4,043 MiB = 3.948 GiB <= 4.2 GiB` gate PASS**):

### 5.1 Real E2E Throughput, Acceptance, & Exact Lossless Parity (`64` tok × `math/code/prose/chat`)

| Mode (`k=4` Target Unless Noted) | Mean `tok/s` | `E[L]` | Per-Head Accept (`p1..pL`) | Strict-Det Parity (`M=1` Exact) | Peak `smi` (`MiB`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Fused `sm_86` + Sparse `relu²` + CUDAGraph `k=4 M=1`** | **`53.06`** (`17.08 ms`) | `1.000` | — | Ref | `4,015` |
| **Lossless `k=4` + `MTP-4` (`L=3`, `M=4`)** | `43.75` (`0.824×`) | `1.626` | `[47.4%, 22.8%, 16.7%]` | **`0 / 144` mismatches** | `4,031` |
| **Lossless `k=4` + `MTP-4` (`L=3`) + `<5 µs` SAM** | `44.49` (`0.838×`) | `1.645` | `[50.1%, 23.7%, 14.3%]` | **`0 / 144` mismatches** | `4,031` |
| **Lossless `k=4` + `MTP-4` (`L=4`, `M=5`)** | `38.19` (`0.720×`) | `1.623` | `[45.9%, 21.1%, 16.7%, 12.5%]` | **`0 / 144` mismatches** | `4,043` |
| **Lossless `k=4` + `MTP-4` (`L=4`) + `<5 µs` SAM** | `37.73` (`0.711×`) | `1.663` | `[50.2%, 21.4%, 24.3%, 12.5%]` | **`0 / 144` mismatches** | `4,043` |
| **Lossless Sampled Rejection (`T=0.7, top_p=0.95`, `L=3`)** | `38.75` | `1.502` | — | **`TVD = 1.499e-15` (EXACT)** | `4,043` |
| **Lossless `k=1 -> 4` Self-Spec + Shared `I` + SAM** | `49.01` | **`3.154`** | **`p1 = 86.82%`** (`+4.12 pp` vs 1A!) | Exact rollback | `4,043` |
| **Adaptive `direct_margin` (`kbar_2.17` / `kbar_2.49`)** | **`75.62` / `69.28`** | — | `k_bar = 2.04 / 2.20` | `91.67% / 90.08%` FT agree | `3,9xx` |
| **Adaptive `direct_margin` + `MTP-4` (`L=3`)** | `56.40` / `44.17` | `1.571 / 1.748` | `k_bar = 2.31 / 2.97` | — | `4,043` |

### 5.2 Two High-Value Law-4 Scientific & Systems Findings (`CS-06`)
1. **Why `MTP-4` Missed the `100+ tok/s` OOD Gate (Domain-Breadth + Attention-Free Bottleneck):**
   Controlled `256`-token forced-teacher diagnostics (`task-203`) cleanly isolated the exact mechanism:
   - **In-distribution structured reasoning (`neb_math`):** `p1..p4 = [90.4%, 78.9%, 71.7%, 59.8%]` -> **`E[L=3] = 3.175`, `E[L=4] = 3.546`** (clearing the `>= 3.3` / **`114–118 tok/s`** target!).
   - **In-distribution prose (`neb_prose`):** `p1..p4 = [60.6%, 36.3%, 21.9%, 13.9%]` -> `E[L=3] = 1.968`.
   - **Out-of-distribution `WT2-eval` / `C4-eval`:** `WT2` `p1 = 35.5%` (`E[L] = 1.414`), `C4` `p1 = 13.9%` (`E[L] = 1.151`).
   - **Verdict:** A randomly initialized `18.87M` attention-free 1-layer MLP trained for 1.02 epochs (`2.06M` tokens) on 40 topics + 6 structured Nebius templates memorizes structured reasoning (`E[L4]=3.55`) but lacks both open-domain web/code breadth and attention context for OOD prose (`E[L]=1.63 < 1.65` break-even). By contrast, **attention-equipped `k=1 -> 4` self-speculation** ALREADY jumped **`p1: 82.7% -> 86.82%` (`+4.12 pp`), `E[L]: 3.005 -> 3.154`** on OOD prompts after just **23 Phase-1 backbone steps**! **Next-stage recommendation:** train an **attention-equipped 1-layer EAGLE-2/3 drafter** (or invest 100% of a Stage-2 H200 run into `200+` steps of `k=1 -> 4` self-distillation + open-domain pretraining corpus for `MTP-4`).
2. **Systems Discovery — `relu2_compact_kernel` Warp-`atomicAdd` Nondeterminism on `margin == 0.000` Ties (`task-219`):**
   Running identical `M=1` `k=4` twice (`run1` vs `run2`) produced `0/64` mismatches on `math`, but `45/64` on `code` (first flip at idx `18`), `32/64` on `prose` (idx `14`), and `7/64` on `chat` (idx `57`) due to warp-`atomicAdd` summation order permuting by 1 BF16 ULP on exact `margin == 0.000` ties. On strictly deterministic prompts (`M=1 run1 == run2`), ALL 4 `MTP-4` modes hit **`0 / 144` exact mismatches**, and exact sampled rejection hit **`TVD = 1.499e-15`** on real Stage-1B logits.
3. **Honest Host Hardware Block (`01:41:43 CST` `NVRM 0x62` `[GPU requires reset]`):**
   After `task-228` finished all 7 E2E modes cleanly (exiting at a 3.5 MiB teardown closure-ref check before JSON flush, now fixed in `bench_stage1b_e2e.py:844`), a concurrent host `leanchecker` RAM spike (`26 GiB` swap) coincided with an NVIDIA KMD `NVRM: NV_ERR_RESET_REQUIRED (0x62)` GCx fault on `GPU0`. `host_resource_guard.py` safely blocked subsequent GPU dispatches (`nvidia-smi` reports `2 MiB` / `[GPU requires reset]`). Consequently, (a) the post-teardown-fix `bench_stage1b_e2e.py` NVML `J/tok` JSON dump, (b) `run_stage1b_lyapunov.py` (local W4 `k=1..8` $\lambda_L$; H200 BF16 `clamped_k4` `k=4..8` already recorded above), and (c) `run_stage1b_longctx.py` (local W4 `1K–8K` NIAH + AR flip; H200 BF16 `8K` flip already recorded above) are ready to run cleanly once PI resets/reboots GPU0. *Energy disclaimer: Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).*

---

## 6. Verification & Artifact Digest Index

- `dory2_stage1b_kit/`: `7/7` `SHA256SUMS OK`, `3× -I` byte-exact (`549c5cdd83f4a030...`), `0` bare asserts, `PYCACHE=0`, `WEIGHTS=0`.
- `dory2_stage1b_run/`: `FINDINGS.md`, `STAGE1B_E2E_BENCH.json`, `STAGE1B_W8_ABLATION.json`, `MODAL_H200_RECEIPT.json`, `nebius_traces/NEBIUS_SPEND_RECEIPT.json`, `SHA256SUMS` (all verified), `0` bare asserts, `PYCACHE=0`, `WEIGHTS=0`.
- `$HOME/hf-releases/dory2-4b-crystalspec-stage1b/`: `12/12` `SHA256SUMS OK` (`model.safetensors = 439fdbb2e8a9ca90...`, `mtp4_sidecar_w8.safetensors = 9ed56efa4e5d6a7a...`).
