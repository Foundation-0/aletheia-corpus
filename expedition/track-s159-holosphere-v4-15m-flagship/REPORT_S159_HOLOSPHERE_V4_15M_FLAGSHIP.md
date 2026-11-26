# Track S159 (`EXP-Q41`) Report — Flagship `15M` Zero-HBM-Vocab `HoloSphere-V4` `19.66M`-Token Training Run & `SOP-13` Candidate Export

- **Protocol ID:** `PREREG-S159` ([PREREG_S159.md](PREREG_S159.md), `SHA-256 = b2628e0b82969de74f01db3f8d600c21dac3e7279504b0bf53eca346f6c8a611`, locked pre-GPU)
- **Verdict:** **`CONFIRMED`** (`G1_flagship_quality = True`, `G2_a16_secded_export_and_rollback = True`)
- **Result Digest (`result_sha256`):** `0fded0f4b9fe5442c6a93a4f35abeaa53bb6430a7cb7c6639ad19febf33e046c`
- **Hardware Platform:** Uncontrolled `NVIDIA GeForce RTX 3080 Laptop GPU` (`GA104M`, `sm_86`, `8 GiB` GDDR6, `nvcc 13.4.92`), serialized under Ring-0 GPU lease
- **Telemetry & Policy Invariant:** `energy_power_status = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"` — zero uncontrolled laptop telemetry claims are measured, persisted, or published anywhere in this track or its staged `SOP-13` candidate bundle.
- **Weight & Release Hygiene:** `WEIGHTS = 0`, `ELF = 0`, `PYC = 0` inside `expedition/`; the `SOP-13` candidate bundle is staged strictly outside `expedition/` under `<EXTERNAL_HF_RELEASES_DIR>/holosphere-v4-monarch2-sm86-15m/` with `hf_uploaded = false` (`0` Hugging Face uploads) and `hf_leak_hits = 0`.

---

## 1. Architectural Milestone: Zero HBM Input & Zero HBM Output Vocabulary Tables

`HoloSphere-V4` (`15,110,144` total parameters; `D=512, H=16, L=6, d_ff=800, C=32, v_ring=8, V_out=256`) eliminates **100% of HBM vocabulary lookup tables on both ends of the language model** while training end-to-end from Step 0 under Extended Hamming `[16, 11, 4]` `A_16 Block-H4` (`4.5 bpw`) SECDED quantization-aware training:

1. **Input Injection (`0 B` HBM vocab table):** Exact analytical `H_256 x bent4` orthogonal byte injection (`0` embedding lookup parameters; verified FP64 orthogonality error `0/1`) followed by a `2,048`-parameter strictly causal depthwise byte convolution (`kernel = 4`).
2. **Backbone (`54` `A_16` layers, `936,960` `[16, 11, 4]` blocks):** `6` `HoloSphere CellOp` layers with trig-free rational Cayley `SU(2)` holonomy (`cayley_t = 0.25, gamma = 0.90, eta = 0.15`), `O(1)` FP32 `S_fast` `Chunk32` `HMMA.16816` Woodbury state, feature-space `V_ring`, Step-0 `FusedA16BlockH4STECuda`, `CayleyInverseFisherPrecond` (`r_max = 8.0`), and `A16Int8ErrorFeedbackAdamW` (final step `max |ef|/s = 2/1` across all `54` quantized tensors).
3. **Output Head (`0 B` HBM vocab table, `16,896 B` CTA-SMEM):** `8,448` FP16 parameters (`monarch_b1 [16,16,16]` `8,192 B` + `monarch_b2 [16,16,16]` `8,192 B` + `byte_bias [256]` `512 B`) resident in CTA shared memory, followed by zero-table `FWHT_256 x bent4` (`u = x[:256] - x[256:] -> H_256 -> B1 P -> B2 P -> FWHT_256 x bent4 + b`).
4. **Zero-Spill Bare-Metal `sm_86` Head Kernel (`s159_monarch2_head_launcher_sm86.cu`):** Cold `nvcc 13.4.92 -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v --Werror all-warnings` compile achieves **`27` registers**, `1` barrier, **`20,480 B` SMEM**, **`0 B` stack**, **`0 B` spill stores/loads**, and **`0` `LDL`/`STL`** SASS instructions (`ptxas` `receipt_sha256 = 5292901e0fac86928d6d5bfd625586794dbb0d5a988c73bdee83180a5fd25c8a`; pre-train FP16 `sm_86` vs PyTorch parity `9/4194304 = 2.146e-06`).

---

## 2. Controlled `19.66M`-Token Flagship Training & Held-Out Multi-Context BPB (`G1 = PASS`)

Trained on the exact pinned `holosphere-v3-flagship-corpus` (`manifest_sha256 = 280ff5af8bdac00b5db5d9b0dea7e57c05e4c854b576387ddf18c5d1042b7691`, `train.bin = 18,402,047 B`, `eval.bin = 2,927,192 B`, `strict_sha256_doc_overlap_count = 0`) for `600` steps (`B = 4, T = 8192 -> 19,660,800` tokens, `seed = 2026`, `peak_lr = 1/1000`, cosine schedule). All `HoloSphere-V4` held-out numbers below use **exact FP16 head weights** matching bare-metal `sm_86` inference.

### Multi-Context Held-Out UTF-8 BPB Comparison (`step = 600`)

| Model (`15M`, `19,660,800` Tokens, `seed=2026`) | Total Params | HBM Input Vocab (B) | HBM Output Vocab (B) | `T=512` BPB | `T=2048` (`tail512`) BPB | `T=8192` (`tail1024`) BPB |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `Row0_RoPE_nGPT` (FlashAttn baseline) | `15,414,273` | `266,240` | `266,240` | `3.7362` | `3.6543` | `3.5933` |
| `Row3_HoloSphereV3` (dense `A_16` head) | `15,234,817` | `0` | `74,880` (`A_16`) | `2.9011` | `2.9422` | `2.5832` |
| **`HoloSphere-V4` (Monarch-2 + Bias + FWHT)** | **`15,110,144`** | **`0`** | **`0`** | **`3.0208`** | **`3.0772`** | **`2.7412`** |

### Exact Pure-$\mathbb{Q}$ `G1_flagship_quality` Gate Verification

| Preregistered `G1` Criterion | Threshold | Exact Rational Value | Decimal | Pass |
| :--- | :---: | :---: | ---: | :---: |
| `Row0_T512 - V4_T512` | `>= 1/2` (`0.50`) | `55702740331/77867000000` | `+0.7154 BPB` | `True` |
| `Row0_T2048 - V4_T2048` | `>= 1/2` (`0.50`) | `256394888361/444263500000` | `+0.5771 BPB` | `True` |
| `Row0_T8192 - V4_T8192` | `>= 1/2` (`0.50`) | `231074670791/271186500000` | `+0.8521 BPB` | `True` |
| `V4_T8192 - Row3_T8192` | `<= 1/4` (`0.25`) | `42871423033/271186500000` | `+0.1581 BPB` | `True` |
| `hbm_input_vocab_bytes` & `hbm_output_vocab_bytes` | `== 0` & `== 0` | `0` & `0` | `0 B` & `0 B` | `True` |
| `head_fp16_bytes` | `== 16896` | `16896` | `16.5 KiB` | `True` |
| `peak_vram_allocated_mib` | `< 6656` (`6.5 GiB`) | `716998/257` | `2,789.88 MiB` | `True` |

### Training & Evaluation Progression (`seed = 2026`, Uncontrolled RTX 3080 Laptop `GA104M`)

- **Evaluation Checkpoints:**
  - `step = 200` (`6,553,600` tok): `T512 = 3.6771`, `T2048 = 3.7774`, `T8192 = 3.5771` (`BF16 = 3.5770`, FP16 diff `8.631e-05`)
  - `step = 400` (`13,107,200` tok): `T512 = 3.1740`, `T2048 = 3.2407`, `T8192 = 2.8941` (`BF16 = 2.8939`, FP16 diff `1.729e-04`)
  - `step = 600` (`19,660,800` tok, best): `T512 = 3.0208`, `T2048 = 3.0772`, `T8192 = 2.7412` (`BF16 = 2.7413`, FP16 diff `6.383e-05`)
- **Train Curve (sampled):** `step 1: 8.0316` -> `step 50: 5.6139` -> `step 100: 4.3272` -> `step 200: 3.8753` -> `step 300: 3.0300` -> `step 400: 2.7581` -> `step 500: 2.3907` -> `step 600: 2.5496` BPB.
- **Uncontrolled RTX 3080 Laptop (`GA104M`) Training & Prefill Observations:** Pure training wall time `1,098.06 s` (`92237/84 s`), total wall time incl. evals `1,110.89 s` (`83317/75 s`), sustained training throughput `17,905 tok/s`, `B=1 T=8192` prefill throughput `73,051.09 tok/s` (`3871708/53`), peak allocated VRAM `2,789.88 MiB`.

---

## 3. `SOP-13` Candidate Export & Live Bare-Metal `sm_86` Fault-Tolerance (`G2 = PASS`)

Staged strictly outside `expedition/` under `<EXTERNAL_HF_RELEASES_DIR>/holosphere-v4-monarch2-sm86-15m/` (`0` HF uploads, `hf_leak_hits = 0`):

- **`model.safetensors`:** `8,904,848 B`, `SHA-256 = aaf36f6772d39a3527055fe66170181cb3826c44246be787d04e23c34b8783d3` (`config.json` SHA-256 `d37a1c9e1959e26467e3fa0e1d877f2bafdf11c1ee32ed42a927e43fb5cd826a`, `verification_receipt.json` SHA-256 `7b2cddb28b3bdf1b816ee1b062fe28beb25beca76b5460270afc455a7bd6a7f4`).
- **`[16, 11, 4]` `A_16` SECDED Packing Audit:** `54` packed layers, `8,432,640 B` packed payload, `936,960` blocks, **`0 / 936,960`** export syndromes, **`0 / 936,960`** reload syndromes, `max_ste_dequant_abs_err = 0/1`.
- **Export Round-Trip Parity (`64` held-out UTF-8 bytes, `16,384` logits):** `max |delta_logit| = 3/1048576 = 2.861e-06` (`< 1e-4`), **`64/64` exact greedy match**.
- **Live Bare-Metal `sm_86` `54`-Layer + CTA-SMEM Monarch-2 Parity:** `max |delta_logit| = 1/524288 = 1.907e-06` (`< 1e-4`), **`64/64` exact greedy match**, `clean_canary_sec = 0`, `clean_canary_ded = 0`.
- **Live `16/16` Single-Bit SEC Fault Injection (All `6` Layers):** **`0/1` logit drift**, **`32/32` bit-exact tokens**, `sec16_live_sys_canary_sec = 512`, `sec16_live_sys_canary_ded = 0`, Razor controller action `TIER1_SEC_INLINE_HEALED_MARGIN_UP`.
- **Live `1/1` Mid-Generation 2-Bit DED Rollback (`t = 40` -> `t_0 = 32`):** Detected at `ded_detected_step = 40` (`ded_live_sys_canary_ded = 1`), rolled back via `Weft` `16 B` `Pi_{t0}` (`weft_pi16_sha256 = 257e892496d6430b1e03a0f77da98ce14ec224ee5e1386571f27178eef7280c2`), **`0/1` state drift**, **`64/64` exact recovered tokens**, Razor action `TIER2_DED_ROLLBACK_AND_MARGIN_UP`, `razor_ded_latch_epochs = 64`.
- **Live `sm_86` `54`-Layer + CTA-SMEM Monarch-2 Decode Latency (Uncontrolled RTX 3080 Laptop `GA104M`):**
  - Raw E2E launch: `536.720 us/tok` (`527059/982`), `1,863.17 tok/s` (`982000000/527059`)
  - CUDA-Graph replay: **`466.020 us/tok` (`443185/951`), `2,145.83 tok/s` (`190200000/88637`)**
- **Standalone Staging Smoke Test (`run_e2e_inference.py --verify --weft-rollback-demo --generate --max-new-bytes 32`):** All checks `passed = true` (`0` syndromes, `receipt_sha256_match = true`, `0.0` rollback state & logit drift).

---

## 4. Honest Scope & Limitations (Law-4)

1. **Single Seed (`seed = 2026`):** This flagship `19.66M`-token run uses `seed = 2026` to match the exact single-seed batch stream of the pinned `Row0_RoPE_nGPT` and `Row3_HoloSphereV3` baselines on `holosphere-v3-flagship-corpus`. Multi-seed variance at `15M` scale was not measured here.
2. **Output Vocabulary (`V_out = 256` vs `V_out = 260`):** `HoloSphere-V4`'s CTA-SMEM Monarch-2 + `FWHT_256 x bent4` head predicts over all `256` UTF-8 bytes (`0..255`), matching the exact `256`-byte target support of `eval.bin`; `BOS = 256` is handled analytically on the input path with `0` parameters. By contrast, `Row0` and `Row3` allocated `260`-row tables whose top `4` control-token logits (`256..259`) never appear as targets in `eval.bin`.
3. **Uncontrolled Laptop Measurements:** All training, prefill, and CUDA-Graph decode latency/throughput numbers are single-machine operational observations on an uncontrolled `RTX 3080 Laptop GPU` (`GA104M`) and carry zero thermal-steady-state or telemetry-efficiency claims (`energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`).
4. **Release Hold:** The `SOP-13` bundle in `<EXTERNAL_HF_RELEASES_DIR>/holosphere-v4-monarch2-sm86-15m/` is staged locally (`hf_uploaded = false`) pending explicit release approval and external audit.

---

## 5. Verification Gates & Complete SHA-256 Manifest

- **`3× -I` Determinism (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `verify_s159_holosphere_v4_15m_flagship.py --check --require-verdict CONFIRMED --json`: bit-identical output digest `cf825eb20cccef4bebcaa28cd1d4592e271a03b3af315718966388783aa822f9` ×3 (`summary_sha256 = e5e252533994c654339483d54c7f164b5d9167b9e4f121f8933d5546a268eacf`).
  - `test_s159_r5.py`: **`5 / 5 OK ×3`** (zero warnings, zero bare asserts, linear-time ReDoS regression guard, symlink refusal, `4400`-digit integer `RC=2` zero-traceback check, `84/84` bad & `50/50` good policy vectors, 4-impulse `bent4` wrong-FWHT KATs).
- **External Mutation Testing (`aletheia mutate --max-mutants 0 --timeout 25 --workers 4`, not bundled in-tree):**
  - Default mode: **`128 / 128 = 100.0%` KILLED** (`0` survived, `truncated = False`, `null_mutant = passed`).
  - Guard-aware mode (`--guards require_ok`): **`128 / 128 = 100.0%` KILLED** (`0` survived, `truncated = False`, `null_mutant = passed`).
- **Whole-File AST `BoolOp` & `__main__` Mutant Sweeps:**
  - AST `BoolOp` flip sweep (`and <-> or`, identity-unparse control passed): **`63 / 63 = 100.0%` KILLED** (`0` survived).
  - Direct `__main__` mutants (`!=` and `pass`): **`2 / 2 = 100.0%` KILLED** (`rc = 1`).

### Track `S159` File SHA-256 Manifest (Excluding Self-Digest of This Report)

| File | SHA-256 |
| :--- | :--- |
| `PREREG_S159.md` | `b2628e0b82969de74f01db3f8d600c21dac3e7279504b0bf53eca346f6c8a611` |
| `s159_monarch2_head_launcher_sm86.cu` | `c31ec24de0522c4bac4162732cd2d689acd22ab4a71bdf67a1412ad1b9df5464` |
| `ptxas_s159_zero_spill_receipt.json` | `6381f331c606585e89c8068c08bd87b30b88550691150f109bc81c32cde9c011` |
| `run_s159_flagship_v4_train_and_export.py` | `1806b2c03ea1c549e9ed943d5ee35349de639f2d65e3ca445d11dcaf9aa1776d` |
| `s159_holosphere_v4_15m_flagship_results.json` | `036706ca426ac9ff1c0f1200c16a6a348a054a163b49f99b1cba57047217d95e` |
| `verify_s159_holosphere_v4_15m_flagship.py` | `fa82358e35fc0f8d99775018f438f1ca17459f56076c5f626b809602e986dca4` |
| `test_s159_r5.py` | `8dd016231296e477b90315b47f49a692e1e220b85eeeaa17f78a6c6abb93df8f` |
