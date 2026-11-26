# Track S117 — `EXP-Q27d` (`H19d`) Report: `1 KiB` Learned FP16 Channel Fold Before `FWHT_256 x bent4` + CTA-SMEM-Aggregated Packed `(ded_count << 16) | sec_count` `.sys` BER Canary on `sm_86`

- **Protocol:** `PREREG-ORDA-V3-UPGRADES` §4 (`H19d` / `EXP-Q27d`, `SHA-256 = 6cf193ea720392c54a2e66c5b3ef1a0adc04eeacfbbf88acb4c65b611f83bd97`)
- **Hardware / Toolchain:** `NVIDIA GeForce RTX 3080 Laptop GPU` (`GA104M`, `sm_86`), `nvcc 13.4.92`, Ring-0 `mlos gpu-lease --mode benchmark`
- **Telemetry Policy:** `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED` (zero laptop power/energy measurements or claims; latency, SASS/PTX register/spill counts, PCIe `.sys` atomic counts, parity error, and held-out UTF-8 BPB only)
- **Preregistered Kill-Gate Verdict (Law 4):** **`CONFIRMED`** (`G1_zero_spill_sm86 = true`, `G2_fold1k_bpb_and_latency = true`, `G3_smem_canary_atomic_and_recovery = true`)
- **Steelman Mechanism Finding (Law 2):** Adding a `2 B` FP16 1-scalar global logit-temperature control (`arm2b_fixed_diff_1scalar_fwht`, `5.3761` BPB) reveals that **99.0%** (`-0.4307` of `-0.4349` BPB) of `arm3`'s gain over unscaled `arm2_fixed_diff_fwht` (`5.8068` BPB) comes from global logit-scale calibration rather than per-channel diagonal weighting (`arm3 = 5.3719` BPB, `-0.0042` BPB vs `arm2b`, winning `2/3` seeds). Meanwhile, the CTA-SMEM packed `.sys` canary achieves `57x`–`192x` `.sys` atomic reduction and **`2.38x`–`5.01x` faster** live brownout-storm throughput at `0 B` spills and `+0.070 us/tok` clean-path cell delta.

---

## 1. Bare-Metal `sm_86` `ptxas` & `cuobjdump -sass` Proof (`G1 = PASS`)

All 5 CUDA kernels in `s117_h19d_fold_and_smem_canary_sm86.cu` compiled cleanly under:
`nvcc -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v -Xcompiler -fPIC,-Wall,-Wextra,-Werror`

| Kernel (`s117_h19d::*`) | Regs | Barriers | SMEM (B) | Stack / Spill (B) | `LDL` / `STL` | `RED.E.ADD.STRONG.SYS` | `ST.E.STRONG.SYS` | `ATOMS` (SMEM) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `s117_h19d_cell_folded1k_smem_canary_sm86` | `54` | `1` | `14,004` (`+12 B`) | `0 / 0 / 0` | `0 / 0` | `1` | `1` | `3` |
| `s117_h19d_cell_unfolded_warp_canary_sm86` | `54` | `1` | `13,992` | `0 / 0 / 0` | `0 / 0` | `1` | `1` | `0` |
| `s117_h19d_lm_head_folded1k_sm86` | `19` (`+1`) | `1` | `4,096` (`+0 B`) | `0 / 0 / 0` | `0 / 0` | `0` | `0` | `0` |
| `s117_h19d_lm_head_unfolded_sm86` | `18` | `1` | `4,096` | `0 / 0 / 0` | `0 / 0` | `0` | `0` | `0` |
| `s117_h19d_smem_canary_overflow_probe_sm86` | `8` | `0` | `0` | `0 / 0 / 0` | `0 / 0` | `1` | `1` | `0` |

- **Zero-Spill Gate:** **`5 / 5`** kernels verified at `0 B` stack frame, `0 B` spill stores, `0 B` spill loads, `0` `LDL`, and `0` `STL` (`ptxas_receipt_sha256 = 9000ff799607b8c0fd4936874c99fcecd9b4da4573ec1d1a6fcb888b6c708f08`).
- **Exact FP64 Parity (Live RTX 3080):**
  - Fused cell + `1 KiB` FP16 fold + `FWHT_256 x bent4`: max abs error vs FP64 reference = `233/891614229` (`2.613e-7`).
  - Standalone `1 KiB` FP16 folded LM head vs FP64 reference: max abs error = `10/28053871` (`3.565e-7`).
  - PyTorch FP64 `FWHT_256 x bent4` butterfly vs dense orthonormal basis matrix `M`: max abs error = `0/1` (`0.0`).

---

## 2. Live RTX 3080 CTA-SMEM Packed `.sys` Canary & Fault-Storm Results (`G3 = PASS`)

### 2.1 Bit-Exact SEC/DED Recovery & Fail-Closed Overflow Saturation

- **Clean Step (`0` faults):** `packed_u32 = 0x00000000`, `sys_atomics = 0` (predicated `if (packed != 0u)` suppresses all `.sys` traffic on clean inference steps).
- **All `16 / 16` Single-Bit SEC Flips (16 distinct bit positions `0..15` across 16 warps):** `sec_count = 16`, `ded_count = 0`, `packed_u32 = 16`, `sys_atomics = 1`, `hidden_max_abs_err = 0/1` (`0.0`), `logits_max_abs_err = 0/1` (`0.0`).
- **All `120 / 120` Double-Bit DED Pairs (`C(16, 2) = 120` pairs across 16 warps):** `sec_count = 0`, `ded_count = 120`, `packed_u32 = 7,864,320` (`120 << 16`), `sys_atomics = 1`.
- **Fail-Closed 16-Bit Overflow Saturation (`s117_h19d_smem_canary_overflow_probe_sm86`):**
  - `sec = 70,000, ded = 0, diag = 0x15` -> `packed = 0x0001FFFF` (`ded_sat = 1` forced non-zero rollback trigger, `sec_sat = 65,535`), `diag = 0x80000015` (MSB overflow bit set).
  - `sec = 12, ded = 70,000, diag = 0x22` -> `packed = 0xFFFF000C` (`ded_sat = 65,535`, `sec_sat = 12`), `diag = 0x80000022` (MSB overflow bit set).

### 2.2 Multi-Warp Fault-Storm `.sys` Atomic Reduction & Live `sm_86` Latency (3-Trial Interleaved Median, P0 Warmed)

| Fault-Storm Rate | Injected `(SEC, DED)` | Per-Warp `.sys` Atomics | CTA-SMEM `.sys` Atomics | `.sys` Atomic Reduction | Per-Warp Latency (`us/tok`) | CTA-SMEM + `1 KiB` Fold (`us/tok`) | Live Speedup |
| ---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `0%` (clean) | `(0, 0)` | `0` | `0` | `0.0x` (zero traffic) | `21.5882` | `21.6585` (`+0.0703 us/tok`) | `0.9968x` |
| `1%` storm | `(55, 18)` | `57` | `1` | **`57.0x`** | `68.4187` | `28.7277` | **`2.3816x`** |
| `10%` storm | `(468, 163)` | `187` | `1` | **`187.0x`** | `157.7477` | `31.4994` | **`5.0080x`** |
| `100%` storm | `(4608, 1536)` | `192` | `1` | **`192.0x`** | `164.8273` | `33.2622` | **`4.9554x`** |

- **Standalone `1 KiB` FP16 LM-Head Latency (`s117_h19d_lm_head_folded1k_sm86` vs `unfolded`):** `1.2913 us/tok` -> `1.4246 us/tok` (**`+0.1333 us/tok`** = `8331/62500 us/tok`, well inside the `<= +0.5 us/tok` gate, with `0 B` HBM vocab table reads).

---

## 3. Controlled `CS-08` 5-Arm x 3-Seed Held-Out UTF-8 BPB Study (`G2 = PASS` + Steelman Finding)

- **Corpus:** `holosphere-v3-flagship-corpus` (`train.bin` SHA-256 `528c6c79...`, `eval.bin` SHA-256 `31fd132d...`, `strict_sha256_doc_overlap_count = 0`).
- **Iso-Budget Control:** Identical 4-layer `d_model = 512`, `d_ff = 800`, `n_heads = 16` (`9,115,648` trunk params) initialized from the exact same trunk state per seed `{42, 137, 2026}`, trained on the exact same byte stream (`300` steps x `batch 8` x `seq 512` = `1,228,800` tokens/seed, evaluated on `64` held-out chunks = `32,768` bytes).
- **Upper-Half Gradient Routing Proof:** `arm1_prefix_fwht` upper-half gradient norm `||dL/dh[256:512]||_2 = 0/1` (`0.0`); `arm3_learned_1kib_fp16_fold_fwht` upper-half gradient norm = `4768793/131072` (`36.383`).

| Arm | Head Params | Head FP16 (B) | HBM Vocab Table (B) | Seed `42` BPB | Seed `137` BPB | Seed `2026` BPB | Mean Held-Out BPB | Delta vs `arm3` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `arm1_prefix_fwht` (unfolded prefix) | `0` | `0` | `0` | `6.3814` | `6.3850` | `6.4017` | `6.3894` | `-1.0175` (`3/3` wins) |
| `arm2_fixed_diff_fwht` (`h[:256] - h[256:]`) | `0` | `0` | `0` | `5.8044` | `5.7981` | `5.8179` | `5.8068` | `-0.4349` (`3/3` wins) |
| `arm2b_fixed_diff_1scalar_fwht` (**steelman**) | `1` | `2` | `0` | `5.3484` | `5.3782` | `5.4018` | `5.3761` | `-0.0042` (`2/3` wins) |
| `arm3_learned_1kib_fp16_fold_fwht` (**`H19d`**) | `512` | `1,024` | `0` | `5.3582` | `5.3668` | `5.3907` | **`5.3719`** | `0.0000` (max FP16 qdiff `2.5e-5`) |
| `arm4_dense_256x512` (dense ceiling) | `131,073` | `262,146` | `262,146` | `3.5251` | `3.5145` | `3.5412` | `3.5269` | `+1.8450` (ceiling gap) |

### Honest Architectural Decomposition (Law 2 / Law 4)

1. **Preregistered Gate `G2` PASSES:** `arm3` improves held-out UTF-8 BPB over both unfolded `FWHT_256 x bent4` baselines (`-1.0175` BPB vs `arm1_prefix_fwht`, `-0.4349` BPB vs `arm2_fixed_diff_fwht`, `3/3` seeds each) at `+0.1333 us/tok` standalone head overhead (`<= +0.5 us/tok`) and `0 B` HBM vocab table reads, with negligible FP16 parameter quantization error (`<= 2.5e-5` BPB vs BF16).
2. **Steelman Attribution (`arm2b`):** Decomposing the `-1.0175` BPB lift shows:
   - **`-0.5826` BPB (`57.3%`)** comes from routing upper-half `h_L[256:512]` gradients via fixed subtraction (`arm1 -> arm2`).
   - **`-0.4307` BPB (`42.3%`)** comes from **a single learned scalar (`2 B` FP16) logit temperature** (`arm2 -> arm2b`), because unit-norm `S^{511}` states projected onto orthonormal `FWHT_256 x bent4` otherwise cap logit dynamic range.
   - **`-0.0042` BPB (`0.4%`)** comes from the remaining `511` per-channel diagonal `(alpha, beta)` parameters (`arm2b -> arm3`, `2/3` seeds beating `arm2b`).
3. **Why `+1.8450` BPB Remains vs Dense `[256, 512]`:** Diagonal channel folding scales coordinates inside the fixed Walsh-Hadamard basis but cannot apply cross-channel rotations needed to align correlated UTF-8 byte statistics with fixed Hadamard rows. Closing the remaining gap at low parameter budget will require a structured non-diagonal mixing layer (e.g., low-rank or Cayley/Householder orthogonal block rotation) ahead of `FWHT_256 x bent4`.

---

## 4. Verification & Artifact Manifest

- **Pure-$\mathbb{Q}$ / Pure-$\mathbb{Z}$ Verifier (`verify_s117_h19d_fold_smem_canary.py`):** Zero `float` literals/names, zero `ast.Div`, zero `math` imports; enforces on-disk SHA-256 bindings, pure-$\mathbb{Z}$ `[16,11,4]` SECDED (`16/16` SEC + `120/120` DED) and `FWHT_256 x bent4` Parseval oracles, exact `Fraction` gate/verdict recomputation, and fail-closed uncontrolled-laptop telemetry guard.
- **Artifact Receipts:**
  - `ptxas_s117_h19d_zero_spill_receipt.json` (`receipt_sha256 = 9000ff799607b8c0fd4936874c99fcecd9b4da4573ec1d1a6fcb888b6c708f08`)
  - `s117_h19d_fold_and_smem_canary_results.json` (`result_sha256 = f34a4635289b87a1bb4258f4d9a6bf1370d73f5c1c0bc463ce1de41595ecdda4`)
  - `s117_h19d_fold_and_smem_canary_sm86.cu` (`SHA-256 = bc7bbed724e6dc2d92be6fcbd28876899c9248c0c6dd9919be5dae5b951f0b6b`)
  - `s117_h19d_live_gpu_bench.cu` (`SHA-256 = 50e384780c7e39724a533c307a30f5ab9619e66ce21a8ff5f405db1553d01f6c`)
