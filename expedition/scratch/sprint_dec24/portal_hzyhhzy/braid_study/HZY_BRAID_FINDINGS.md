# Portal 823 (`hzyhhzy/KataGo_Transformer` & `y-triod-sweep`, MIT) Braid & `sm_86` PTX Findings

**Verifier:** `verify_hzy_braid.py` (CPU-only, `0` GPU/Lean, `0` bare asserts, `3x R4` byte-identical `f1a91cec1e22`, payload `b5a6fff8d74c`). Full 3rd-party PR dossier (pending PI sign-off, NOT opened): `PRQ_KATAGO_01_DOSSIER.md`.

## 1. `SOP-23` Exact IEEE-754 Audit of `mxfp8_kernels.py:54` (`_amax_to_e8m0_and_inv`)
- **Finite FP32 Exactness & `e8=1` Refutation (`Law 4`):** Exhaustive sweep over `800` binary32 ULP boundaries (`448 * 2^k +/- {0,1,2}`) proves **`0` over-448 errors and `0` wasted bits** (`e8 in [79, 247]`). Also **refutes** the earlier `e8=1 -> +Inf` claim: `((254-1)<<23) = 0x7E800000 = 2^126` (exact & finite).
- **Two Confirmed Non-Finite Bugs (`PRQ-KATAGO-01`, P2 defensive hardening):**
  1. **Witness A (`+Inf`, `0x7F800000`):** `e8=254 -> inv_s=((254-254)<<23)=0x00000000 (+0.0)` instead of `2^-127 (0x00400000)` -> `+Inf*0.0=NaN` (FP8 `0x7F`) + flushes all `31` finite siblings to `0.0`.
  2. **Witness B (raw `qNaN`, `0x7FC00000`):** signed `int32` add `bits+0x007FFFFF=0x803FFFFF` wraps negative (`>>23=-256 -> e8=1 -> inv_s=2^+126`), exploding all finite siblings to `+-448.0`.
- **Zero-Overhead 2-Token Fix (`tl.uint32` + upper clamp `254 -> 253`):** Bit-identical on `100%` of finite FP32 inputs; `+Inf -> e8=253, inv_s=0x00800000 (2^-126, FTZ-safe normal) -> clamp +448.0`; raw `NaN -> e8=253`. Offline `sm_86` `ptxas -v`: **`16` regs / `0` spills** (identical to original `16` regs / `0` spills).

## 2. `Muon v3` Upper-Tri Symmetric `XX^T` + Polar Express (`muon_triton_kernels.py`, MIT)
- **Exact Parity & Polar Express Win (`3x R4`):** Upper-triangle tile bijection `pid_tri -> (r,c)` verified `100%` for `num_tiles=1..64`; upper-tri vs dense BF16 error **`0.0`**. 5-step Polar Express (`arXiv:2505.16932`) beats `NS5` on `3/3` shapes (`128x128` orth RMS **`0.36155 -> 0.19670`**). Folded weight-decay (`delta = lr*u + lr_wd*p`) cures binary32 underflow at `lr*wd=1e-8` (naive loses `96.7%` decay: `1.31e-6` vs exact `4.00e-5`; folded preserves `4.73e-5`).
- **Exact FLOPs & HBM Savings (`BLOCK=64`):** Sym GEMM cut `(T-1)/(2T)` + fused prep/norm/baddbmm cuts launches `24 -> 17` (`~45-55%` HBM savings on small matrices) and total NS-step GEMM FLOPs by **`16.7%`** (`128x128` `Stage-3`), **`14.1%`** (`128x451`), **`26.0%`** (`1024x4096` `Arch-Genesis v4`), **`32.6%`** (`3072x3072` `Dory 4B`; `33.3%` asymptotic square).
- **Offline `sm_86` `ptxas -v` Audit (Critical Ampere Autotune Catch!):**

| Kernel (`muon_triton_kernels.py`, `sm_86`) | `n_regs` | Spill B | `ld.global.b8` | `mma.sync` | Transfer Verdict (`Stage-3` / `Arch-v4`) |
|---|---:|---:|---:|:---:|---|
| `_batched_sym_xxt` (`BLOCK=64, BK=32, 4w`) | `168` (`212` `ADD_C`) | **`0`** | `0` | Yes | **ADOPT** (`0`-spill Ampere tensor-core path) |
| `_batched_sym_xxt` (`BLOCK=64, BK=64, 4w`) | `255` | **`144`** | `0` | Yes | **PRUNE on `sm_86`** (`72+72 B` local spill!) |
| `_batched_baddbmm` (`64x64x32, 4w`) | `160`–`170` | **`0`** | `0` | Yes | **ADOPT** (eliminates step-0 `X/norm` HBM pass) |
| `_muon_prep_lerp_stack_norm` / `_apply_chunk` | `56` / `40` | **`0`** | `1` (`was_t`) | No | **ADOPT** (widen `was_t` `i8->i32` for `0` `b8`) |

## 3. `KQPT104` Dual-Hash Trailer (`native_int8_v104.py`) & `y-triod-sweep` Stale-Metric-Strip (`geometry.py`)
- **`KQPT104` -> `Dory 2.0 4B` `SOP-13` `quant_manifest.json`:** Per-tensor `(master_sha256, packed_sha256, weight_scale_bits)` + outer hash + explicit `-128 (0x80)` ban rejects **`4/4`** adversarial tampers (1-bit master, 1-bit packed, scale drift, `-128` injection).
- **`y-triod` Stale-Metric-Strip -> `Dory` / `Weft` (`weft-loom#55`):** Whitelist-only provenance carry-over (`base_model`, `base_revision`, `lineage_anchor`, `license`, `tier`) strips all stale `PPL`/`KL`/`NVML`/`verdict` fields on any checkpoint edit (`0` leaks, resets `eval_status = UNVERIFIED_PENDING_FRESH_EVAL`).
