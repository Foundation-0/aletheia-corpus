# Moissanite-Labs Convergence C3 + C5 Parity Audit & `holoemit` PTX-Bridge Dossier

- **Date:** `2026-12-03`
- **Mission:** `mlabs-c3-c5-bridge` (CPU / Pure-`Init` Lean `4.36.0` / Exact-$\mathbb{Q}$ only; `0` GPU loads; `0` public `Moissanite-Labs/*` writes under strict `SOP-11` / `SOP-14` public-repo gate)
- **Source Weave Audited:** `$PROJECTS/expedition/scratch/GLOBAL_CROSS_REPO_WEAVE_HY4.md` (Sections `1`, `2 [C3, C5]`, `3.1`, `3.3`, `3.4`)
- **Verified Study Bundle:** `$PROJECTS/expedition/studies/mlabs_c3_c5_exact_bridge/` (`MLabsC3C5Bridge` Lean `4.36.0` library + `oracle.py` + `test_oracle.py` + `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` + `SHA256SUMS`)
- **Law-4 Honesty Posture:** Every weave claim below was verified directly against live local source checkouts on disk. Confirmed real bugs/gaps are strictly separated from already-resolved items and false alarms (`NO_FORCED_BRIDGE`).

---

## 1. Audited Local Repository Commit Pins (Read-Only)

| Repository | Local `HEAD` | Public Gate (`isPrivate`) | Role in Audit |
|---|---:|---|---|
| `Moissanite-Labs/holoemit` | `e0e843e3a118` | Public (RO) | `compileToPTX_end_to_end_sound` live Lean/axiom/ISA audit |
| `Moissanite-Labs/holosphere` | `7d5ab7fd6ae7` | Public (RO) | `BRIDGE_12` Krein split & laptop telemetry disclosure |
| `Moissanite-Labs/siliquant` | `0bb9f6efb9b1` | Public (RO) | `bf16AddScale256`, `E8VsA16HadamardLaw.lean`, `S47` `W_max 64/65` |
| `Moissanite-Labs/silikernels` | `79edc9e2205f` | Public (RO) | `ProximityBarrierSilicon.lean`, `Block-H4` VNNI, AVX-512 A/A noise floor |
| `Moissanite-Labs/silistack` | `73b70049564d` | Public (RO) | `stack_manifest.json` Layer 3A/3B boundary (`silikernels` vs `holoemit`) |
| `Moissanite-Labs/siligemma` | `25312e952912` | Public (RO) | Section 3.3.6 inventory errata vs `ARCHITECTURE_FORMB_SILIGEMMA.md` |
| `Moissanite-Labs/siliqwen` | `f12b2e1eea43` | Public (RO) | `Had.16.3` + `U-1` `sm_86` `dp4a22` / `mma.sync` kernels |
| `Moissanite-Labs/sililoop` | `bfad53c5f938` | Public (RO) | Zero-KV loop spec, `LoopCD`, `HYST_2` Kirchhoff invariants |
| `Moissanite-Labs/silisense` | `144c1b93ddd6` | Public (RO) | `0/48 -> 48/48` folded upper parity & live `nonscalar_krein_holonomy_detector` |
| `Moissanite-Labs/silqing` | `e2afdae57a6d` | Public (RO) | Native `.slqi` Inkling-2-Mini engine (Section 3.3.7 false alarm) |
| `Moissanite-Labs/fractal-neural-synthesis` | `bdbd568afaab` | Public (RO) | Section 3.3.2 `8` axioms in `GeneralDivisorTheorem.lean` vs `README.md` |
| `Moissanite-Labs/ml-os` | `bf24ac10daf2` | Public (RO) | Section 3.3.1 prose `lean4:v4.35.0` reference (`0` `lean-toolchain` files) |
| `Moissanite-Labs/transverse-interp` | `e8dc896e54bd` | Public (RO) | `BilinearGLGaugeObstruction.lean` & `KroneckerWalshSpectral.lean` |
| `Foundation-0/wc-opti` | `179ae598875e` | Private (RO) | `OptiEquiv.lean`, Round 04 `BW_16^int`/`U_64`, Round 05 `D*` Triton kernels |
| `Foundation-0/wc-showcase` | `c027fc8a7ad7` | Private (RO) | Section 3.3.4 H200 `20 Hz pynvml` provenance check (false alarm) |
| `Foundation-0/wc-spec` | `0ce4143fbb05` *(orig. `a2156748076b`)* | Private (RO) | Lean `4.36.0` `grind`/`omega` tomography & toolchain parity |
| `ahrazzle/halo-private` | `2e91de0e3aab` | Private (RO) | Section 3.3.3 Hopper Triton bug & Section 3.3.10 2-vs-3 repeat rule |
| `Foundation-0/math0` | `58dfe2710f6a` | Public (RO) | Operator studies cross-check |
| `publish/optifab-pr16-merge` | `85866cffbdd2` | Local Staging (RO) | Section 3.3.1/3.3.5/3.3.9 `[propext, Classical.choice, Quot.sound]` & `PlantGate` scope |
| `publish/weft-s111-geosphere-spec8-lean` | `b776e822d347` | Local Staging (RO) | Section 3.3.5 Weft `<=85` vs `<85` (`M7`/`M12`) invariant drift |
| `publish/weft-loom-pr46` | `3b05df9458ab` | Local Staging (RO) | Section 3.3.7 upstream `llama.cpp` GGUF `inkling2_loop` vs `inkling2` pin |
| `publish/aletheia-s168-velocity-engine` | `81542364f6ad` | Local Staging (RO) | Section 3.3.8 `MAX_INT_BITS = 2048` 3-way drift & Section 3.3.10 3-trial velocity report |
| `publish/aska-cfrp-strengthening-nan-zoneb` | `e4f3ed5b0f22` | Local Staging (RO) | Section 3.3.9 CFRP `3.38 ksi` vs `2.40 ksi` disclosed audit check |
| `studies/hy4_sihlq_certified_bbp/src/sihlq_eval.py` | `sha256:9c7e0beef750` | Local Study (RO) | Section 2.2 `SIH-Col` sparse column outlier kernel anchor |
| `cartography/UNIFIED_OPERATOR_ATLAS.md` | `sha256:1fa0a8d98738` | Local Ledger (RO) | Section 3.3.8 Zone-B `MAX_INT_BITS = 3321` vs `3322` ledger pin |

---

## 2. Live Audit of `holoemit`'s `compileToPTX_end_to_end_sound` & Exact Kernel Gap

### 2.1 Live Kernel Verification (Read-Only Temp Copy of `holoemit @ e0e843e3a118`)
- **Toolchain & Dependencies:** `holoemit/lean/lean-toolchain:1` = `leanprover/lean4:v4.36.0`; `lake-manifest.json` has `"packages": []` (strict Pure-`Init`).
- **Build & Checker:** `lake build HoloEmit` (`14` jobs, `RC=0`), `lake env lean AxiomAudit.lean` (`RC=0`), `lake env leanchecker --fresh HoloEmit` (**`RC=0`**).
- **Exact Theorem Signature (`holoemit/lean/HoloEmit/Proofs.lean:698-703`):**
  ```lean
  theorem compileToPTX_end_to_end_sound (prog : HoloProg VReg) (m : AllocMap) (args : List UInt32)
      (hvalid : checkValidAlloc prog m = true) :
      ∃ physProg,
        m.spillCount = 0 ∧
        applyAlloc prog m = some physProg ∧
        evalPTXProg physProg args = evalProg prog args
  ```
- **Exact `#print axioms` Footprint (`AxiomAudit.lean`, `24/24` audited theorems):**
  - `HoloEmit.compileToPTX_end_to_end_sound`: `[propext, Quot.sound]` (`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`).
  - Full `24/24` breakdown: `20/24` `[propext, Quot.sound]`, `4/24` `[propext]` (`checkValidAlloc_zero_spill`, `foldedParityAlloc_valid`, `syndromeAlloc_valid`, `secdedHealAlloc_valid`), **`0` forbidden axioms**.
- **Verified `HoloIR` Opcode Set (`holoemit/lean/HoloEmit/IR.lean:70-83`):** Exactly **12** straight-line, scalar, branchless `UInt32` bitwise/predicated instructions (`constU32`, `mov`, `and32`, `or32`, `xor32`, `shlImm`, `shrImm`, `shlReg`, `lop3`, `popc`, `cmpEq`, `selp`), lowered to `14` `PTXInsn` constructors (`EmitPTX.lean:16-31`) on `31` general-purpose registers (`%r0..%r30`) + `%r31` scratch + single predicate `%p0` (`EmitPTX.lean:34-37`).

### 2.2 Exact Gap Separating `holoemit` from Fused `SiliStack`/`silikernels`/`wc-opti` Kernels
Section 3.1 Item 2 of the weave (`GLOBAL_CROSS_REPO_WEAVE_HY4.md:161`) claims `compileToPTX_end_to_end_sound` supplies the missing bridge between `wc-opti/lean/OptiEquiv.lean` integer GEMM and emitted `sm_86` PTX. **Live source inspection rules this `PARTIAL / OVERCLAIMED AS DROP-IN`:**

| Target Kernel / Operator | Live Source Anchor | Required Hardware / PTX Semantics | Present in `HoloIR` (`12` ops)? | Exact Gap / Required IR Tier |
|---|---|---|---|---|
| `[16,11,4]` SECDED + folded upper parity | `holoemit/lean/HoloEmit/IR.lean:166-284`, `silisense/silisense/razor.py:187` | `lop3.b32`, `popc.b32`, `xor.b32`, `shl/shr`, `setp`, `selp` | **YES (`12/12`)** | Already certified end-to-end against abstract `PTXState` (`evalPTXProg = evalProg`); abstract `PTXState` interpreter semantics, `renderPTXFunction` text-printing, and `ptxas` SASS lowering remain in TCB (Tier 4) |
| `D*` diagonal scaling (`D* = Sigma^{1/4} \|W\|^{-1/2}`) | `wc-opti/.../modal_round5_h200.py:1070,1135` (`_triton_fused_scale_rot64_{f32,bf16}_kernel`) | `ld.global`/`st.global`, `mul.rn.f32` / `mul.rn.bf16`, BF16/FP32 rounding | **NO (`0` arith/FP/mem)** | Requires **Tier 1** (arith) + **Tier 2** (global mem) + **Tier 3** (C5 dyadic/BF16 RNE semantics) |
| `U_64 = (1/8)(H_4 (x) Had.16.3)` fused Kronecker | `wc-opti/infra/modal_round4_h200.py:1214` (`_triton_kron_h4_x_16_kernel`), `modal_round5_h200.py:1070` | `add`/`sub` butterfly, `shfl.sync.bfly` or shared-memory `64`-lane transpose, FP32/BF16 `fma`, `U_64^T` non-involutive inverse | **NO (`0` arith/shuffle/smem)** | Requires **Tier 1** (`add`/`sub`) + **Tier 2** (`shfl.sync`/`ld.shared`/`st.shared`) + **Tier 3** (RNE) |
| `BW_16^int = 2 D_16 + RM(1,4)` CVP (`Q_16`) | `wc-opti/infra/modal_round4_h200.py:672-710` (`_cvp_d16_torch_f64`, `cvp_rm14_torch_f64`) | `32`-coset loop, `abs`/`argmax` over `16` coords, conditional `D_16` odd-sum parity flip (`±1`), squared-L2 accumulation | **NO (`0` arith/loops/FP)** | Requires **Tier 1** (`add`/`sub`/`mul`/`abs`/`cmpLt`) + **Tier 2** (bounded loops/arrays) |
| `SIH-Col` sparse column outlier split | `expedition/studies/hy4_sihlq_certified_bbp/src/sihlq_eval.py:800` | Indexed column gather/scatter (`ld.global` with `int32` index table), mixed FP16/NVFP4 accumulation | **NO (`0` mem/gather/FP)** | Requires **Tier 2** (indexed global load/store) + **Tier 3** (FP16/NVFP4 scale-dequant) |
| `gauge_free_bilinear` (`(W A)(W' A^{-T})^T = W W'^T`) | `transverse-interp/.../BilinearGLGaugeObstruction.lean:98`, `silikernels`/`siliqwen` `dp4a22` / `mma.sync.m16n8k16` | Matrix-multiply (`dp4a.s32.s32` / `mma.sync.m16n8k16`), tiled `ld.shared`, exact cleared-denominator or C5 bounded rounding | **NO (`0` mul/mad/mma/mem)** | Requires **Tier 1** (`mul`/`mad`) + **Tier 2** (tiled memory + `mma`) + **Tier 3** (C5 exactness cliff) |

**Additional TCB Boundary (`EmitPTX.lean:118-137`):** `compileToPTX_end_to_end_sound` proves equality against the abstract `PTXState` interpreter (`evalPTXProg`, `EmitPTX.lean:82-85`), whereas textual `.visible .entry` emission (`renderPTXFunction`, including the single trailing `st.global.u32 [%rd0], retReg`) and `ptxas` SASS lowering remain outside the Lean theorem and require **Tier 4** (verified PTX printer/parser roundtrip + `ptxas`/`cuobjdump` receipt binding).

---

## 3. Section 3.3 Silent Inconsistencies — Own-Terms-First Verification Matrix

| ID | Weave Claim (`GLOBAL_CROSS_REPO_WEAVE_HY4.md:185-194`) | Live Disk Evidence (Exact Paths & Lines) | Law-4 Verdict |
|---|---|---|---|
| **3.3.1** | Lean toolchain drift (`ml-os` `v4.35.0` vs IR `v4.36.0`) & incompatible `optifab` vs `PureInitTomo` axiom profiles | `ml-os/docs/ARCHITECTURE.md:17` cites `leanprover/lean4:v4.35.0` (prose only; `ml-os` has `0` `lean-toolchain` files), whereas `wc-opti/lean/lean-toolchain:1`, `holoemit/lean/lean-toolchain:1`, `silikernels/lean/lean-toolchain:1`, and `wc-spec/.../lean-toolchain:1` all pin `leanprover/lean4:v4.36.0`. `optifab-pr16-merge/formal/README.md:62-66` explicitly discloses `[propext, Classical.choice, Quot.sound]` under `lake comparator --paranoid` (honest disclosure, not a hidden leak, but incompatible with `0`-choice Pure-`Init`). | **`CONFIRMED_NUANCED`** |
| **3.3.2** | `0 sorry` $\neq$ `0 axioms` in `fractal-neural-synthesis` | `fractal-neural-synthesis/docs/general_divisor_theorem/GeneralDivisorTheorem.lean:10-113` declares **8 explicit `axiom`s** (`inadmissible_empty_criterion`, `indicator_factorization`, `T_min_is_period`, `T_min_eq_lcm`, `exponent_blindness`, `C_factor_prime_product`, `specialization_unitary`, `specialization_primorial`), while `fractal-neural-synthesis/README.md:156,173,175` lists `GDT v3.0: 81 theorems/lemmas (0 sorry)` directly under the heading `190+ Machine-Checked Theorems in Lean 4 (0 sorry, 0 unproven axioms)`. Separately, `zenodo_lean4_package/WerracleProof.lean:1-3` imports `Mathlib.Data.ZMod.Basic`, `Mathlib.Data.Int.Basic`, `Mathlib.Tactic` (Mathlib + `Classical.choice`, though `0` custom `axiom` declarations). | **`CONFIRMED_BUG`** |
| **3.3.3** | Ideal Lean semantics vs quantized/Triton/CUDA runtime | `wc-opti/lean/OptiEquiv.lean:78,479` proves exact `Int` identities (`split_concat_gemm_equiv`, `H16_orthog`); `siliquant/.../CrossLayerInterferenceAndFloatObstruction.lean:20,162-167` proves `bf16AddScale256 (bf16AddScale256 256 1) 1 = 256 ≠ 258`; `halo-private/README.md` documents the Hopper Triton `>=3.4.0,<3.7.1` `gated chunk_bwd_dqkwg` correctness break; and Section 2.2 above proves `holoemit`'s 12-op bitwise IR does not yet bridge GEMM/FP kernels. | **`CONFIRMED_GAP`** |
| **3.3.4** | Hardware provenance mismatch: "`wc-showcase` Track 1 quotes `2.4836x` H200 and `-52.82% J/step` alongside `20 Hz` NVML laptop telemetry" | **FALSIFIED ON `wc-showcase`:** `wc-showcase/scripts/sync_metrics.py:1192-1207,1382,1694,2347-2350` and `wc-opti/experiments/round_03_nvfp4_multitrack/REPORT.md:41` confirm the `20 Hz pynvml` `-52.82% J/step` (`377.85 W`, `1,642.08 J`, `4.989 tok/J`) was measured on **`1x NVIDIA H200 141GB (Modal)`** — `grep -rni "3080\|laptop\|UNCONTROLLED"` in `wc-showcase/` returns `0` matches! Meanwhile `holosphere/README.md:109`, `silisense/README.md:64`, and `silikernels/cpu/avx512/README.md` run on RTX 3080 Laptop and already disclose uncontrolled laptop energy (`†`). | **`FALSIFIED_FALSE_ALARM`** |
| **3.3.5** | Weft invariant drift (`<=85` vs `<85`, `M7`/`M12`) | `weft-s111-geosphere-spec8-lean/weft/runtime/invariants/README.md:10` and `invariants.py:25,301` implement `accepted = t_val <= m_val` (`0 <= tension <= 85.0`), whereas `weft-s111-geosphere-spec8-lean/docs/corpus/claims-register.md:44,49` documents `M7` (`<=85` in prose vs `<85` in Lean/C/Python across 3 incompatible definitions) and `M12` (tension `~115` from step 1 vs 15–35 band). `optifab-pr16-merge/README.md:41` honestly scopes Finding 6 to Weft's 15 Python vectors. | **`CONFIRMED_BUG`** |
| **3.3.6** | Model inventory drift in `SiliGemma` (`247`/`4,666,330,403` vs `262`/`4,647,449,891`) | `siligemma/docs/ARCHITECTURE_FORMB_SILIGEMMA.md:41,44` retains historical Stage-1 Table 2.1 (`247` norms; `4,666,330,403` double-adding dead KV) and `docs/STAGE1_VERDICT.json:48,80` preserves historical `KILL_FALSIFIED` (SHA-pinned in CI). However, `siligemma/README.md:101-108` ALREADY publishes an explicit **"Verified Inventory & Documentation Artifacts"** errata table reconciling `247 -> 262`, `4,666,330,403 -> 4,647,449,891`, and `2,744.94 -> 2,154.83 MiB` alongside `docs/V2_VERDICT.json`. | **`PARTIAL_DISCLOSED_ERRATA`** |
| **3.3.7** | Inkling arch pin (`inkling2_loop` vs `inkling2`) claimed to require binding in `silqing` | `weft-loom-pr46/docs/inkling2-mini-setup/README.md:66-77` confirms the upstream `llama.cpp` GGUF `inkling2_loop` vs `b12568-mix-8eebad4` `inkling2` mismatch. **FALSIFIED ON `silqing`:** `silqing/README.md:1-35` is a standalone C++20/CUDA `.slqi` engine (`silqing_slqi.hpp`) with zero `llama.cpp` or `.gguf` dependency (`grep -rni "gguf\|inkling2_loop\|b12568"` in `silqing/` matches only a forbidden-extension hygiene list in `tests/test_silqing_cpu.py:130`). | **`FALSIFIED_ON_SILQING`** |
| **3.3.8** | Zone-B `MAX_INT_BITS = 3321` vs `3322` non-biconditional drift | `expedition/cartography/UNIFIED_OPERATOR_ATLAS.md:167-169` documents `3321` vs `3322` (`'9'*1000` needs `3322` bits) and proposes standardizing on `3321`. **LIVE FINDING BEYOND WEAVE:** `aletheia-s168-velocity-engine/aletheia/{claim_witness.py:35, magnetic_field_v21.py:46, zone_b_fuzzer.py:57}` all hardcode **`MAX_INT_BITS = 2048`** — establishing a genuine **3-way portfolio drift (`2048` vs `3321` vs `3322`)**! | **`CONFIRMED_3WAY_DRIFT`** |
| **3.3.9** | CFRP checker honesty (`3.38 ksi` vs `2.40 ksi`) vs `optifab` `PlantGate` | `aska-cfrp-strengthening-nan-zoneb/docs/audit.md:80-84` confirms `3.38 ksi > 0.60 f'c = 2.40 ksi` and already discloses it as open issue #4 item 1; `optifab-pr16-merge/formal/PlantGate/Spec.lean:17` proves `gate_ok_sound` for plant/weight Frobenius-budget gates, not ACI 440.2R beam flexure. | **`CONFIRMED_DISCLOSED`** |
| **3.3.10** | Repeat-count statistics (`halo-private` 2 vs 3 repeats; `aletheia` `5.742x` over 3 trials) | `halo-private/README.md:187` confirms 2-repeat failure vs 3-repeat recovery. `aletheia-s168-velocity-engine/studies/velocity-engine/REPORT.md:19,57` & `README.md:8` uses **`3` randomized trials** (meeting `halo-private`'s 3-repeat minimum, NOT the broken 2-repeat mode), though it does omit a calibrated A/A noise floor like `silikernels/cpu/avx512/README.md:20` (`6.397%` 1T / `18.557%` 8T). | **`PARTIAL_NUANCED`** |

### Bonus Section 3.1 False-Alarm Catches (Already Resolved on Live Disk)
1. **Section 3.1 Item 1 (`BW_16^int` missing `D_16` parity in `wc-opti` Round 04):** **`FALSIFIED / ALREADY RESOLVED`**. `wc-opti/infra/modal_round4_h200.py:672-734` (`_cvp_d16_torch_f64`, `cvp_rm14_torch_f64(..., bw16=True)`, `verify_lattice_membership_f64`) ALREADY implements the exact Conway-Sloane `D_16` even-sum parity-flip CVP and directly benchmarks `BW_16^int` against `2Z^16 + RM(1,4)` (`z = 10.1–14.2σ`, `Q_16` invariance `0.000 dB` vs `66.9–67.5%` broken).
2. **Section 3.1 Item 6 (`BRIDGE_12` non-scalar Krein missing in `silisense`):** **`FALSIFIED / ALREADY RESOLVED`**. `silisense/silisense/razor.py:604-690` (`nonscalar_krein_holonomy_detector`, `krein_holonomy_order_witness_q`) ALREADY implements the exact `G_3 = diag(3, 1, 1)` vs `I_3` split `(1, 2)` vs `(1, 1)`.
3. **Convergence C3 Anti-Goodhart Threshold Precision Catch:** `GLOBAL_CROSS_REPO_WEAVE_HY4.md:124` cites `k_h(ε=0.10, δ=0.01, M=10) = 70` (the conservative exponential bound `⌈(1/ε) ln(M/δ)⌉ = ⌈69.077⌉ = 70`). Exact rational arithmetic proves the **sharp** rational threshold for `10 * (9/10)^k_h <= 1/100` is **`k_h = 66`** (`k_h = 65` fails at `10 * 0.9^65 ≈ 0.01061 > 0.01`, `k_h = 66` passes at `0.00955 <= 0.01`, and `k_h = 70` yields `0.006266 <= 0.01`).

---

## 4. Formally Verified C3 + C5 Exact Bridge (`studies/mlabs_c3_c5_exact_bridge/`)

- **Lean 4.36.0 Pure-`Init` Proof Bundle (`packages = []`, `280/280` public theorems with literal `[]`: `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`):**
  - `lean/MLabsC3C5Bridge/ZeroAxiomRing.lean` (`185` theorems): Constructive `0`-axiom `Nat`, Grothendieck `Z`, commutative Gaussian integer `GZ` ring + conjugation + Brahmagupta–Fibonacci norm (`gzNormSq_mul`), and exact ordered rational field `Q` (`qAdd`/`qMul`/order/congruence laws + constructive multiplicative inverse `qInv_exists_of_ne_zero`).
  - `lean/MLabsC3C5Bridge/C5MantissaCliffs.lean` (`47` theorems): Constructive binary Euclidean division `divModFuel_spec`, single-binade (`v < 2^(p+1)`) `RneBinadeSpec`, `rneBinadeEval_spec`, universal `cliff_exact_iff`/`cliff_range_exact_iff`/`cliff_failure_witness`, plus all 6 Moissanite-Labs specializations (`W_max 64/65` within `128 * 65` budget, `bf16AddScale256`, genuine multiplicative RNE carry-scan `subUnityRneCarry_spec`/`subUnityMulRne_unity_spec`/`bf16CarryIter` with `509 -> 508` tie-to-even + `g=510` decay + `g=511/512` freeze + `>170%` error at `t=512` + FP32 `g=511/512` representability, `EBG32:b136s8` `INT8 78/156` + signed-`Z` 4-row `Block-H4` VNNI, `48/48` folded upper-bit parity, `U_64`/`BW_16^int` dyadic scale-shift & non-square `k^2 ≠ 2, 8` obstructions).
  - `lean/MLabsC3C5Bridge/C3ObstructionGame.lean` (`48` theorems): Universal `schur2_congruence_exact`, `schur2_psd_iff`, `schur2_not_psd_of_neg_pivot`, `schur2_singular_range_inclusion_iff`, `schur2_range_inclusion_failure_witness`, universal `herm2_schur_congruence_exact` & concrete `3 × 3` Hermitian `Z[i]` witness (`hermitian_3x3_schur_psd_witness`, `det = 76`), arbitrary-$m \times n$ `farkas_infeasibility_exact` (soundness), `farkas_lp_weak_duality`, sesquilinear `kreinInner_eigen_pairing_zero`, `krein_broken_pt_null_norm_exact`, `bridge12_nonscalar_krein_order_split`, formal pullback congruence `krein_neg_subspace_blocks_psd_congruence`, unified master theorem `c3_obstruction_game_master` (non-vacuous $m=2, n=1$ Farkas), `c3_anti_goodhart_holdout_bound`, `transverse_gl2_bilinear_readout_invariant`, `warp_drive_stacked_gram_range_inclusion`, `siliquant_rcross_reversal_exact`, and genuine operational-semantics `HoloInsn` IR obstructions (`holoemit_single_insn_cannot_add32`, `holoemit_bitwise_prog_cannot_add32`, `holoemit_warp_shuffle_unreachable`, `holoemit_ir_arithmetic_gap_obstruction`).
  - **Verification Gate Summary:** `280/280` public theorems with literal `[]` (`does not depend on any axioms`, exact theorem-name match), `lake build -R RC=0`, `-DwarningAsError=true RC=0` across all 5 files, `lake env leanchecker --fresh MLabsC3C5Bridge RC=0`, `16/16` real R5 falsification controls caught, `3x -I -B` bit-identical parity (`oracle.py` static `d0523c95...`, `oracle.py --test` `79a7d1b1...`, `test_oracle.py` `6/6` `rc=0`), `oracle.py --live-lean --check` PASS (`payload_sha256: 441ac4da...`), `aletheia mutate` **`142/142` (`100.0%`, `0` survivors)** (and `100/100` `100.0%` default cap), and `aletheia audit-check --lean-audit --allow-project-import MLabsC3C5Bridge --scripts oracle.py test_oracle.py --safety-scan --include-host-hygiene` **`status=PASS`, `0` findings** (`14` files, `PYCACHE=0`, `CRLF=0`, `leak_count=0`).

---

## 5. Study Artifact SHA-256 Manifest (`studies/mlabs_c3_c5_exact_bridge/SHA256SUMS`)

| File | SHA-256 |
|---|---|
| `README.md` | `f4b89bc31e30a40a8d2a1c8a5625d0fe3a86a3ea687ea558dd25235ff3f8a8e7` |
| `STAGE1_REPORT.md` | `50f8444493f66e21d86e619f5ece107b8cc537c6aec08625776022ffbc858629` |
| `STAGE1_VERDICT.json` | `57176424fc46a8df3333e19c88bac613f4ac5e641179f000936b0271a73414d1` |
| `lean/MLabsC3C5Bridge.lean` | `18ced11ab711241f9a98c012b35735a14cec145673ae8a79c0003e6020c5a7b3` |
| `lean/MLabsC3C5Bridge/C3ObstructionGame.lean` | `620b75f23b7b436a63b1c24e91711bb063ab722100e0633b1adc00a18917f8e6` |
| `lean/MLabsC3C5Bridge/C5MantissaCliffs.lean` | `fcd2b4314cd7d0260e8fc8d0fe3aa9c24a345894c2f9451f38fd544e4c700cea` |
| `lean/MLabsC3C5Bridge/ZeroAxiomRing.lean` | `add828f4bc1d310d88c0c3db0faf27576a3ee5f7307527d4c3f39c920b5aa375` |
| `lean/VerifyAxioms.lean` | `164f0291a8e9df23e7a89ec1ebc27b6c6c3130b3f0f55a2bc2345779e4bbdd73` |
| `lean/lake-manifest.json` | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `lean/lakefile.toml` | `e8b9781d1aa37a1790ef45aa10402efff61599dba6bcf262991ebe129d9d7c45` |
| `lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `oracle.py` | `776c62177d12d46fcbeaf3687953bf8bc58db54bd7778f3c774a4643eb03aeb0` |
| `test_oracle.py` | `87e99252f12a49d2fc07e5000c37788e419e8f9b3ec41bdaffa843591234c60f` |

