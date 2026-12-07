# `Moissanite-Labs/holoemit` Tier-1 + Tier-2 Certified IR-to-PTX Lift Report (R1 Hardware-Soundness Closure)

- **Date:** `2026-12-03`
- **Mission:** `EXP-HOLOEMIT-IR-LIFT` R1 Closure (`P0=1/1`, `P1=7/7`, `P2=11/11` closed; CPU / Pure-`Init` Lean `4.36.0` / Exact-$\mathbb{Z}$ / Exact-$\mathbb{Q}$ / offline CPU `ptxas` only; `0` GPU execution; `0` writes or pushes to public `Moissanite-Labs/holoemit@e0e843e3a118` prior to blinded R2 PASS under `SOP-11` / `SOP-14`)
- **Verified Study Bundle:** `$HOME/Projects/expedition/studies/holoemit_ir_lift/` (`HoloEmitLift` Lean `4.36.0` library + `emitted_ptx/` `8` real NVIDIA PTX kernels + `oracle.py` + `test_holoemit_lift.py` + `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` + `README.md` + `SHA256SUMS`)
- **Overall Verdict (`Law-4: N1`, Ready for Blinded R2):** **`PASS`** (`6/6` kill gates `True`, `107/107` Pure-`Init` Lean `4.36.0` public theorems + `1,497/1,497` `FullEnvAudit` constants with **`0` `Classical.choice`/`sorryAx`/`ofReduceBool`**, `leanchecker --fresh RC=0`, `8/8` `holoemit-lift-dump` byte-exact parity against `emitted_ptx/*.ptx`, `8/8` CPU `ptxas` `sm_90`/`sm_120` assemblies with `0` spill, `16/16` R5 controls caught, `aletheia mutate 180/180 = 100.0%` def & `--guards require_ok`, `audit-check` `0` findings)

---

## 1. R1 Remediation Closure Matrix (`P0: 1/1 | P1: 7/7 | P2: 11/11`)

| Finding | Status | Technical Closure |
|---|---|---|
| **P0-1** | **CLOSED** | Added explicit `membermask : UInt32` to `WarpPTXInsn.shflSyncBflyB32` and Volta+ `shflMembermaskValid` check in `WarpPTX.lean` (proving `shflMembermask_partialWarp_invalid`, `shflMembermask_submask_fullWarp_invalid`, `shflMembermask_fullWarp_valid`); emitted exact full-warp `.reqntid` (`32, 1, 1` for `H_4..H_32`, `64, 1, 1` for `U_64`; `1, 1, 1` for Tier-1), uniform `0xffffffff` `membermask`, and `%p1 = (%tid.x < N)` guards on both `@%p1 ld.global.u32` and `@%p1 st.global.u32` (with `unguarded_H4_H8_H16_memFault` + `execWHTKernel_guarded_sound`); hardened `oracle.py` to enforce `.reqntid`, Volta+ active-warp `membermask`, and length-`N` OOB guards (`R5_13_PARTIAL_WARP_BAD_MEMBERMASK`, `R5_14_MISSING_BOUNDS_GUARD_OOB`). |
| **P1-1** | **CLOSED** | Aligned `shiftAmt32`, `shrS32`, `shrU32`, `shlB32`, `quantScaleShiftInt`, `Tier1IR.lean`, `oracle.py`, and `test_holoemit_lift.py` to exact NVIDIA PTX ISA clamp-to-32 shift semantics (`min sh 32`: `sh >= 32 -> 0 / sign-fill`), proved `shiftAmt32_le_32`, `shiftAmt32_eq_min`, `shlB32_clamp_ge_32`, `shrU32_clamp_ge_32`, `shrS32_clamp_ge_32`. |
| **P1-2** | **CLOSED** | Added fail-closed `else: raise LiftError("PTX_SIM_UNHANDLED", ...)` to both `simulate_tier1_entry` and `simulate_wht_entry` (`R5_15_UNHANDLED_OP_NO_SILENT_DROP` + WHT test). |
| **P1-3** | **CLOSED** | Expanded `_PTX_ARITY`, `parse_ptx_module`, and `simulate_tier1_entry` to cover all `21/21` Tier-1 `PTXInsn` forms (incl. `mov.u32` reg, `or.b32`, `xor.b32`, `shl.b32` imm/reg, `popc.b32`, `setp.eq.u32` reg, `setp.ne.u32`, `setp.lt.s32`, `selp.b32` reg/imm, `sub.s32`) + Tier-2 forms, plus strict `.reg` budget parsing and per-operand index validation (`test_04`). |
| **P1-4** | **CLOSED** | Executed `holoemit-lift-dump` across all `8/8` subcommands inside `run_live_lean_audit` enforcing byte-for-byte equality against `emitted_ptx/*.ptx` (`verify_emitter_ptx_parity`); formalized Tier-1 arbitrary-init prologue/epilogue (`tier1_wrapper_sound_quantScaleShift`, `tier1_wrapper_sound_a16FoldedParity`) and Tier-2 guarded kernel wrapper (`execWHTKernel_guarded_sound`). |
| **P1-5** | **CLOSED** | Split `CTAState` shared memory into `(smemPending, smemVisible, smemDirty)` flushed only by `.barSync0`, implemented direct `tidReg`-indexed `applySharedStoresAux` with OOB `memFault`, and formally proved `barSync0_necessary_for_U64` (removing `.barSync0` triggers both `syncFault = true` and wrong output `32 != 64`). |
| **P1-6** | **CLOSED** | Moved `a16FoldedParityPhys` into `Tier1IR.lean` and formally proved `evalLop3_0x96_eq_xor3`, `a16FoldedParity_applyAlloc`, and `a16FoldedParity_PTX_exact` (all audited in `VerifyAxioms.lean`, `0` Choice). |
| **P1-7** | **CLOSED** | Audited and hashed `lean/lakefile.toml` (plus `lean-toolchain` and `lake-manifest.json`) in `audit_lean_static` via `tomllib` dict-typed keyset whitelist rejecting `leanOptions`/`moreLeanArgs`/unexpected targets (`R5_16_LAKEFILE_LEAN_OPTIONS_REJECTED`). |
| **P2-1..11** | **CLOSED** | `P2-1`: explicit `dsimp only ...; rfl`; `P2-2`: all `20` single-pass & two-pass INT8/INT16 bounds in `wht_int8_int16_overflow_free_bounds`; `P2-3`: unconditional `Fraction(norm_y, n) == Fraction(norm_x, 1)`; `P2-4`: added `set_option`/`ofReduceBool`/`reduceBool`/`sorryAx`/`run_cmd`/`elab`/`syntax` to `_FORBIDDEN_LEAN_RE`; `P2-5`: char-literal, raw-string `r#"..."#`, and code-preserving `s!"...{...}..."` states in `strip_lean_comments`; `P2-6`: wrapped all IO & subprocess calls into `LiftError`; `P2-7`: exact entry-name checks (`PTX_ENTRY_NAME_MISMATCH`); `P2-8`: proved `%r6` scratch disjointness `compileWHT_PTX_scratch_disjoint`; `P2-9`: separated `static_pass` (`KG1..KG4`) from `overall_pass` (`KG1..KG6`); `P2-10`: zero `ast.Div` (`/` replaced with `.joinpath(...)` in both Python files); `P2-11`: inductive `PTXTarget` enum eliminating `BEq String` `Classical.choice` (`FullEnvAudit` `1,497/1,497` `0`-Choice). |

---

## 2. Real Emitted NVIDIA PTX Kernels & Offline CPU `ptxas` Zero-Spill Verification (`0` GPU)

All `8` `.ptx` kernels were emitted directly by `lake exe holoemit-lift-dump` (`8/8` byte-exact parity enforced inside `oracle.py --live-lean`) and assembled offline on CPU (`CUDA_VISIBLE_DEVICES=""`) via real NVIDIA `ptxas` (`Cuda compilation tools, release 13.4`):

| Emitted Kernel File | Arch (`PTX ISA`) | Entry Function(s) & `.reqntid` | `ptxas` Regs | Barriers | Smem (B) | Stack / Spill | Exact-$\mathbb{Z}$ Oracle Sim |
|---|---|---|---:|---:|---:|---|---|
| `emitted_ptx/tier1_sm90.ptx` | `sm_90` (`8.5`) | `holo_tier1_quant_scale_shift_s8`, `holo_a16_folded_parity_compat` (`.reqntid 1,1,1`) | `8`, `8` | `0`, `0` | `0`, `0` | **`0 / 0 / 0`** | `8/8` quant + `9/9` parity PASS |
| `emitted_ptx/tier1_sm120.ptx` | `sm_120` (`8.7`) | `holo_tier1_quant_scale_shift_s8`, `holo_a16_folded_parity_compat` (`.reqntid 1,1,1`) | `8`, `8` | `0`, `0` | `0`, `0` | **`0 / 0 / 0`** | `8/8` quant + `9/9` parity PASS |
| `emitted_ptx/wht_h4_sm90.ptx` | `sm_90` (`8.5`) | `holo_wht_h4_bfly` (`.reqntid 32,1,1`, `23` insns, `@%p1` guarded) | `14` | `0` | `0` | **`0 / 0 / 0`** | `4/4` vecs (matvec+Parseval+inv) PASS |
| `emitted_ptx/wht_h8_sm90.ptx` | `sm_90` (`8.5`) | `holo_wht_h8_bfly` (`.reqntid 32,1,1`, `29` insns, `@%p1` guarded) | `14` | `0` | `0` | **`0 / 0 / 0`** | `4/4` vecs (matvec+Parseval+inv) PASS |
| `emitted_ptx/wht_h16_sm90.ptx` | `sm_90` (`8.5`) | `holo_wht_h16_bfly` (`.reqntid 32,1,1`, `35` insns, `@%p1` guarded) | `12` | `0` | `0` | **`0 / 0 / 0`** | `4/4` vecs (matvec+Parseval+inv) PASS |
| `emitted_ptx/wht_h32_sm90.ptx` | `sm_90` (`8.5`) | `holo_wht_h32_bfly` (`.reqntid 32,1,1`, `41` insns, `@%p1` guarded) | `14` | `0` | `0` | **`0 / 0 / 0`** | `4/4` vecs (matvec+Parseval+inv) PASS |
| `emitted_ptx/wht_u64_sm90.ptx` | `sm_90` (`8.5`) | `holo_wht_u64_tiled` (`.reqntid 64,1,1`, `56` insns, `@%p1` guarded) | `14` | `1` | `256` | **`0 / 0 / 0`** | `4/4` vecs (matvec+Parseval+inv) PASS |
| `emitted_ptx/wht_u64_sm120.ptx` | `sm_120` (`8.7`) | `holo_wht_u64_tiled` (`.reqntid 64,1,1`, `56` insns, `@%p1` guarded) | `14` | `1` | `256` | **`0 / 0 / 0`** | `4/4` vecs (matvec+Parseval+inv) PASS |

---

## 3. Complete Verification Gate Matrix

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Lean `4.36.0` Pure-`Init` Live Replay** | Cold `.lake`-free `oracle.py --live-lean --live-ptxas --check` (`lake build -R`, `-DwarningAsError`, `VerifyAxioms.lean`, `leanchecker --fresh HoloEmitLift`, `8/8` `holoemit-lift-dump` parity) | **PASS (`RC=0`)**: **`107/107`** public theorems (`12` `[]` / `15` `[propext]` / `80` `[propext, Quot.sound]`, **`0` `Classical.choice`, `0` `sorryAx`, `0` `ofReduceBool`**), `packages = []`, `lakefile.toml` whitelisted |
| **`FullEnvAudit` (`HoloEmitLift.*` + private)** | `Lean.collectAxioms` across all `1,497` constants (`1,375` public + `122` private) | **PASS (`1,497/1,497`, `bad = 0`)**: **`0` `Classical.choice`** anywhere in environment |
| **Offline `ptxas` Assembly (`0` GPU)** | `ptxas -arch=sm_90` & `-arch=sm_120 -v` on `8/8` `.ptx` files | **PASS (`8/8` `RC=0`)**: `0` stack, `0` spill stores, `0` spill loads, `8–14` regs |
| **R5 Domain-Valid Falsification (`--test`)** | `oracle.py --test` (`16` real semantic & hardware traps incl. partial-warp `membermask`, unguarded OOB `ld.global.u32`, non-silent unhandled op, `lakefile.toml` `leanOptions`) | **PASS (`16/16` caught, `0` survivors)** |
| **`3x -I` Bit-Identical Parity (R4)** | `-I -B`, `-I -O -B`, `-I -B -W error` on `oracle.py`, `oracle.py --test`, `test_holoemit_lift.py` | **PASS**: static `f7e02ed1...`, `--test` `e91624ac...`, `test_holoemit_lift.py` `6/6 OK`, `0` `ast.Div` / `float` / bare `assert` |
| **`aletheia mutate` (R5 Mutation Gate)** | `mutate oracle.py --max-mutants 0 --workers 4` (default AND `--guards require_ok`) | **PASS**: **`180/180` (`100.0%`, `0` survivors, `truncated: False`)** on both runs |
| **`aletheia audit-check`** | `audit-check studies/holoemit_ir_lift --lean-audit --allow-project-import HoloEmitLift --scripts oracle.py test_holoemit_lift.py --safety-scan --include-host-hygiene --strict-ancestors` | **PASS (`status=PASS`, `0` findings)**: `25` files, `r4=2/2`, `lean=8/8` (`0` findings/notices), `PYCACHE=0`, `CRLF=0`, `leak_count=0`, `.lake=0` |
| **Artifact Integrity (`SHA256SUMS`)** | `sha256sum -c SHA256SUMS` + RO check on `$HOME/Projects/holoemit` (`e0e843e3a118`) | **PASS (`24/24 OK`, `SHA256SUMS` `fc6003b6...`; upstream clean RO)** |

---

## 4. Study Artifact SHA-256 Manifest (`studies/holoemit_ir_lift/SHA256SUMS`)

- **`STAGE1_VERDICT.json` `payload_sha256`:** `e6825d4317ba15e4828690ad2b567a4be20559c154d7ec826789a3348f5bdb3b`
- **`SHA256SUMS` file SHA-256:** `fc6003b6b78df7db7d49aa2f61ea545fb213a47da4314a1f36a69a65ca254354`

| File | SHA-256 |
|---|---|
| `README.md` | `6358e8eac65cdf744340df27b336709d94f84aa5a39656f326db5bb6a704a187` |
| `STAGE1_REPORT.md` | `6063edd3631a640382a489cd35b1705945d95ca124b9927202a4557c051b7579` |
| `STAGE1_VERDICT.json` | `26af95ce4f4484426a8e1095a55c11353cb35127b6dcb67ceca71bd037f505b7` |
| `emitted_ptx/tier1_sm90.ptx` | `7a4ce32b6e4d4e87f76adc22ff9f1730b663bf0e4cbf3f59ae8e64a678d2d537` |
| `emitted_ptx/tier1_sm120.ptx` | `0c10981b5e0564af7daba317fcd9c55614bee3f87c1113afb4f383673eac92b6` |
| `emitted_ptx/wht_h4_sm90.ptx` | `e85cba0bb589493ddd332e490a6f9234db968efddbba67ccb9cae44526e35258` |
| `emitted_ptx/wht_h8_sm90.ptx` | `564eebc33b758daaff1c4a8da4b19ba7c36b94d6239975fa9d4a3d991e0102f3` |
| `emitted_ptx/wht_h16_sm90.ptx` | `544140fe8a56e704e9193b09ad2ff9721a3b3a9cc31a5629cbf0702bfe23e64c` |
| `emitted_ptx/wht_h32_sm90.ptx` | `386885344406d79d41552e690a0542a6e3e7ef5419bb2f8ad405b99cb29596a0` |
| `emitted_ptx/wht_u64_sm90.ptx` | `013af676ffbbc15a49487d9d44fb236540fd9b69871b2ad4b231a0b97de9f024` |
| `emitted_ptx/wht_u64_sm120.ptx` | `1ccdda55903c9e4ff8af7cf8082bccde5802342b145f41ac8f178614c8bc171c` |
| `lean/HoloEmitLift.lean` | `77544e88d1fd9338014ec22ef1894e5b04a9f6571b37eee9c84e13da500f17e5` |
| `lean/HoloEmitLift/EmitPTX.lean` | `9628cabc32b0485342e41b6a1d31a14d380ac193a331462ea17fd3b500cbe319` |
| `lean/HoloEmitLift/Int32Semantics.lean` | `482712d2f0e76ead776e5e94d13c2d00628500483563fa813b6c8a222baa63f9` |
| `lean/HoloEmitLift/Tier1IR.lean` | `d3cf68155783ce322a4a1ea5689f6fb1b12a28cf741a4024cec4cc08bdebce48` |
| `lean/HoloEmitLift/WHTAlgebra.lean` | `00a4d1ea634883caa4d7222646b0ffff1b01c4223c693b6eb6c6b27f5fb35ebf` |
| `lean/HoloEmitLift/WarpPTX.lean` | `164770bd0494377a3a32729adc9e8b811527d7f9cc9d36efc3e1ff6e8d8d3f1c` |
| `lean/HoloEmitLiftDump.lean` | `9ce29ee7d49a74c71359c31a27015353a2511ac67ae5a6a31f51d8e28fa89036` |
| `lean/VerifyAxioms.lean` | `d36b50234783f9e5db9ff3caeaf809d142804db7bf401d69f48ec687b994d853` |
| `lean/lake-manifest.json` | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `lean/lakefile.toml` | `7570e94ddff65cf7a42c42f469b0afe004a27293ffb4577b224ab418a2bde911` |
| `lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `oracle.py` | `a019b38fce7a383ed266ee79d17a95ba5c76f9b1f14c1c1b94bf8e823bf9ca25` |
| `test_holoemit_lift.py` | `d5b57e4e237b274fbfd5b2ef9f03aeaf7e3ecb0de7e5e95a683c0f339bb42f4c` |
