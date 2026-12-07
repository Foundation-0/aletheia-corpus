# `Moissanite-Labs/holoemit` Tier-1 + Tier-2 Certified IR-to-PTX Lift

- **Target Upstream Commit (Read-Only):** `Moissanite-Labs/holoemit@e0e843e3a118` (strict `SOP-11` / `SOP-14` public-repo gate: zero writes or pushes to public `Moissanite-Labs/holoemit` prior to blinded external R2 PASS)
- **Toolchain & Axioms:** Pure-`Init` Lean `4.36.0` (`leanprover/lean4:v4.36.0`, `lake-manifest.json` `"packages": []`, `lakefile.toml` strictly whitelisted), **`107/107` public theorems** (`12` literal `[]` / `15` `[propext]` / `80` `[propext, Quot.sound]`) and **`1,497/1,497` `FullEnvAudit` constants** (`1,375` public + `122` private) with **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`**, `0` `grind`, `0` `bv_decide`, `0` `partial def`; `lake build -R RC=0`, `-DwarningAsError RC=0`, `lake env leanchecker --fresh HoloEmitLift RC=0`, and `8/8` `holoemit-lift-dump` byte-exact parity against `emitted_ptx/*.ptx`
- **Hardware Execution Posture:** `0` GPU execution (`CUDA_VISIBLE_DEVICES=""`); all `8` emitted NVIDIA PTX kernels verified offline on CPU via real `ptxas` (`CUDA 13.4`) for Hopper `sm_90` (`PTX 8.5`) and Blackwell `sm_120` (`PTX 8.7`) with **`0` bytes stack frame, `0` spill stores, `0` spill loads**

## What This Lift Closes (vs `holoemit@e0e843e3a118`)

Prior to this study (`MLABS_C3_C5_PARITY_REPORT.md` Section 2.2), `Moissanite-Labs/holoemit` certified exactly `12` scalar bitwise/predicated `UInt32` instructions (`constU32..selp`), with `0` integer arithmetic, `0` warp-shuffle, and `0` shared-memory instructions. This study delivers and formally proves **Tier-1** and **Tier-2** end-to-end with full Volta+/Hopper/Blackwell PTX ISA soundness:

1. **Tier-1 — Exact Two's-Complement `.s32` Arithmetic, PTX Clamp-to-32 Shifts & Guarded Quant Scale-Shift (`Int32Semantics.lean`, `Tier1IR.lean`):**
   - Extends `HoloIR` from `12` to **`19` scalar ops** (`addS32`, `subS32`, `mulLoS32`, `shrS32Imm`, `minS32`, `maxS32`, `cmpLtS32`) lowered to `21` `PTXInsn` constructors (`21/21` parsed and simulated fail-closed in `oracle.py` with strict `.reg` budget validation).
   - Models exact NVIDIA PTX ISA clamp-to-32 shift semantics (`shiftAmt32 sh = min sh.toNat 32`; `sh >= 32 -> 0` for `shl.b32`/`shr.u32` and `0 / -1` sign-fill for `shr.s32`, certified by `shlB32_clamp_ge_32`, `shrU32_clamp_ge_32`, `shrS32_clamp_ge_32`).
   - Proves exact two's-complement wraparound equivalences (`addS32_eq_u32_add`, `subS32_eq_u32_sub`, `mulLoS32_eq_u32_mul`, `shlB32_eq_ofS32_mul`), unconditional no-overflow for `shr.s32` (`toS32_shrS32_exact`), exact no-overflow homomorphisms, and wraparound necessity (`s32_add_overflow_wrap_witness`: `S32_MAX + 1 -> S32_MIN`).
   - Proves **`compileTier1ToPTX_end_to_end_sound`**, **`quantScaleShift_PTX_end_to_end_exact`**, **`quantScaleShift_PTX_int8_bounds`**, full backward-compatibility certification (**`evalLop3_0x96_eq_xor3`**, **`a16FoldedParity_applyAlloc`**, **`a16FoldedParity_PTX_exact`**), and arbitrary-uninitialized-register prologue/epilogue wrapper soundness (**`tier1_wrapper_sound_quantScaleShift`**, **`tier1_wrapper_sound_a16FoldedParity`**) with `.reqntid 1, 1, 1`.
   - Bridges directly to `EXP-MLABS-C3-C5-EXACT-BRIDGE`: sharp `INT8` dot-product cliff (`K = 133144` safe / `K = 133145` overflow), `W_max = 64` block scale-shift clearance (`266,371,072 <= 2^31 - 1`), `BF16` scale-256 contrast (`256 + 1 + 1 = 258` exact in `.s32`), and `INT8` `WHT_8` peak `156` clearance.

2. **Tier-2 — Volta+/Hopper/Blackwell-Safe Warp-Synchronous `shfl.sync.bfly.b32` & Certified `H_2..U_64` Walsh-Hadamard PTX (`WHTAlgebra.lean`, `WarpPTX.lean`, `EmitPTX.lean`):**
   - Proves arbitrary-size (`N = 2^k`, all `k : Nat`) Sylvester Walsh-Hadamard equivalence with `(-1)^{popcount(i & j)}` (`hadMat_eq_bitParitySign`), `k`-stage XOR-butterfly equivalence (`runButterflies_eq_whtMatVec`), exact Parseval conservation (`wht_parseval`: `||H_N x||^2 = N ||x||^2`), exact involution (`wht_involution`: `H_N (H_N x) = N x`), and per-stage 32-bit no-overflow bounds (`wht_stage_no_overflow`).
   - Enforces full Volta+ (`sm_70+`, `sm_90`, `sm_120`) `shfl.sync` active-lane `membermask` and memory-bounds soundness: emits exact full-warp `.reqntid` (`32, 1, 1` for 1-warp `H_4..H_32`, `64, 1, 1` for 2-warp `U_64`), explicit uniform `membermask = 0xffffffff` across all 32 active warp lanes, and `%p1 = (%tid.x < 2^k)` guards on both `@%p1 ld.global.u32` and `@%p1 st.global.u32` (with Lean necessity proofs `shflMembermask_partialWarp_invalid`, `shflMembermask_submask_fullWarp_invalid`, `unguarded_H4_H8_H16_memFault`, and `execWHTKernel_guarded_sound`).
   - Formalizes operationally active `bar.sync 0` (`smemPending -> smemVisible`, `smemDirty`) and direct `tidReg`-indexed `st.shared.u32` with necessity witness **`barSync0_necessary_for_U64`**, hardware warp-boundary impossibility **`shfl_cannot_cross_warp`**, and `%r6` scratch-register disjointness **`compileWHT_PTX_scratch_disjoint`**.
   - Proves **`compileWHT_to_PTX_end_to_end_sound`** & **`compileWHT_to_PTX_involution_sound`** across `H_2..U_64` plus all `20` single-pass and two-pass INT8/INT16 overflow clearances (`wht_int8_int16_overflow_free_bounds`), universal zero-axiom token-stream roundtrips (`parseTier1PTXToks_roundtrip`, `parseWarpPTXToks_roundtrip`), and Choice-free inductive `PTXTarget` emission (`0` `Classical.choice` across all `1,497` `HoloEmitLift` constants).
   - **Law-4 Distinction on `U_64`:** Our 6-stage kernel implements the exact involutive 64-point Sylvester Walsh-Hadamard transform `U_64_WHT = H_64 = H_2 (x) H_32` (`H_64^2 = 64 I_64`). This is distinct from `wc-opti`'s non-involutive Kronecker rotation `U_64^{Had.16.3} = (1/8)(H_4 (x) Had.16.3)` (`U^T != U`, `U U^T = I`); both share the `64 * B` infinity-norm bound (`64 * 127 = 8128 << 2^31`), and our intra-warp `H_4` butterfly (`masks 1, 2`) directly certifies the `H_4` Kronecker factor.

## Staged PR Integration Plan for `Moissanite-Labs/holoemit` (Post Blinded R2 PASS)

Do **not** push directly to `Moissanite-Labs/holoemit` before blinded external R2 audit PASS. Once R2 PASS is recorded in `AUDIT_LOG.md`, integrate cleanly via a single additive PR:

1. **Add modules under `lean/HoloEmit/`** (zero breaking edits to existing `A_16` SECDED proofs):
   - `lean/HoloEmit/Int32Semantics.lean` (from `lean/HoloEmitLift/Int32Semantics.lean`)
   - `lean/HoloEmit/WHTAlgebra.lean` (from `lean/HoloEmitLift/WHTAlgebra.lean`)
   - `lean/HoloEmit/WarpPTX.lean` (from `lean/HoloEmitLift/WarpPTX.lean`)
   - Extend `lean/HoloEmit/IR.lean`, `RegAlloc.lean`, `EmitPTX.lean`, and `Proofs.lean` with the `7` Tier-1 `.s32` opcodes + `EmitPTX` Volta+/Hopper/Blackwell PTX 8.5/8.7 warp renderer and `HoloEmitDump.lean` subcommands (`tier1_sm90`, `wht_h4_sm90`..`wht_u64_sm120`).
   - Extend `lean/AxiomAudit.lean` with all `107` new `#print axioms` checks (`0` `Classical.choice`, `0` `sorryAx`, `0` `ofReduceBool`).
   - Add `tests/test_holoemit_ir_lift.py` + offline `ptxas -arch=sm_90` / `sm_120` zero-spill CI job (checking GitHub CodeQL default-setup state per `SOP-14` before touching workflows).

## Reproduction Commands (CPU-Only, `0` GPU)

```bash
# 1. Run 3x R4 isolated exact-Z/exact-Q oracle parity + 16/16 R5 controls
CUDA_VISIBLE_DEVICES="" python3 -I -B oracle.py --test
CUDA_VISIBLE_DEVICES="" python3 -I -B oracle.py > /tmp/o1.json
CUDA_VISIBLE_DEVICES="" python3 -I -O -B oracle.py > /tmp/o2.json
CUDA_VISIBLE_DEVICES="" python3 -I -B -W error oracle.py > /tmp/o3.json
cmp /tmp/o1.json /tmp/o2.json && cmp /tmp/o1.json /tmp/o3.json

# 2. Run full live Lean 4.36.0 (lake build -R, -DwarningAsError, VerifyAxioms, leanchecker --fresh,
#    8/8 holoemit-lift-dump byte parity) + live offline CPU ptxas zero-spill check + exact disk parity
CUDA_VISIBLE_DEVICES="" python3 -I -B oracle.py --live-lean --live-ptxas --check

# 3. Run unit + boundary + R5 test suite
CUDA_VISIBLE_DEVICES="" python3 -I -B test_holoemit_lift.py

# 4. Verify SHA-256 manifest
sha256sum -c SHA256SUMS
```
