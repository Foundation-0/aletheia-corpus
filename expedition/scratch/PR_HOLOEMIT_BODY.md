## Summary

Add-only promotion of the **Pure-`Init` `Lean 4.36.0` Tier-1 + Tier-2 IR-to-PTX Lift** under `studies/holoemit_ir_lift/` alongside an additive CI verification workflow (`.github/workflows/verify-ir-lift.yml`), keeping all baseline `HoloEmit` (`A_16` SECDED / `AVX-512`) files and `ci.yml` untouched and conflict-free.

### What Is Included

1. **Tier-1 — Exact Two's-Complement `.s32` Semantics, PTX Clamp-to-32 Shifts & Quant Scale-Shift (`Int32Semantics.lean`, `Tier1IR.lean`):**
   - Extends `HoloIR` from `12` to `19` scalar ops (`addS32`, `subS32`, `mulLoS32`, `shrS32Imm`, `minS32`, `maxS32`, `cmpLtS32`) lowered to `21` `PTXInsn` constructors.
   - Formalizes exact NVIDIA PTX clamp-to-32 shift behavior (`shiftAmt32 sh = min sh.toNat 32`; `sh >= 32 -> 0` or `0 / -1` sign-fill for `shr.s32`), wrapping equivalences, exact no-overflow preconditions, sharp `INT8` dot-product accumulation cliff (`K = 133144` safe / `K = 133145` overflow), `W_max = 64` block scale-shift clearance, `BF16` scale-256 contrast (`258`), backward-compatible `a16FoldedParityPhys`, and arbitrary-init prologue/epilogue wrapper soundness (`compileTier1ToPTX_end_to_end_sound`, `quantScaleShift_PTX_end_to_end_exact`).

2. **Tier-2 — Volta+/Hopper/Blackwell-Safe Warp-Synchronous `shfl.sync.bfly.b32` & `H_2..U_64` Walsh-Hadamard PTX (`WHTAlgebra.lean`, `WarpPTX.lean`, `EmitPTX.lean`):**
   - Proves arbitrary-size ($N = 2^k$) Sylvester WHT equivalence (`hadMat_eq_bitParitySign`), $k$-stage XOR-butterfly correctness (`runButterflies_eq_whtMatVec`), exact Parseval conservation (`wht_parseval`), involution (`wht_involution`), and per-stage 32-bit overflow clearance (`wht_stage_no_overflow`).
   - Enforces full-warp `.reqntid` (`32, 1, 1` for `H_4..H_32`, `64, 1, 1` for `U_64`), uniform `membermask = 0xffffffff` across active 32-lane warps, `%p1 = (%tid.x < 2^k)` guards on `@%p1 ld.global.u32` / `@%p1 st.global.u32`, active `bar.sync 0` (`barSync0_necessary_for_U64`), and `%r6` scratch disjointness (`compileWHT_PTX_scratch_disjoint`).
   - Includes inductive `PTXTarget` (`sm_90` / `PTX 8.5`, `sm_120` / `PTX 8.7`) emission and universal token-stream printer-parser roundtrips (`parseTier1PTXToks_roundtrip`, `parseWarpPTXToks_roundtrip`).

3. **Pure-Stdlib Exact Oracle, Emitted PTX & Additive CI (`oracle.py`, `test_holoemit_lift.py`, `emitted_ptx/*.ptx`, `.github/workflows/verify-ir-lift.yml`):**
   - Zero-float, zero-bare-`assert` exact-`int`/`Fraction` oracle, full 21-op PTX parser/lockstep simulator, Lean 4 lexer + `lakefile.toml` whitelist validator, and `16/16` negative falsification controls.
   - `8/8` committed `.ptx` modules matching `holoemit-lift-dump` byte-for-byte.

### Local Verification Results

- **Lean `4.36.0` (`packages = []`, zero `leanOptions`):**
  - `lake build -R` (`RC=0`), `lake env lean -DwarningAsError=true` (`RC=0`), `VerifyAxioms.lean`: **`107/107` public theorems** (`12` `[]`, `15` `[propext]`, `80` `[propext, Quot.sound]`; `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `bv_decide`, `0` `partial def`), `lake env leanchecker --fresh HoloEmitLift` (`RC=0`).
  - `8/8` `holoemit-lift-dump` byte-exact parity against `studies/holoemit_ir_lift/emitted_ptx/*.ptx`.
  - Baseline `make lean` (`HoloEmit` `24/24` theorems + `leanchecker --fresh HoloEmit`) also verified green.
- **Offline CPU `ptxas` (`CUDA 13.4`, `CUDA_VISIBLE_DEVICES=""`):**
  - `8/8` PTX modules (`tier1_sm90`, `tier1_sm120`, `wht_h4_sm90`..`wht_h32_sm90`, `wht_u64_sm90`, `wht_u64_sm120`) assembled cleanly with **`0 B` stack frame, `0 B` spill stores, `0 B` spill loads**.
- **Isolated Python Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `studies/holoemit_ir_lift/test_holoemit_lift.py`: `6/6` unit & negative-control suites `OK` across all 3 modes.
  - `oracle.py --test` (`16/16` negative controls) & `oracle.py` (static audit): bit-identical across all 3 modes; `sha256sum -c SHA256SUMS` (`25/25 OK`); baseline `make verify test` (`5/5 OK`).
