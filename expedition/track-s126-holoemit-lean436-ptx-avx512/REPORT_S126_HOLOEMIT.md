# Track S126 Report: `HoloEmit` — Pure-`Init` `Lean 4.36.0` Zero-Spill `sm_86` PTX & 16-Lane `AVX-512` `[16, 11, 4]` `A_16` SECDED Compiler

**Track:** `S126` (`EXP-Q29b` + `W13-OBS-BVDECIDE`)  
**Epistemic Status:** `[EXACT_PROVEN]` (`24/24` `Lean 4.36.0` pure-`Init` theorems, `leanchecker --fresh` `EC=0`, `0` `Classical.choice`, `0` `bv_decide`, `0` `native_decide`, `0` `sorryAx`) + `[SILICON_VERIFIED]` (`ptxas -arch=sm_86 -v` `0 B` spill across `3/3` kernels + live `AVX-512` `65,536/65,536` bit-exact execution on `i9-11900H`)  
**Toolchain:** `leanprover/lean4:v4.36.0` (`packages: []` in `lake-manifest.json`), `CUDA 13.4` (`ptxas V13.4.92`, offline CPU-only), `GCC 16.2.1` (`-O3 -std=c11 -Wall -Wextra -Werror`)

---

## 1. Executive Summary & Architectural Closure

`HoloEmit` is a clean-room, pure-`Init` **`Lean 4.36.0` verified zero-spill micro-compiler** targeting both NVIDIA Ampere **`sm_86` PTX 7.5** (`lop3.b32`, `popc.b32`, `setp`, `selp.b32`) and Intel **`AVX-512` (`F/BW/VL/VPOPCNTDQ`)** 16-lane `512`-bit intrinsics (`_mm512_ternarylogic_epi32`, `_mm512_popcnt_epi32`, `_mm512_cmpeq_epi32_mask`, `_mm512_mask_blend_epi32`).

Unlike external BitVec-SAT stacks audited in Wave 13 (`aeyakovenko/lean-svm @ 2e36957296`, which leaves its linear-scan register allocator unverified and relies on `36 / 91` `<decl>._native.bv_decide.ax_*` compiled C LRAT axioms plus `Classical.choice`), `HoloEmit` closes **both** TCB gaps simultaneously:

1. **Zero-Spill Register Allocator Translation Validation (`checkValidAlloc_zero_spill` & `checkValidAlloc_sound`):**
   - `HoloEmit/RegAlloc.lean` pairs an executable, total (`0` `partial def`) coalescing linear-scan allocator (`allocateZeroSpill`) over general-purpose `PReg`s `%r0..%r30` (`allPRegs31`) with a single-pass `O(N)` kernel-transparent boolean validator (`checkValidAlloc`) using primitive binary `Nat.beq`/`Nat.blt`/`Nat.ble` predicates, reserving `%r31` (`ptxScratchReg`) exclusively for PTX variable-shift mask scratch (`p.val < 31`, `maxRegs ≤ 31`).
   - `checkValidAlloc_zero_spill` proves constructively (`[propext]` only) that whenever `checkValidAlloc prog m = true`, `m.spillCount = 0 ∧ m.maxRegs ≤ 31`.
   - `checkValidAlloc_sound` proves constructively that whenever `checkValidAlloc prog m = true`, `applyAlloc prog m` succeeds and physical-register execution on `Fin 32` produces the **exact same `UInt32` output** as unbounded virtual-register SSA execution (`VReg = Nat`) for **all** input argument vectors.
2. **Scratch-Faithful Dual-Backend End-to-End Lowering (`compileToPTX_end_to_end_sound`, `ptx_r31_scratch_clobber_rejected`, & `compileToAVX512_end_to_end_sound`):**
   - `HoloEmit/EmitPTX.lean` explicitly models the `%r31` (`ptxScratchReg`) scratch write inside `execPTXInsn (.shlB32Reg dst l r)` (`regs1 := writeReg st.regs ptxScratchReg (st.regs r &&& 31)` followed by `writeReg regs1 dst (regs1 l <<< regs1 ptxScratchReg)`), matching the concrete `and.b32 %r31, r, 31; shl.b32 d, l, %r31;` emission sequence, and zero-initializes all non-parameter general-purpose registers `%r0..%r30` via `mov.u32 %rK, 0;` at `.visible .entry` prologues to match `bindParams` and `EmitAVX512`.
   - Composes `checkValidAlloc_sound` with `applyAllocInsn_noScratch` + `lowerInsnPTX_sound` (`PTXState` agreement on all `q ≠ ptxScratchReg` plus `%p0`) and per-lane `lowerInsnAVX512_lane_sound` (`AVX512State` over `16`-lane `zmm0..zmm31` + `k1`), while `ptx_r31_scratch_clobber_rejected` formally proves that a forged `v0 ↦ %r31` `.shlReg` allocation is rejected by `checkValidAlloc` (at both `maxRegs = 32` and `maxRegs = 31`) and `allocateZeroSpill 32`, and exhibits the exact `64` vs `16` clobber divergence in `evalPTXProg`.
   - **Explicit Text-Rendering TCB Boundary:** Symbolic target semantics (`PTXState`/`execPTXInsn` and `AVX512State`/`execAVX512Insn`) are kernel-verified end to end; string serialization (`formatPTXInsn`/`renderPTXFunction`, `formatAVX512Insn`/`renderAVX512Function`, and `HoloEmitDump.lean`) forms a minimal syntactic pretty-printer TCB validated downstream by `ptxas -arch=sm_86 -v`, `cuobjdump -sass`, and live `gcc -O3 -Wall -Wextra -Werror` `65,536`-word `AVX-512` silicon execution.
3. **Pure-Kernel `lop3` / `vpternlogd` & `[16, 11, 4]` `A_16` SECDED Proofs (`0` `bv_decide`, `0` `Classical.choice`):**
   - Eliminates `Classical.choice` even from `Init`'s `UInt8`/`UInt32` `BEq` and `BitVec.getLsbD_not` by introducing `0`-axiom `u8Eq`/`u32Eq`/`u32Ne` (`Nat.beq x.toNat y.toNat`) and proving `bv32_not_lsb` from `BitVec.not_def` + `BitVec.getLsbD_xor`.
   - Proves exact `lop3.b32` / `vpternlogd` truth-table opcodes **`0x96` (`a ^ b ^ c`)**, **`0xE8` (`(a & b) | (a & c) | (b & c)` majority)**, and **`0xCA` (`(a & b) | (~a & c)` mux)** over all $2^{96}$ 32-bit triples via 8-case per-bit `getLsbD` reflection.
   - Proves exact $GF(2)$ linearity of `popc32` parity (`popc32_parity_xor`) and the `[16, 11, 4]` `A_16` syndrome (`a16Syndrome_xor_linear`), lifting kernel `decide` on the 11 systematic basis words (`DATA_POSITIONS = {3,5,6,7,9,10,11,12,13,14,15}`, `SYNDROME_MASKS = {0xFFFF, 0xAAAA, 0xCCCC, 0xF0F0, 0xFF00}`, matching external `include/razor_abi_4byte_sys.h:177-212`) across all `16` SIMD lanes (`lane : Fin 16`) for **all $2^{11} = 2,048$ clean codewords**, **all $2,048 \times 16 = 32,768$ 1-bit SEC recovery states**, and **all $2,048 \times 120 = 245,760$ 2-bit DED zero-miscorrection states**.

---

## 2. Cold `Lean 4.36.0` Build, `leanchecker --fresh`, & Complete Axiom Audit

Executed in an isolated temporary build directory under `env -i PATH="<ELAN_BIN>:/usr/bin:/bin" CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`:

| Gate | Result | Details |
| :--- | :--- | :--- |
| `lake-manifest.json` | **`"packages": []`** | Pure `Init` only (`0` Mathlib, `0` Batteries, `0` `Std.Tactic.BVDecide`) |
| `lake build` (`24/24` jobs) | **`PASS` (`17.960 s`)** | `0` errors, `0` warnings across `8` `.lean` files (`2,260` LoC) |
| `lake env leanchecker --fresh HoloEmit` | **`PASS` (`63.159 s`)** | Independent fresh kernel environment replay (`EC=0`) |
| `lake env lean AxiomAudit.lean` | **`24 / 24 PASS`** | `4/24` `[propext]`, `20/24` `[propext, Quot.sound]` |
| `Classical.choice` count | **`0 / 24`** | `100%` constructive across all definitions and proofs |
| `_native.bv_decide.ax_*` / `ofReduceBool` | **`0 / 24`** | `0` compiled C LRAT or native-evaluation axioms |
| `sorryAx` / `partial def` / custom `axiom` | **`0 / 24`** | `100%` total & closed |

### Complete 24-Theorem Catalog (`HoloEmit/Proofs.lean`)

| # | Public Theorem | Axiom Footprint | Statement Summary |
| :--- | :--- | :--- | :--- |
| 1 | `evalLop3_getLsbD_eq_lutBool` | `[propext, Quot.sound]` | Every `imm8` of 8-minterm `evalLop3` matches per-bit `evalLutBool` for all `i < 32` |
| 2 | `evalLutBool_0x96_eq_xor` | `[propext, Quot.sound]` | `evalLutBool 0x96 ba bb bc = xor (xor ba bb) bc` |
| 3 | `lop3_0x96_exact` | `[propext, Quot.sound]` | `evalLop3 0x96 a b c = a ^^^ b ^^^ c` over all `UInt32^3` |
| 4 | `vpternlogd_0x96_exact` | `[propext, Quot.sound]` | 16-lane `512`-bit `vpternlogd 0x96` equals exact lane-wise 3-input XOR |
| 5 | `lop3_0xE8_majority_exact` | `[propext, Quot.sound]` | `evalLop3 0xE8 a b c = (a &&& b) \|\|\| (a &&& c) \|\|\| (b &&& c)` |
| 6 | `lop3_0xCA_mux_exact` | `[propext, Quot.sound]` | `evalLop3 0xCA a b c = (a &&& b) \|\|\| (~~~a &&& c)` |
| 7 | `checkValidAlloc_zero_spill` | `[propext]` | `checkValidAlloc prog m = true -> m.spillCount = 0 /\ m.maxRegs <= 31` |
| 8 | `checkValidAlloc_sound` | `[propext, Quot.sound]` | Whole-program `VReg -> Fin 32 PReg` semantic equivalence for any valid `AllocMap` |
| 9 | `lowerInsnPTX_sound` | `[propext, Quot.sound]` | Scratch-aware stepwise soundness of `Insn PReg -> List PTXInsn` on `q != %r31` |
| 10 | `compileToPTX_end_to_end_sound` | `[propext, Quot.sound]` | End-to-end `HoloProg VReg -> RegAlloc (<=31) -> sm_86 PTX` zero-spill soundness |
| 11 | `ptx_r31_scratch_clobber_rejected` | `[propext, Quot.sound]` | Rejects `v0 -> %r31` at `maxRegs=32/31` & `allocateZeroSpill 32`; proves `64` vs `16` clobber |
| 12 | `lowerInsnAVX512_lane_sound` | `[propext, Quot.sound]` | Per-lane soundness of `Insn PReg -> List AVX512Insn` across `Fin 16` |
| 13 | `compileToAVX512_end_to_end_sound` | `[propext, Quot.sound]` | End-to-end `HoloProg VReg -> RegAlloc -> 16-lane AVX-512` SIMD soundness |
| 14 | `foldedParityAlloc_valid` | `[propext]` | Kernel-checked zero-spill certificate (`maxRegs=8`) for `a16FoldedParityIR` |
| 15 | `syndromeAlloc_valid` | `[propext]` | Kernel-checked zero-spill certificate (`maxRegs=8`) for `a16SyndromeIR` |
| 16 | `secdedHealAlloc_valid` | `[propext]` | Kernel-checked zero-spill certificate (`maxRegs=12`) for `a16SecdedHealIR` |
| 17 | `a16FoldedParity_compiled_sound` | `[propext, Quot.sound]` | Compiled PTX & 16-lane AVX-512 match `((w>>1)^(w>>2)^(w>>3)) & 1` via `0x96` LUT |
| 18 | `popc32_parity_xor` | `[propext, Quot.sound]` | `(popc32 (x ^^^ y) &&& 1) = (popc32 x &&& 1) ^^^ (popc32 y &&& 1)` |
| 19 | `a16Syndrome_xor_linear` | `[propext, Quot.sound]` | `a16SyndromeSpec (x ^^^ y) = a16SyndromeSpec x ^^^ a16SyndromeSpec y` |
| 20 | `eval_a16SecdedHealIR_spec` | `[propext, Quot.sound]` | Exact closed-form evaluation of the 47-insn `a16SecdedHealIR` pipeline |
| 21 | `a16Syndrome_compiled_sound` | `[propext, Quot.sound]` | Compiled zero-spill PTX & AVX-512 `syndromePhys` match `razor_a16_secded_syndrome` |
| 22 | `a16_clean_codeword_exact` | `[propext, Quot.sound]` | `0` false alarms & exact codeword preservation on `encodeA16 msg` across all `lane : Fin 16` |
| 23 | `a16_sec_100pct_exact_recovery` | `[propext, Quot.sound]` | `100%` SEC exact recovery + `isSec=1, isDed=0` for all `msg`, `i : Fin 16`, `lane : Fin 16` |
| 24 | `a16_ded_100pct_flagged_zero_miscorrect` | `[propext, Quot.sound]` | `100%` DED flagging (`isDed=1, isSec=0`) + `0` miscorrections for all `i != j : Fin 16`, `lane : Fin 16` |

---

## 3. Hardware Emission Receipts (`sm_86` `ptxas -v` / `SASS` & Live `i9-11900H` `AVX-512`)

### 3.1 Offline `ptxas -arch=sm_86 -v` (`CUDA 13.4, V13.4.92`) & `cuobjdump -sass`
Emitted PTX module (`holoemit-dump ptx`: `208` lines, `4,463 B`, `SHA-256 = 725bbc64eff05e9d0baa4a028752c4d4d00211be92b1ba26dabbf8c13d9395fc`, including `.reg .b64 %rd<1>;`, `.reg .pred %p<1>;`, and `mov.u32 %rK, 0;` zero-initialization for all non-parameter general-purpose registers `%r0..%r30`):

| Emitted `sm_86` Kernel | `HoloIR` Insns | Cert `spillCount` | Cert `maxRegs` | `ptxas` Hardware Regs | Stack / Spill Stores / Spill Loads |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `holo_a16_folded_parity` | `6` | `0` | `8` | **`8`** | **`0 B` / `0 B` / `0 B`** (`0.626 ms`) |
| `holo_a16_syndrome` | `29` | `0` | `8` | **`8`** | **`0 B` / `0 B` / `0 B`** (`0.938 ms`) |
| `holo_a16_secded_heal` | `47` | `0` | `12` | **`10`** | **`0 B` / `0 B` / `0 B`** (`1.988 ms`) |

- **`cuobjdump -sass` Disassembly Verification:**
  - `LOP3.LUT`: **`21` whole-word `LOP3.LUT`** + **`9` uniform `ULOP3.LUT`** (`30` substring matches total).
  - `POPC`: **`6` whole-word `POPC`** + **`4` uniform `UPOPC`** (`10` substring matches total).
  - Spill memory ops: **`LDL = 0`, `STL = 0`** (`0` local-memory spill loads or stores in hardware `sm_86` SASS).

### 3.2 Live `AVX-512` (`F/BW/VL/VPOPCNTDQ`) Silicon Execution (`i9-11900H`)
Emitted C11 `<immintrin.h>` header (`holoemit-dump avx512`: `166` lines, `4,961 B`, `SHA-256 = 467303b92127b377a6a78739bef3c58d3c11d5ad455c679e402ff998163aad8c`):
- Compiled cleanly under `gcc -O3 -std=c11 -Wall -Wextra -Werror` (`0` warnings).
- Executed all three 16-lane `512`-bit `AVX-512` functions (`holo_a16_folded_parity_avx512`, `holo_a16_syndrome_avx512`, `holo_a16_secded_heal_avx512`) across all **`65,536` 16-bit inputs** (`4,096` `zmm` vectors):
  - **64-bit FNV-1a Silicon Digest:** **`0xefff5bc400f37d25`** == **`0xefff5bc400f37d25`** (`100.0%` bit-exact match against the pure-Python reference specification).

---

## 4. R4 / R5 Verification & Static Audit Receipts

1. **3-Mode Isolated `-I` Determinism (`verify_s126_holoemit.py` & `test_verify_s126_holoemit_r5.py`):**
   - `-I -B -W error`, `-I -B`, and `-I -O -B` produce bit-identical JSON (`SHA-256 = 70dd35ea3760de7a354c8acef16f87656c1eed007ec7ad7e8e1898bbfa6b8209`, `payload_sha256 = 27e85dce0fa45b0c1c18b1cfce304b961fa50d130f41db6514ba8580a348ecd2`) and `5/5 OK` R5 unit runs.
   - Exhaustively checks `2,048` codewords (`d_min = 4`), `32,768` 1-bit SEC states, `120` 2-bit DED basis masks + `720` sampled codeword pairs, `128` 32-bit LUT triples, static R13b + `W13-OBS-BVDECIDE` scans on all `8` `.lean` files, and 1-to-1 `Proofs.lean` <-> `AxiomAudit.lean` sync (`24/24`).
2. **Refusal-Site & Boolean-Operator Mutation Testing (`verify_s126_holoemit.py`):**
   - Refusal-site & boundary mutation (`--max-mutants 0 --add-cwd`, both default and explicit `require` guard mode): **`57 / 57 = 100.0%` killed (`survived = 0`, `null_mutant = passed`, `truncated = False`)**.
   - Whole-file AST boolean-operator (`and` <-> `or`) mutation: **`10 / 10 = 100.0%` killed (`survived = 0`)**.
3. **Standalone R13b Hardening Spec Note:**
   - Documented in `W13_OBS_BVDECIDE_R13B_NOTE.md` (`SHA-256 = a78dafde1768344746245268be182bbe77330eddadba0564a8eda3da80b513e6`).

---

## 5. Tracked File SHA-256 Manifest (`0` `.lake/` / `.olean` / Binary Residue)

| Relative Path | SHA-256 |
| :--- | :--- |
| `lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lean/lakefile.toml` | `7624cb2a0229f183358c29f02a76d7399b0d5dc7e7a37d1cc47b14eda8ac5ae3` |
| `lean/lake-manifest.json` | `662454306f66f62bcbe3688b57cb76aca9f665eb28b1732e9ecc3399ae3d97be` |
| `lean/HoloEmit.lean` | `149b5a96e37292e8032c0893dda82119f4aa04e67fee37c2bf97e7396eee35fb` |
| `lean/HoloEmit/IR.lean` | `156286eed1c4fa116a50df1b554bf1b29bef6416e119407df0435e4a8a90551c` |
| `lean/HoloEmit/RegAlloc.lean` | `ad37ad606e9a79e6305db9a24e8cc9a325a22c84157315efad10759693ab6569` |
| `lean/HoloEmit/EmitPTX.lean` | `37a4a23c4473f1675a3034419c8e1f7d837b461d9b72090f8725c0df402915c6` |
| `lean/HoloEmit/EmitAVX512.lean` | `bf825945b8bae7734806dcce902b1c9ec09d6d83bdbd701dc0efecbaccab527c` |
| `lean/HoloEmit/Proofs.lean` | `bfb2969110055edd0bfe334fc14344f7fd1e057c8e2e44c535059957d7b5e091` |
| `lean/AxiomAudit.lean` | `794743f88bab5d6bd7aadb9c8df3f17663e3726400a0f12d6668e24b35078ce0` |
| `lean/HoloEmitDump.lean` | `356dba3ec3303fe8bb0859302152c6672559de9c52f4d9e921db2b78042db703` |
| `verify_s126_holoemit.py` | `c4de241a1c555cfb059b4d7371b828b5aeb7d1631826933ceeb7b7b75f746252` |
| `test_verify_s126_holoemit_r5.py` | `d86cbf086be60f17ab062096fd5c4294e571d5c46ee59be2c5719ad6c3e9617f` |
| `test_s126_live_toolchain_silicon.py` | `eeedddec0514c9d2209a3ac4d280b0f984e0d58504a6145157f1f767c60be0fd` |
| `W13_OBS_BVDECIDE_R13B_NOTE.md` | `a78dafde1768344746245268be182bbe77330eddadba0564a8eda3da80b513e6` |
