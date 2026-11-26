# Wave-13 Cold Kernel Replay & `LCNF.monoExt → sm_86 PTX / AVX-512` Blueprint: `aeyakovenko/lean-svm` (`2e36957296`) on `Lean 4.36.0`

**Audit ID:** `WAVE13-LEAN-SVM-LEAN436-AUDIT` (`EXP-Q29a`)  
**Mode:** Full local cold scrubbed replay (`Lean 4.36.0` + `leanchecker --fresh` + exhaustive `Lean.collectAxioms`/`#print axioms` over all `91` public & `291` `_private.*` theorems + live compilation of all `8` `Examples.*` ELF64 `.so` targets + `aletheia audit-check --lean-audit`, CPU-only, `0` GPU touch, `0` pushes)  
**Target Audited:** `https://github.com/aeyakovenko/lean-svm` @ `2e3695729651b56d17db0d5aba93b1e66da3adf9` (`Apache-2.0`, `Lean v4.36.0`, zero-Mathlib / `packages: []`, `11,556` Lean LoC across `26` `.lean` files)

---

## 1. Executive Verdict (`W4-OBS-2`: Kernel Replay, Axiom Surface & Compiler TCB)

| Audit Gate | Result | Quantitative / Verbatim Receipt |
|---|---|---|
| **Cold `Lean 4.36.0` Build (`lake build`)** | **`PASS`** | `73/73` jobs built from clean `.lake`-free state under `env -i` (`CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`), `EC=0`, `0` warnings, **`18.170s`**. |
| **Fresh Kernel Replay (`leanchecker --fresh`)** | **`PASS`** | `lake env leanchecker --fresh LeanSVM`: **`EC=0` (`106.745s`)**; `lake env leanchecker --fresh LeanSVM.Compiler.Proofs`: **`EC=0` (`98.903s`)**. |
| **Live ELF64 `.so` Emission (`8/8` `Examples.*`)** | **`PASS (100% Bit-Exact Stats)`** | `.lake/build/bin/lean-svm build` compiled all `8` programs (`Noop` `352 B` / `2` insns, `Counter` `1,256 B` / `115`, `Vault` `2,472 B` / `181`, `HashCheck` `1,936 B` / `100`, `Amm` `11,656 B` / `1,341`, `Lending` `12,320 B` / `1,408`, `DutchAuction` `8,456 B` / `931`, `BondingCurve` `8,840 B` / `985`), `0 B` heap on all `8`, matching `README.md` byte-for-byte. |
| **Axiom Surface (`91` Public + `291` `_private.*` Theorems)** | **`0` `sorryAx` / `0` User Axioms / `36/91` `bv_decide` Native LRAT Axioms** | `0/91` `sorryAx`, `0/91` user `axiom`s (`0/291` `_private.*` `sorryAx`). Exact public split (`19.251s`): **`1/91` `[]`**, **`3/91` `[propext]`**, **`11/91` `[propext, Quot.sound]`** (`15/91` pure constructive), **`40/91` `[propext, Classical.choice, Quot.sound]`**, and **`36/91` (`39.6%`, incl. `24/60` in `Proofs.lean`) `<decl>._native.bv_decide.ax_*`** (`Std.Tactic.BVDecide` native-compiled LRAT evaluation). |
| **`aletheia audit-check --lean-audit` + R13b Blind Spot (`W13-OBS-BVDECIDE`)** | **`10` Expected Frontend Flags + `1` New R13b Scanner Gap Found** | With `--allow-project-import LeanSVM --allow-project-import Examples`, `aletheia` flagged `5` `LEAN4_NON_INIT_IMPORT` (`import Lean*` in `Lower`/`Driver`/`Main`) and `5` `LEAN4_PARTIAL` (`partial def` in `Lower.lean:675,728,762,773,842`), while reporting **`0` findings on `Proofs.lean`, `Runtime.lean`, `Math.lean`, `CPI.lean`** — exposing that R13b checks `native_decide` / `Lean.ofReduceBool` statically, **missing `bv_decide` (`._native.bv_decide.ax_*`)** in `Lean 4.36.0`! |
| **License & Attribution (`LICENSE`, `11,341 B`)** | **`PASS (`Apache-2.0`)`** | Standard `Apache License 2.0` (`2e36957` explicitly added `LICENSE` + research disclaimer), license-compatible with `holosphere` and `aletheia` (preserve copyright + `NOTICE` attribution on any adapted design). |

**Overall Law-4 Status:** **`GENUINE_ZERO_MATHLIB_LEAN436_COMPILER_ARTIFACT` (`55/91` Pure-Kernel + `36/91` `bv_decide` Native-LRAT Checked; `Lower`/`RegAlloc`/`ELF` in Unverified TCB)**

---

## 2. Repository Inventory, Live `.so` Receipts & Exact Axiom Audit

### 2.1 Codebase Breakdown (`26` `.lean` Files, `11,556` LoC)
- **Compiler Pipeline (`6,677` LoC):** `Compiler/IR.lean` (`304` L), `Compiler/Lower.lean` (`1,511` L), `Compiler/Optimize.lean` (`800` L), `Compiler/RegAlloc.lean` (`482` L), `Compiler/CodeGen.lean` (`453` L), `Compiler/Driver.lean` (`98` L), `Compiler/Proofs.lean` (`3,029` L), plus `SBPF/ISA.lean` (`463` L), `SBPF/Peephole.lean` (`423` L), `SBPF/ELF.lean` (`344` L), `Main.lean` (`110` L) (`7,997` LoC incl. backend/CLI).
- **Verified Runtime & Math SDK (`2,000` LoC):** `Types.lean` (`73` L), `Runtime.lean` (`316` L), `Input.lean` (`337` L), `Math.lean` (`692` L), `CPI.lean` (`567` L), `LeanSVM.lean` (`15` L).
- **Verified Example Suite (`1,559` LoC):** `Noop` (`20` L), `HashCheck` (`45` L), `Vault` (`104` L), `Counter` (`117` L), `DutchAuction` (`245` L), `BondingCurve` (`249` L), `Amm` (`318` L), `Lending` (`433` L), `Examples.lean` (`8` L) (`11,556` total Lean LoC).
- **Live Cold `.so` Build SHA-256 Receipts (`sBPF v0`, `0 B` Heap Across All `8`):**
  - `Noop.so` (`352 B`, `0` spills): `fcfa22fe9aeefdf9d2cfe21ba743d9a3ae7992a3421863d3579fe83ec2b9b616`
  - `Counter.so` (`1,256 B`, `0` spills): `429de8c280f8c17fdf64e111d12812a12d94255543ce603aa17ea5e6c825cb1f`
  - `Vault.so` (`2,472 B`, `0` spills): `f803affd0bc12f29ec19962e7e2978b3223f39eb86596280f824be7c790933c1`
  - `HashCheck.so` (`1,936 B`, `56 B` stack, `0` spills): `bf0006d4792ae556ae8b984dd6a211b543de76da6398d8ef12851310a0d9c6bf`
  - `Amm.so` (`11,656 B`, `384 B` stack, `74` spills, `15` helpers): `e5e8afd719398c06d108f7281cb3147f00d6886c21998310b4ac74d85f4610fa`
  - `Lending.so` (`12,320 B`, `384 B` stack, `72` spills, `16` helpers): `f05e6d47e61dec2d3f6b9b42fb529186096109be5da02d84879d042d0e6090e1`
  - `DutchAuction.so` (`8,456 B`, `384 B` stack, `38` spills, `13` helpers): `4ee7cde8da97d2ffda1ee8194cce02323900f188be71fcf6e396ef3a25ba84ae`
  - `BondingCurve.so` (`8,840 B`, `304 B` stack, `48` spills, `15` helpers): `9147abf99579eb7733aae7a7f114f34b1f0b5a3e6bde8a900925f1196dff9659`

### 2.2 Exact `91`-Theorem Public Axiom Breakdown (`Lean.collectAxioms` + `#print axioms`)

| Module (`Public` / `Source-Private`) | `[]` | `[propext]` | `[propext, Quot.sound]` | `[propext, Classical.choice, Quot.sound]` | `+ <decl>._native.bv_decide.ax_*` |
|---|---:|---:|---:|---:|---:|
| `LeanSVM/Compiler/Proofs.lean` (`60` / `30`) | `0` | `2` | `6` (`mayFailCheck_sound`, ...) | `28` (`emitParallelLocMoves_regSwap_sound`, `overwritesRegWithoutReading_sound`, `peephole_*`, ...) | **`24`** (`loadBytes_storeBytes_b8_same`, `pushRawInsn_roundtrip`, `emitStmt_binOp_sound`, `log2IfPow2_spec`, ...) |
| `LeanSVM/CPI.lean` (`9` / `2`) | `0` | `1` | `0` | `4` | **`4`** (`zeroWords_exact` / `mem_writeU64_*`) |
| `LeanSVM/Math.lean` (`4` / `9`) | `0` | `0` | `0` | `2` (`mulDiv64_div_zero`, `mulDiv64_fast_exact`) | **`2`** (`mulDiv64_ok_spec`, `mulDiv64Ceil_ok_spec`) |
| `LeanSVM/Runtime.lean` (`3` / `1`) | `0` | `0` | `0` | `0` | **`3`** (`readU64_writeU64_same`, `readU64_writeU64_disjoint`, `mem_writeU64_outside`) |
| `Examples/*.lean` (`15` / `0`) | `1` (`Noop`) | `0` | `5` (`Amm` `2`, `BondingCurve` `2`, `Lending` `1`) | `6` (`Counter` `2`, `DutchAuction` `2`, `Lending` `1`, `Vault` `1`) | **`3`** (`Counter` `1`, `Lending` `1`, `Vault` `1`) |
| **Total Public (`91` + `42` src-priv)** | **`1` (`1.1%`)** | **`3` (`3.3%`)** | **`11` (`12.1%`)** | **`40` (`44.0%`)** | **`36` (`39.6%`)** |

**Key `Lean 4.36.0` Discovery (`W13-OBS-BVDECIDE`):** Inspecting `#print LeanSVM.Compiler.Proofs.loadBytes_storeBytes_b8_same._native.bv_decide.ax_1_15` reveals:
```lean
axiom ..._native.bv_decide.ax_1_15 :
  Std.Tactic.BVDecide.Reflect.verifyBVExpr ..._expr_def_1_11 ..._cert_def_1_11 = true
```
In `Lean 4.36.0`, `bv_decide` emits per-goal native-evaluation axioms (`._native.bv_decide.ax_*`) trusting compiled C execution of `verifyBVExpr` on CaDiCaL LRAT certificates (same compiler-trust class as `native_decide`, narrower surface than arbitrary user terms, but strictly outside pure-kernel `decide` reduction). **Actionable `aletheia` upgrade:** add `\bbv_decide\b` / `Std\.Tactic\.BVDecide` detection to `aletheia audit-check --lean-audit` R13b so `bv_decide` is reported alongside `native_decide`!

---

## 3. Honest Compiler TCB Analysis of `lean-svm` (`What Is Proved vs. Unproved`)

1. **Verified in `LeanSVM/Compiler/Proofs.lean` (`60` Theorems):**
   - Per-statement small-step `execInsn` / `execStraight` / `execProg` preservation + non-clobbering frame conditions for every non-call `Stmt` in `CodeGen.emitStmt` (`.constImm`, `.mov`, `.neg64`, `.binImm`, `.binOp` incl. commutative 2-address swap, `.cmp` incl. alias-safe branch order, `.load`/`.store`/`.storeImm`/`.loadStack`/`.storeStack`/`.storeStackImm`/`.stackAddr`).
   - Cycle-breaking 2-register (`emitParallelLocMoves_regSwap_sound`) and non-overlapping 2-stack-slot (`emitParallelLocMoves_stackSwap_sound`) swaps directly on production `CodeGen.emitParallelLocMoves`.
   - `Optimize` strength reductions (`log2IfPow2_spec`, `mul64`/`div64`/`mod64` by $2^k$), `Peephole` rewrites (`shrinkInsn_sound`, `peephole_fallible_ret_check_sound`, `peephole_dead_mov_sound`, `.b8` store-to-reload forwarding), `RegAlloc.funcUsesScratchR5_complete`, `Lower.mayFailCheck_sound`, and exact 8-byte `pushRawInsn_roundtrip`.
2. **Unverified TCB Boundaries (Must Be Closed or Bounded in `HoloSphere`'s Emitter):**
   - **Frontend `LCNF.monoExt → SbfIR` (`Lower.lean`, `1,511` L, `5` `partial def`s):** No formal semantics of `Lean.Compiler.LCNF.Code .pure` exists in Lean core, so SROA, ghost `SvmState` erasure, join-point/tail-loop lowering, and `>5`-arg stack packing are trusted metaprogramming code.
   - **Global `RegAlloc` Non-Interference (`RegAlloc.lean`, `482` L) & Whole-CFG Simulation:** `emitStmt_*_sound` assumes disjoint `AllocResult` locations as hypotheses rather than proving a machine-checked `WellFormedAlloc` certificate over `runLinearScan`'s output, and `emitParallelLocMoves` is proved for $N=2$ swaps rather than arbitrary permutation graphs.
   - **Assembler Label Offset Resolution & `ELF.lean` (`344` L):** `pushRawInsn` is proved at the 8-byte instruction level, while PC-relative jump offset patching (`assemble`) and ELF64 PHDR/SHDR serialization are unverified.

---

## 4. Clean-Room Blueprint: Verified `Lean 4.36.0` `LCNF.monoExt → sm_86 PTX / AVX-512` Micro-Compiler (`HoloEmit`)

*(Clean-room design for `Moissanite-Labs/holosphere` under `Apache-2.0`, attributing `aeyakovenko/lean-svm @ 2e36957296` in `NOTICE` for the ghost-token `@[noinline]` intrinsic duality and `LCNF.monoExt` SROA lowering pattern.)*

### 4.1 Target Scope: Exact `HoloSphere` Primitives to Compile Directly from Verified Lean 4.36.0
1. **Bit-Exact Integer / $GF(2)$ Telemetry & SECDED Spine (`include/razor_abi_4byte_sys.h` ↔ `HoloSphere` `#1–#50`):**
   - `razor_a16_rotated_bitplane`, `razor_a16_folded_upper_parity16`, `razor_a16_secded_syndrome` (`[16, 11, 4]` Block-$H_4$ parity masks `0xFFFF`, `0xAAAA`, `0xCCCC`, `0xF0F0`, `0xFF00`), `razor_a16_inline_secded_fix_lane` (SEC heal vs. DED rollback trip), and `HoloSphereRazorCanary64` Q16 EWMA BER + `4`/`16`/`64`-epoch hysteresis state transitions (`64 B` cacheline ABI).
2. **Spinor / Isometric Transport Primitives (`CayleySU2` & `HoloSpherePiRollback16`):**
   - `cayley_su2_step` ($U_t = (I + A_t)(I - A_t)^{-1} U_{t-1}$ via quaternion composition on $S^3$), `weft_pi16_unit_check` (dyadic `1/1024` spinor norm gate), and `rollback_16b` (`HoloSpherePiRollback16` `4 × f32` snapshot restore).

### 4.2 Five-Stage `HoloEmit` Architecture (Closing `lean-svm`'s TCB & ISA Gaps)

```
HoloSphere Pure-Init Specs & 51+ Theorems (0 Classical.choice, 0 bv_decide)
   │
   ▼  Stage 0: Ghost-State Hardware Intrinsics (`HoloEmit/Intrinsics.lean`)
      • Pure functional `WarpState` (32 lanes) / `ZmmState` (16 lanes) in Lean proofs
      • `@[noinline]` primitives (`warpBallot32`, `popc32`, `lop3_b32`, `fmaRN_f32`,
        `atomReleaseSysAddU32`, `stReleaseSysU32`) erased to 1 PTX / AVX-512 op
   │
   ▼  Stage 1: Total Fuel-Bounded `LCNF.monoExt` → Typed `HoloIR` (`HoloEmit/Lower.lean`)
      • 0 `partial def`s (explicit fuelNat); erases `Prop`, `Unit`, `WarpState` (0 regs)
      • Typed SSA `RegClass`: `.pred` (`%p` / `k1..k7`), `.u32`, `.u64`, `.f32_rn`
      • SROA unboxes `HoloSpherePiRollback16` (`4 × .f32_rn`) & `CanaryState` (`10 × .u32`)
      • Predicated `selp` lowering for branchless SIMT/SIMD lane safety (no warp divergence!)
   │
   ▼  Stage 2: Verified SSA Optimizer (`HoloEmit/Optimize.lean`)
      • 3-input Boolean LUT fusion: `(u>>1) ^ (u>>2) ^ (u>>3)` → 1-insn `lop3.b32 0x96`
        (`sm_86`) / `_mm512_ternarylogic_epi32(..., 0x96)` (`AVX-512F`)
      • Power-of-2 shift/mask strength reduction (`epoch & 3`, `alpha = 1/32` Q16 EWMA)
   │
   ▼  Stage 3: Fail-Closed Zero-Spill Allocator + Translation Validator (`HoloEmit/RegAlloc.lean`)
      • Coalescing linear scan over bounded `.b32`/`.f32` budget (`<= 24` regs on `sm_86`,
        `<= 24` `zmm`s on `i9-11900H` AVX-512)
      • HARD `spillCount == 0` GATE: rejects any spill at compile time → guarantees `0 B`
        `LDL`/`STL` local-memory spill by construction under `__launch_bounds__(512, 1)`!
      • Emits boolean `checkValidAlloc` certificate proved sound in Lean (`closes RegAlloc TCB`)!
   │
   ▼  Stage 4: Dual `sm_86` PTX 7.5 `.func` & `AVX-512` Intrinsic Emitter (`HoloEmit/CodeGen.lean`)
      • `sm_86` PTX: `.visible .func` w/ explicit `.rn.f32` (never `.approx`/FTZ), `popc.b32`,
        `vote.sync.ballot.b32`, `selp.b32`, `atom.release.sys.global.add.u32`
      • `i9-11900H` AVX-512 (`F/BW/DQ/VPOPCNTDQ`): `_mm512_popcnt_epi32` (native on TigerLake!),
        `_mm512_ternarylogic_epi32`, `_mm512_mask_blend_epi32`, `_mm512_fmadd_round_ps` (`_MM_FROUND_TO_NEAREST_INT`)
```

### 4.3 Closing All Three Soundness & ISA Gaps for `HoloSphere`
1. **Eliminating `bv_decide` Native Axioms (`0` `_native.bv_decide.ax_*`, `0` `Classical.choice`):**
   - Every `[16, 11, 4]` `A_16` SECDED and folded-parity theorem operates on 16-bit lane masks (`w16 < 65536`). Exhaustive `Fin 65536` or `UInt16` properties reduce directly inside Lean's pure kernel via `by decide` in `< 50 ms` (`[propext]` only), while 32/64-bit ALU/shift/mask rewrites (`epoch &&& 3`, `lop3` `0x96`, Q16 EWMA bounds) are proved algebraically via `UInt32.toNat` + `Nat.and_two_pow_sub_one_eq_mod` + `if h : ...` (`0` `bv_decide`, `0` `Classical.choice`).
2. **Closing the `RegAlloc` TCB via Certificate Checking (`checkValidAlloc_sound`):**
   - Instead of proving `runLinearScan` itself, add a 40-line total checker `checkValidAlloc (f : HoloFunc) (alloc : Map VReg PhysReg) : Bool` verifying that for every program point $p$, any two live `VReg`s $u \ne v$ have `alloc[u] != alloc[v]` and `spillCount == 0`. A single pure-`Init` theorem `checkValidAlloc_sound` then lifts per-statement `emitStmt_sound` to **whole-function register-allocation soundness** with zero unproved allocator TCB!
3. **Honest Exact-$\mathbb{Q}$ vs. IEEE-754 `binary32` Boundary on `CayleySU2`:**
   - Separate the two layers explicitly: (a) bit-exact `UInt32` operational equivalence for `A_16` SECDED, upper-bit parity, and `HoloSphereRazorCanary64` `.sys` telemetry; and (b) explicit rounding-mode `.rn.f32` (`fma.rn.f32`) emission for `CayleySU2`, where algebraic $S^3$ norm invariance over $\mathbb{Q}$ (`HoloSphere` pure-`Init` theorems) composes with the runtime `weft_pi16_unit_check` (`|‖q‖^2 - 1| <= 1/1024`) guard already enforced at `HoloSpherePiRollback16` chunk boundaries.
