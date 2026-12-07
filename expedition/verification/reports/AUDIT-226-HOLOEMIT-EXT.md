# AUDIT-226-HOLOEMIT-EXT — Cross-Architecture Formal & Silicon Audit (`Track S126: HoloEmit`)

- **Target Track:** `track-s126-holoemit-lean436-ptx-avx512/` (`16` files, pure `Lean 4.36.0` `Init` + offline CUDA SM_86 PTX + live AVX-512 + Python R5 verifier)
- **Timestamp (UTC):** `2026-11-26T09:57:30Z`
- **Verdict:** **`NEEDS_FIX`** (Unanimous `NEEDS_FIX` across independent static and full toolchain audits — live Lean miscompilation repro on general certified PTX API, while all `3` shipped SECDED kernels and silicon digests reproduce 100%)
- **External Review Provenance (`SOP-11` zero-model/harness-pollution prompts, read-only):**
  1. **Qwen Code CLI (`qwen 0.28.4`, `-m qwen4-max` static audit):** Session `dd397b1e-10c8-442f-b77c-1946909bfd8a` (`17,756 B` report extracted cleanly) -> **`NEEDS_FIX`**
  2. **Claude Code CLI (`claude 2.1.332` full live `Lean 4.36.0` + `ptxas` + `AVX-512` + `mutate` + `audit-check`):** Session `8af93480-927d-4ce2-ac82-f6af67fa0485` (`7,183 B`) -> **`NEEDS_FIX`**

---

## 1. Executive Verdict & Blocking Findings (`B1`–`B2`)

Every deliverable and shipped receipt for the **three shipped kernels** (`a16FoldedParity`, `a16Syndrome`, `a16SecdedHeal`, capped at `maxRegs = 8 / 8 / 12` using `%r0..%r5`) **PASSES** cleanly under cold `env -i` `Lean 4.36.0` (`24/24` jobs, `0` warnings), `leanchecker --fresh HoloEmit` (`EC=0`), live `AxiomAudit.lean` (`4/23 [propext]`, `19/23 [propext, Quot.sound]`, `0` `Classical.choice` / `sorryAx` / `bv_decide` / `Lean.ofReduceBool`), offline `ptxas -arch=sm_86` (`8 / 8 / 10` regs, `0 B` spill/stack, `LDL=0`, `STL=0`), live 65,536-word `AVX-512` silicon parity (`0/65,536` mismatches, `-Wall -Wextra -Werror` `0` warnings, FNV `0xefff5bc400f37d25`), 3-mode `-I` Python verification (`5/5` R5 ×3), `57/57 = 100.0%` mutation kills, and `audit-check PASS`.

However, **two latent soundness/TCB defects** exist between the formal symbolic `PTXState` semantics and the untrusted PTX text renderer (`formatPTXInsn` / `renderPTXFunction`) for general programs accepted by the public certified API (`checkValidAlloc` = `true`), alongside concrete documentation fidelity mismatches (`F1`–`F2`).

### Blocker `B1` — Unmodeled `%r31` Scratch Clobber Causes Certified PTX Miscompilation (`lean/HoloEmit/EmitPTX.lean:95` vs `:47`, `IR.lean:16`, `RegAlloc.lean:175, 191-192`) — **REPRODUCED LIVE**
- **Mechanism:** `PReg := Fin 32` allows physical register `%r31` (`p.val = 31` passes `checkBudget` at `maxRegs = 32`), and symbolic `execPTXInsn .shlB32Reg` (`EmitPTX.lean:47`) models **no** scratch write to `%r31`. Yet concrete `formatPTXInsn` (`EmitPTX.lean:95`) hardcodes `and.b32 %r31, {r}, 31; shl.b32 {d}, {l}, %r31`.
- **Live Proof (`Lean 4.36.0` counterexample):** For `params = [0, 1]`, `body = [shlReg 2 0 1]`, `v0 ↦ %r31, v1 ↦ %r1, v2 ↦ %r2`, `maxRegs = 32`, `decide` proves `checkValidAlloc = true` and both symbolic evaluators (`evalProg` and `evalPTXProg`) return **`16`**. The emitted PTX renders `ld.param.u32 %r31,[param_0]; and.b32 %r31,%r1,31; shl.b32 %r2,%r31,%r31`, which clobbers `%r31` and computes **`64`**.
- **Scope:** Shipped kernels (`maxRegs <= 12`, using `%r0..%r5`) are unaffected.
- **Required Fix:** Restrict `checkBudget` / `checkValidAlloc` to `p.val < 31` whenever `.shlReg` appears (or cap `maxRegs <= 31` / reserve `%r31` as scratch), or explicitly model `%r31` clobbering in `execPTXInsn` + non-interference checks.

### `B2` / High Advisory — Missing PTX Non-Parameter Register Zero-Initialization (`lean/HoloEmit/EmitPTX.lean:79, 114-130`, `IR.lean:148-151`, `RegAlloc.lean:272-284`)
- **Mechanism:** Symbolic `bindParams` initializes all registers to `0`, and `allocDeadDefaults` maps read-before-write virtual registers to `%r0`. Whereas AVX-512 explicitly zeroes `z0..z{min maxRegs 32 - 1}` with `_mm512_setzero_si512()` (`EmitAVX512.lean:132-134`), `renderPTXFunction` (`EmitPTX.lean:114-130`) emits only `ld.param` loads for parameters and does **not** zero-initialize non-parameter registers. For `params=[]`, `retReg=5`, `5 ↦ %r0`, `checkValidAlloc = true` and `evalProg = 0`, whereas emitted PTX reads uninitialized `%r0` directly into `st.global.u32 [%rd0], %r0`. *(Shipped kernels are live-in complete `liveEntry = params`, hence unaffected.)*

---

## 2. Statement-Fidelity & Non-Blocking Advisories (`F1`–`A4`)

- **`F1` (`W13_OBS_BVDECIDE_R13B_NOTE.md:70` Contradicts Live `#print axioms`):** `W13_OBS_BVDECIDE_R13B_NOTE.md:70` states per-bit `lop3` proofs are "`[propext]` only", whereas live `AxiomAudit.lean` and `REPORT_S126_HOLOEMIT.md:36` show `[propext, Quot.sound]` (`19/23`, with only the `4` allocator/certificate theorems `checkValidAlloc_zero_spill`, `foldedParityAlloc_valid`, `syndromeAlloc_valid`, `secdedHealAlloc_valid` at `[propext]` only).
- **`F2` (`REPORT_S126_HOLOEMIT.md:17` Attribution):** Credits `checkValidAlloc_sound` with `maxRegs <= 32`, which is actually proved in `checkValidAlloc_zero_spill` (`Proofs.lean:445-451`).
- **`A1` (Unverified Text Layer & Unused PTX Declarations):** `formatPTXInsn` / `renderPTXFunction`, `formatAVX512Insn` / `renderAVX512Function`, and `HoloEmitDump.lean` are unverified TCB boundaries; PTX unconditionally declares `.reg .b32 %r<32>`, unused `%rd1`/`%p1`, and docstring `:5` mentions `.visible .func` while emitting `.visible .entry`.
- **`A2` (`test_s126_live_toolchain_silicon.py:102, 117` & SASS Count Word-Boundary Nuance):** `ptxas`/`cuobjdump` checks are guarded by `if Path(...).is_file()` (would silently skip if absent), neither `ptxas` `8/8/10` reg counts nor `LOP3.LUT=30` are asserted by tests, and `LOP3.LUT=30` / `POPC=10` (`REPORT:82`) are substring counts including `ULOP3.LUT` / `UPOPC` (`21` and `6` as whole words).
- **`A3` (Minor Target Scope & External Citation Notes):** `a16_clean_codeword_exact` (`Proofs.lean:965-968`) AVX-512 clause covers lane 0 with broadcast input (`SEC`/`DED` cover all 16 lanes); `EmitAVX512.lean:115` `(int)Nu` relies on C11 implementation-defined conversion for values `>= 2^31` (max shipped constant is `65535u`); `include/razor_abi_4byte_sys.h` resides outside the standalone track (`IR.lean:165` cites `:185-192` vs `REPORT:23` `:177-212`).

---

## 3. Cold `Lean 4.36.0`, Silicon, 3-Mode `-I`, Mutation & `audit-check` Matrix (`16/16 PRE == POST`)

| Gate / Check | Observed Output | Result |
|---|---|---|
| Snapshot Integrity | `16` files `PRE == POST` (`caa2e2cf...9fda`), `DIRTY=0`, `.lake=0`, `.olean=0`, `PYC=0`, `ELF=0` | **PASS** |
| Cold `Lean 4.36.0` (`env -i`) | `lake-manifest.json` == `{"packages": []}`, zero Mathlib/`Std`/`BVDecide`; `lake build` (`24/24` jobs, `0` warnings) | **PASS** |
| Kernel Replay | `lake env leanchecker --fresh HoloEmit` (`EC=0`) | **PASS** |
| Axiom Audit (`AxiomAudit.lean`) | `23/23` theorems: `4/23 [propext]`, `19/23 [propext, Quot.sound]`, `0` `Classical.choice` / `_native.bv_decide.ax_*` / `Lean.ofReduceBool` / `sorryAx` / `partial` | **PASS** |
| Offline CUDA SM_86 (`nvcc 13.4.92`) | PTX (`2,780 B`, `118` lines, `SHA-256 = cfb5150a722deed8...ed330f`): `ptxas -arch=sm_86 -v` **`8 / 8 / 10` regs**, **`0 B` stack/spills**; `cuobjdump -sass` `LDL=0`, `STL=0` (`LOP3.LUT`=30 substr / 21 word, `POPC`=10 substr / 6 word) | **PASS** |
| Live `AVX-512` Silicon (`i9-11900H`) | Header (`4,961 B`, `166` lines, `SHA-256 = 467303b92127b377...3aad8c`): `gcc 16.2.1 -O3 -march=native -std=c11 -Wall -Wextra -Werror` (`0` warnings), **`65,536/65,536` words exact** (`FNV = 0xefff5bc400f37d25`) | **PASS** |
| 3-Mode Isolated `-I` Suite | `verify_s126_holoemit.py --json` (`41f35aad...` / `payload_sha256 = b28a768a5370af0a...`) & `test_verify_s126_holoemit_r5.py` (`5/5 OK, 0 skipped` ×3); `test_s126_live_toolchain_silicon.py` (`1/1 OK, 104.6s`) | **PASS** |
| Mutation (`verify_s126_holoemit.py`) | **`57/57 = 100.0%`** killed (`0` survived, `null_mutant: passed`, `truncated: false`) | **PASS** |
| Static/Lean Audit (`aletheia`) | `audit-check . --lean-audit --allow-project-import HoloEmit --strict-ancestors --safety-scan --strict-unseeded` | **PASS** (`0` findings/leaks/bare asserts) |
