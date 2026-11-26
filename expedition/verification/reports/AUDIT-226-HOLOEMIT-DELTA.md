# Cross-Architecture External Audit Report — `AUDIT-226-HOLOEMIT-DELTA` (`Track S126: HoloEmit`, `Lean 4.36.0` / `sm_86` PTX / `AVX-512`)

- **Audit ID / Queue Item:** `AUDIT-226-HOLOEMIT-DELTA` (`#3590` / `#3593` / `#3653`)
- **Target:** `track-s126-holoemit-lean436-ptx-avx512/` (`16` files, `8` pure-`Init` `Lean 4.36.0` files = `2,260` LoC, `24/24` public theorems, `0` `.lake`/`__pycache__` residue)
- **Timestamp (UTC):** `2026-11-26T11:20:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `vibe 3.1.4` (`--model mistral-large-4-0 --thinking medium`, resumed zero-tool session `fa61dfad-e58b-b8b0-fa99-6dbbae6be8ab`) -> **`PASS`** (`0` blockers, `3` non-blocking advisories)
  2. `vibe 3.1.4` (`--model zai-glm-5-3-flash`, resumed zero-tool session `e4a62253-ecbf-1828-886b-f4954dc401c1`) -> **`PASS`** (`0` blockers, `6` non-blocking advisories)
  3. `opencode` (`--auto --archived --standalone -m opencode-go/gpt-6-luna`) -> confirmed `%r31` scratch closure, `renderPTXFunction` zero-init, `AxiomAudit.lean` `24/24`, `a16_clean_codeword_exact` 16-lane quantification, fail-closed silicon guards; flagged missing separate `\bUPOPC\b`/`\bULOP3\.LUT\b` substring assertions as test gap (triangulated cleanly with `ml4` + `glm53flash` as non-blocking subset advisory `A1`)
  4. **Direct Router Execution Verification:** Independently executed `test_s126_live_toolchain_silicon.py` (`1/1 OK`, `92.048s`, `RESIDUE_CHECK: 0`), `3`-mode `-I` parity (`verify_s126_holoemit.py --json` & `test_verify_s126_holoemit_r5.py`), `aletheia mutate` (`56/56 = 100.0%`), `BOOLOP = 10`, `aletheia audit-check --lean-audit --allow-project-import HoloEmit --strict-ancestors --strict-unseeded PASS`, and verified all `16` file SHA-256 digests (`0` residue).

---

## 1. Overall Verdict: **PASS** (`0` Blockers; `B1`, `B2`, `F1`, `F2`, `A1`–`A3` Verified Closed; Ready for `SOP-14` Public Release)

1. **`B1` (`%r31` Scratch Reservation & Semantics) — CLOSED & PROVEN:**
   - `ptxScratchReg := ⟨31, by decide⟩` (`IR.lean:20`), `checkBudget` checks `Nat.blt p.val maxRegs && Nat.blt p.val 31` per allocation pair (`RegAlloc.lean:176-178`), `checkValidAlloc` checks `Nat.ble m.maxRegs 31` (`:189-198`), and `allPRegs31` excludes `31` (`:202-210`).
   - `checkBudget_lookup_ne_scratch` and `applyAllocInsns_noScratch` guarantee `defReg ≠ ptxScratchReg` and `∀ u ∈ usedRegs, u ≠ ptxScratchReg`, while `execPTXInsn (.shlB32Reg dst l r)` explicitly models `%r31` write-before-read (`EmitPTX.lean:49-51`, matching `and.b32 %r31, r, 31; shl.b32 d, l, %r31;` at `:99`), closing `lowerInsnPTX_sound` (`Proofs.lean:612-680`) and `compileToPTX_end_to_end_sound` (`:698-724`).
   - Regression theorem `ptx_r31_scratch_clobber_rejected` (`Proofs.lean:730-745`, proved via kernel `decide`) rejects `v0 ↦ %r31` under `maxRegs = 32` & `31` + `allocateZeroSpill 32`, and exhibits `evalPTXProg unverifiedPhys [1, 4] = 64`.
2. **`B2` (`renderPTXFunction` Zero-Init & Declarations) — CLOSED:**
   - `renderPTXFunction` (`EmitPTX.lean:118-137`) emits `mov.u32 %rK, 0;` for every non-parameter register in `0..30` before `ld.param.u32`, tightens declarations to `.reg .b64 %rd<1>;` & `.reg .pred %p<1>;`, matches `bindParams` & `EmitAVX512` across certified allocations (`checkParamInjective`), and keeps `Explicit Text-Rendering TCB Boundary` explicitly documented in `REPORT_S126_HOLOEMIT.md:22`.
3. **`F1`, `F2`, `A1`–`A3` — CLOSED:**
   - `a16_clean_codeword_exact` (`Proofs.lean:1178-1182`) universally quantifies `∀ (zIn : Vec16U32) (lane : Fin 16)`.
   - `test_s126_live_toolchain_silicon.py:126-129` hard-fails cleanly (`assertTrue(...is_file())`, zero silent skips), tests `B2Check.lean` (`mov.u32 %r0, 0;`), asserts `{8, 8, 10}` regs and `6× 0 B` spills, `21` whole-word & `30` substring `LOP3.LUT`, `6` whole-word `POPC`, `0` `LDL`/`STL`, and executes all `65,536` `AVX-512` inputs cleanly (`1/1 OK`, `92.048s`).

### Non-Blocking Advisories (`A1`–`A4`)

- **`A1` (`test_s126_live_toolchain_silicon.py:168-172`):** Report `REPORT_S126_HOLOEMIT.md:86-89` documents `21 LOP3.LUT + 9 ULOP3.LUT = 30 substr` and `6 POPC + 4 UPOPC = 10 substr`; the live test explicitly asserts `21` whole-word `LOP3.LUT`, `30` substr `LOP3.LUT`, and `6` whole-word `POPC`, leaving `\bULOP3\.LUT\b == 9` and `\bUPOPC\b == 4` / `"POPC" == 10` as optional follow-up tightness checks (`2`-line enhancement when convenient, or in standalone `Moissanite-Labs/holoemit`). Also consider explicitly asserting the `4` `[propext]` vs `20` `[propext, Quot.sound]` per-theorem split (`test_s126_live_toolchain_silicon.py:83-85`).
- **`A2` (`EmitPTX.lean:118-137`, `EmitAVX512.lean:132-160`):** Uncertified duplicate-param inputs bypass `checkParamInjective` (`bindParams` is first-wins vs sequential renderer loads), and `%r31`/`%p0` remain uninitialized until written (`shlB32Reg`/`setp` always write-before-read for certified code); both are safe under `checkValidAlloc`.
- **`A3` (`Proofs.lean:730-745`):** Conjunct 4 proves `evalPTXProg unverifiedPhys [1, 4] = 64`; doc comparison `vs 16` (`evalProg`) could be added as a 5th conjunct if desired.
- **`A4` (`test_s126_live_toolchain_silicon.py:21`):** Importing `verify_s126_holoemit` before `_scrubbed_lean_env` requires invoking the test with `PYTHONDONTWRITEBYTECODE=1` / `-B` (as documented) to keep `__pycache__` absent.

---

## 2. Re-Executed Gate & 16-File SHA-256 Manifest

| Gate | Command / Target | Observed Result |
|---|---|---|
| **Live Cold Lean 4.36 + `sm_86` + `AVX-512`** | `/usr/bin/python3 -I -B test_s126_live_toolchain_silicon.py -v` (`CUDA_VISIBLE_DEVICES=""`) | **`Ran 1 test in 92.048s — OK`** (`lake build` `0` warnings, `leanchecker --fresh EC=0`, `AxiomAudit.lean` `24` lines, `B2Check`, `ptxas 8/8/10` + `0 B` spills, `SASS`, `65,536` AVX-512; `RESIDUE_CHECK = 0`) |
| **3-Mode Isolated Parity** | `/usr/bin/python3 {-I -B, -I -O -B, -I -B -W error}` on `verify_s126_holoemit.py --json` & `test_verify_s126_holoemit_r5.py` | **RC=0 ×3**: `5/5 OK ×3` (`0 B` R5 stdout); bit-identical JSON SHA-256 `70dd35ea3760de7a354c8acef16f87656c1eed007ec7ad7e8e1898bbfa6b8209` |
| **Mutation & BoolOp** | `aletheia mutate --work-root . --test-cmd "/usr/bin/python3 -I -B test_verify_s126_holoemit_r5.py" --max-mutants 0 verify_s126_holoemit.py` | **`56 / 56 = 100.0%` killed (`0` survived)**; AST `BOOLOP = 10` |
| **Static Lean & Hygiene** | `aletheia audit-check . --lean-audit --allow-project-import HoloEmit --strict-ancestors --strict-unseeded --scripts verify_s126_holoemit.py test_verify_s126_holoemit_r5.py` | **`PASS`** (`16` files, `8` Lean, `0` findings, `0` notices, `2/2` R4 PASS, `0` `__pycache__`) |

Verified `16/16` SHA-256 digests (`lean-toolchain` `582a63f8...`, `lakefile.toml` `7624cb2a...`, `lake-manifest.json` `66245430...`, `HoloEmit.lean` `149b5a96...`, `IR.lean` `156286ee...`, `RegAlloc.lean` `ad37ad60...`, `EmitPTX.lean` `37a4a23c...`, `EmitAVX512.lean` `bf825945...`, `Proofs.lean` `bfb29691...`, `AxiomAudit.lean` `794743f8...`, `HoloEmitDump.lean` `356dba3e...`, `verify_s126_holoemit.py` `c4de241a...`, `test_verify_s126_holoemit_r5.py` `d86cbf08...`, `test_s126_live_toolchain_silicon.py` `eeedddec...`, `W13_OBS_BVDECIDE_R13B_NOTE.md` `a78dafde...`, `REPORT_S126_HOLOEMIT.md` `426f31fe...`) match 100%.
