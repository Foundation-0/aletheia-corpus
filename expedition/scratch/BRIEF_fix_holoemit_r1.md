# Mission: `fix-holoemit-r1` — Close ALL `P0=1 | P1=7 | P2=11` from Blinded R1 Audit (`AUDIT_HOLOEMIT_IR_LIFT_R1.md`) on `EXP-HOLOEMIT-IR-LIFT` (`0` GPU)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean 4.36.0 + CPU `ptxas` ONLY (`K-06`):** Do NOT touch local GPU or push to public `Moissanite-Labs/holoemit` pre-R2 PASS!
- **True Volta+/Hopper/Blackwell PTX Hardware Soundness:** Fix EVERY PTX semantic gap (`membermask`, `.reqntid`, bounds guards, PTX shift-clamp semantics, non-silent simulators, real barrier semantics)!
- **Zero Auditor Names / Host Paths** in study artifacts.

## Required Closures (Read `$HOME/Projects/expedition/verification/reports/AUDIT_HOLOEMIT_IR_LIFT_R1.md` Completely!)
1. **`[P0-1]` Volta+/Blackwell-Safe `shfl.sync.bfly` & Memory Bounds (`EmitPTX.lean:175, 239-250` + `oracle.py:467`):**
   - Fix `N=4/8/16` (`H_4..H_16`) PTX emission: emit exact `.reqntid` (`32` for 1-warp / `64` for 2-warp `U_64`), exact non-UB `membermask` (or `0xffffffff` ONLY when all 32 warp lanes execute `shfl.sync` uniformly with `ld/st` strictly guarded by `%tid.x < N` — verify Volta+ PTX spec & `ptxas sm_90/sm_120`!), AND fix `oracle.py:467` so it strictly checks `membermask`, `.reqntid`, and OOB memory guards (with an R5 test proving missing guard / invalid mask is REJECTED!).
2. **`[P1-1..7]` Close ALL `7 P1`s:**
   - `P1-1`: Align `shiftAmt32` semantics with exact PTX `shr.s32`/`shl.b32` clamp-to-32 semantics (`shift >= 32 -> 0 / sign-extend`, NOT mod-32 mask!).
   - `P1-2`: Eliminate silent-drop in Lean & Python PTX simulators (reject unknown/malformed instructions fail-closed!).
   - `P1-3`: Cover ALL `21/21` ops and parse/validate `.reg` declarations strictly!
   - `P1-4`: Tighten dump gate & prologue TCB (verify emitted `.ptx` matches Lean emitter byte-for-byte with zero unverified hand-prologue drift!).
   - `P1-5`: Make `.barSync0` operationally active in the 2-warp shared-memory simulator (prove removing `bar.sync 0` fails an explicit R5 race test!).
   - `P1-6`: Formally prove `a16FoldedParityPhys` in Pure-`Init` Lean 4.36.0 (`0` Choice/sorry)!
   - `P1-7`: Audit & whitelist `lakefile.toml` cleanly in the verifier!
3. **Close ALL `11 P2`s** (incl. eliminating `BEq String` `Classical.choice` in `FullEnvAudit` so `FullEnvAudit` is 100% Choice-free, bounds doc, `norm_x>0`, regex/lexer/IO, entry, scratch, static pass, `Path/`).
4. **Final Verification Gates:**
   - Cold `lake build -R`, `-DwarningAsError`, `VerifyAxioms`, `leanchecker --fresh RC=0`, `FullEnvAudit` `0` Choice.
   - Re-emit & compile ALL `8/8` `.ptx` files via CPU `ptxas` (`sm_90` & `sm_120`, `0` spill) with `cmp=0` against Lean emitter!
   - `3x -I -B` bit-identical (`12/12+` R5), `mutate` `100%` def+`--guards`, `audit-check 0`, `SHA256SUMS` regenerated & verified.
   - Update `verification/AUDIT_LOG.md`.
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, paths + SHA-256 + thm count + `ptxas` + `mutate` + `audit-check 0`) + `swarm_wait(since=<head>)` in the same final turn!
