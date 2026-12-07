# Mission: `holoemit-ir-lift` — `Moissanite-Labs/holoemit` Certified Arithmetic + Warp-Shuffle (`shfl.sync.bfly`) Walsh-Hadamard `H_4`/`U_64` Lean-4-to-PTX Soundness Lift!

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean 4.36.0 ONLY (`K-06`):** Do NOT load PyTorch/HF models or touch local GPU!
- **Strict Public-Repo Gate (`SOP-11` / `SOP-14`):** Inspect `$HOME/Projects/holoemit/` (`holoemit@e0e843e3a118`) read-only; build & verify the full study + clean staged patch cleanly inside `$HOME/Projects/expedition/studies/holoemit_ir_lift/` (do NOT push directly to public `Moissanite-Labs/holoemit` before blinded R1 audit PASS!).
- **Zero Choice / Zero Sorry (`Pure-Init` Lean 4.36.0):** `packages = []`, `<= {propext, Quot.sound}` (prefer literal `[]` where natural!), `0` `Classical.choice`/`sorry`/`grind`/`ofReduceBool`, `lake build -R`, `-DwarningAsError`, `VerifyAxioms.lean`, `leanchecker --fresh RC=0`!
- **Aletheia Verification Standards:** Zero-shared-code exact-$\mathbb{Q}$/exact-$\mathbb{Z}$ Python oracle + PTX emission parser/checker (`0` float/`Div`/assert), real domain-valid R5 falsification controls (e.g., corrupted butterfly lane mask, wrong sign in add/sub, overflow wrap violation, bad PTX opcode — run inside `--test`!), `3x -I -B` bit-identical, `aletheia mutate` `100%` kill rate, `audit-check --safety-scan --lean-audit --include-host-hygiene` exit 0, zero host paths.

## Scientific & Engineering Objectives (Massive `Moissanite-Labs/holoemit` Breakthrough!)
1. **Inspect `holoemit@e0e843e3a118` & `MLABS_C3_C5_PARITY_REPORT.md`:**
   - Read `$HOME/Projects/holoemit/` (exact AST/IR, operational semantics, PTX emitter, `compileToPTX_end_to_end_sound` theorem structure) and the `4`-tier lift analysis in `$HOME/Projects/expedition/verification/reports/MLABS_C3_C5_PARITY_REPORT.md`.
2. **Build & Formally Prove Tier-1 + Tier-2 `holoemit` IR Lift in Pure-`Init` Lean 4.36.0:**
   - **Tier-1 (Exact Signed/Unsigned Int32 Arithmetic & Exact-Cliff Guarded Quant Scale-Shift):**
     - Extend `holoemit`'s IR semantics with exact wrapping/bounded integer arithmetic (`add.s32`, `sub.s32`, `mul.lo.s32`, `shr.s32`, `shl.b32`, `min.s32`/`max.s32` clamp) + exact-cliff no-overflow precondition theorems (connecting directly to `EXP-MLABS-C3-C5-EXACT-BRIDGE`'s `W_max` / `BF16` / `INT8` cliffs!).
     - Prove exact instruction-level operational semantics soundness (`evalIR <-> evalPTX`) with `0` `Classical.choice` / `sorry`!
   - **Tier-2 (Warp-Synchronous Butterfly Shuffle `shfl.sync.bfly.b32` & Certified Walsh-Hadamard `H_4` / `H_8` / `H_16` / `U_64` PTX!):**
     - Formalize warp-synchronous `N`-lane state (`Fin 32 -> Int32` or exact `Fin 2^k -> Int`) and `shfl.sync.bfly.b32` (`lane xor mask`) semantics!
     - Implement & prove **`compileWHT_to_PTX_end_to_end_sound`**: compiling the multi-stage butterfly Walsh-Hadamard transform (`H_2`, `H_4`, `H_8`, `H_16`, `H_32`, and tiled `U_64` = `H_64` via `2x32` warp-butterfly + cross-warp combine!) down to real syntactic NVIDIA PTX (`shfl.sync.bfly.b32`, `add.s32`, `sub.s32`) **preserves exact Walsh-Hadamard matrix multiplication AND Parseval norm (`||H_N x||^2 = N ||x||^2`) AND involution (`H_N (H_N x) = N x`) END-TO-END!**
     - Prove exact **no-overflow bound** (`|x_i| <= B -> |y_i| <= N * B < 2^31`) so 32-bit PTX integer butterflies are **100% overflow-free** on real quantized activations/weights!
3. **Real PTX Emission & Syntax/Oracle Verification (`0` GPU required — plus ready for `ptxas`!):**
   - Emit actual, real, syntactically valid `.ptx` kernel files (`.version 8.5`, `.target sm_90` / `sm_120`, real `shfl.sync.bfly.b32` + `add.s32`/`sub.s32` butterfly stages for `H_4`, `H_16`, `H_32`, and `U_64`!) into `studies/holoemit_ir_lift/emitted_ptx/` — and if `ptxas` is installed locally, run `ptxas` validation (or verify complete PTX grammar + exact lane-trace simulator in zero-shared-code exact-$\mathbb{Z}$ Python oracle `oracle.py`!).
   - Generate a clean staged diff/module integration plan ready to PR into **`Moissanite-Labs/holoemit`** post blinded R1 PASS!
4. **Deliverables & Gates:**
   - Self-contained verified study at `$HOME/Projects/expedition/studies/holoemit_ir_lift/` (`README.md`, `STAGE1_REPORT.md`, `STAGE1_VERDICT.json`, `lean/`, `emitted_ptx/`, `oracle.py`, `test_holoemit_lift.py`, `SHA256SUMS`).
   - Report at `$HOME/Projects/expedition/verification/reports/HOLOEMIT_IR_LIFT_REPORT.md`.
   - Update `cartography/frontier_portals.md` & `verification/AUDIT_LOG.md`.
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, paths + SHA-256 + verdict + theorem count + PTX kernels emitted) + `swarm_wait(since=<head>)` in the same final turn!
