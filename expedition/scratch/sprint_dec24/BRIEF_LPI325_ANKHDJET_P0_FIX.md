# Brief: P0 Fix for LPI-325 `ankhdjet_mcp_prototype.py` (True U(1) Hermitian Gate + F09 + ASAP7 Kill-Gate)

Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/ankhdjet_mcp_prototype`

## Objective
Fix the P0 invariance bug and two omissions caught by Kaizen Delta #3 in `ankhdjet_mcp_prototype.py` and `ANKHDJET_PORTAL_AND_MCP_REPORT.md`:

1. **Fix the broken Paired-RoPE Hermitian XOR gate (`ankhdjet_mcp_prototype.py:279-299, 522, 531`):**
   - Currently `dot_ij` and `cross_ij` are computed and discarded, while line 531 uses raw `ui[1]*vj[1] = i&j`, which collapses from `100%` to `12.50% / 9.38%` (`Delta: -2 -> -0.08`) under a common `SO(2)` RoPE rotation `(3/5, 4/5)`.
   - Replace the raw `coinc_ij` path with a genuinely `U(1)`-invariant Hermitian bilinear gate (using `dot_ij = Re(conj(u)v)` and `cross_ij = Im(conj(u)v)` or matching `scratch/sprint_dec24/paired_rope_hermitian_probe/verify_paired_rope_hermitian.py`'s `hermitian_group8_64_rope` design) evaluated on **nontrivially RoPE-rotated** `(u, v)` vectors (e.g., `(3/5, 4/5)` AND multi-position RoPE phases `t=4095, 1_000_000`).
   - Verify: under nontrivial RoPE rotation, the bilinear Hermitian gate achieves **`100.00%`** on `4x4` and `8x8` XOR with exact `Delta = -2.0` and max rotation drift `<= 1e-14`, while linear baselines remain trapped at `Delta = 0` (`<= 56.25%` / `<= 42.19%`).
2. **Add Planted Fault `F09` (RoPE-Rotation Invariance Fault):**
   - Demonstrate explicitly that substituting the old raw-coordinate `ui[1]*vj[1]` product under `(3/5, 4/5)` rotation fails the gate (`Delta != -2`, accuracy collapses `<= 15%`), while the fixed Hermitian gate passes `100.00%` (`9/9` planted faults caught!).
3. **Add `ASAP7` Periphery Area Kill-Gate (Convergence with `LPI-322`):**
   - Read `scratch/portals/ankhdjet_portal/docs/results.md:66-75` and `scratch/sprint_dec24/brain_density_passive_mcp/physics_budget_and_crossover.py:276-277`.
   - Include the exact `ASAP7` (7 nm) comparison against 3-5 nm SRAM (`35.433 mm^2` / `0.016124 um^2/bit` tie wall, `32 mm^2` / `0.012926 um^2/bit` budget wall): bare cell (`0.01350 um^2/bit` -> `32.616 mm^2`, beats SRAM, misses `32 mm^2`), cell+periphery (`0.02596 um^2/bit` -> `45.997 mm^2`, **FAILS** SRAM by `+10.56 mm^2`), compacted (`0.004087 um^2/bit` -> `22.509 mm^2`, **PASSES** both).
4. **Add Explicit Law-5 Separation Note (Metaphor Kill):**
   - Explicitly note in `ANKHDJET_PORTAL_AND_MCP_REPORT.md` that the passive-bulk Woodbury *inverse* crossover (`r*_pas = 0.3955 N` for `(A + U C^{-1} V^T)^{-1}`) is mathematically distinct from the block-masked *forward* pass `y = (M * A) x + U C^{-1} V^T x`, because row/tile masking alters `A` (invalidating any precomputed `A^{-1}`) and forward inference needs no `A^{-1}`.
5. **Re-verify 3-Mode R4 (`CUDA_VISIBLE_DEVICES=""`):**
   - Run `-I -B`, `-I -O -B`, `-I -B -W error` on `ankhdjet_mcp_prototype.py`, confirm `0` bare asserts, `0` stderr, `9/9` planted faults caught, byte-identical stdout SHA-256, and update `ANKHDJET_PORTAL_AND_MCP_REPORT.md` (`<= 55L`, `0` em dashes, `0` `/home/` paths).
   - Write a compact `<= 10L` receipt to `SUMMARY_ANKHDJET_P0_FIX.md`.
