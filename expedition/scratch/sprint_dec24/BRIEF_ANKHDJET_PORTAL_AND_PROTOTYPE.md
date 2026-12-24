# Live Portal Excavation (`mpai17/ankhdjet` + `HNLPU` + `BEOL MOM-Cap`) & Passive Ternary Bulk + Active MCP Prototype (`LPI-325`)

## Raz's Directive
1. Pull **`https://github.com/mpai17/ankhdjet`** (`arXiv:2608.26206`, open-source compiler for mask-programmed ternary `{-1, 0, +1}` Compute-in-ROM on `SKY130`) as a **live portal** (full repo, non-`main` branches, open PRs, license, author's other public repos per `SOP-9/10`, and exact compiler/circuit pipeline).
2. Excavate the exact architectural operators & quantitative metrics from the Tier-1/2 sibling papers:
   - **`Ankhdjet`** (`https://arxiv.org/abs/2608.26206` / `mpai17/ankhdjet`),
   - **`HNLPU` "Metal-Embedding"** (`https://arxiv.org/abs/2508.16151`, 3D metal wire topology),
   - **`BEOL Capacitive / MOM-Cap CIM`** (`https://arxiv.org/abs/2508.13225` & `MINIMALIST` `https://arxiv.org/abs/2505.08599` — passive BEOL capacitors stacked vertically above active CMOS SRAM!),
   - Plus concise benchmark comparison against `Taalas HC1` (closed 6nm mask-ROM + SRAM LoRA/KV) and why `Taichi` photonics (*Science* 2024) is deprioritized for LLM density (electro-optic converter + optical footprint walls).
3. **Prototype Passive Ternary Bulk + Active Hardware-MCP Context Layer directly against `mpai17/ankhdjet`:**
   - Work cleanly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ankhdjet_mcp_prototype/` (clone `mpai17/ankhdjet` read-only into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/ankhdjet_portal/` — NEVER mutate the cloned portal or push anything upstream!).
   - Inspect `ankhdjet`'s actual source code, cell/via/metal compilation formats, bitline encoding (`BL+`, `BL-`, floating `0`), array dimensions, and test suites.
   - Build **`ankhdjet_mcp_prototype.py`** (pure stdlib Python + invoking/importing `ankhdjet`'s real compiler/parser directly if stdlib-compatible, or consuming its real compiled output artifact cleanly!):
     - Compile a real **frozen ternary bulk `W_base in {-1, 0, +1}`** (both a dense synthetic linear+XOR benchmark AND a small real quantized weight tile) using `ankhdjet`'s actual encoding/compiler pipeline (report exact compiled stats: `%` of `+1/-1/0`, metal jog / via counts, cell area / density from `ankhdjet`'s exact `SKY130` numbers!).
     - Layer our **Active SRAM "Hardware-MCP" Context Controller** on top of the frozen `ankhdjet` bulk:
       - Block-tile activation mask (enforcing Astra's `<= 21.9%` active tiles / `u >= 4/7` block fill rule!),
       - Rank-`r` Woodbury-Schur active context residual (`U C^{-1} V^T` stored in active SRAM, `r <= 15` within 4 MiB budget),
       - Bilinear/dendritic coincidence gate (Paired-RoPE Hermitian `(u.v, u x v)` or `i*j` selector) to break the **Additive-Key XOR Wall**!
     - Measure & verify against matched baselines (`frozen_ankhdjet_only` with zero context, `frozen_ankhdjet + linear_context_only`, `frozen_ankhdjet + full_mcp_context_with_bilinear_gate`, `matched_random_mask_null`, and `unquantized_fp64_reference`):
       - Exact reconstruction error / task accuracy on BOTH linear context-shift tasks AND `4x4`/`8x8` XOR binding tasks!
       - Exact bitline switching activity / dynamic energy proxy (`Ankhdjet` `BL+/BL-` toggles with vs without MCP block gating!).
       - **`>= 6` planted faults** (e.g., flipping ternary via polarities, breaking block-fill ratio, removing bilinear gate on XOR, corrupting rank-`r` Woodbury inverse, exceeding SRAM rank budget, shuffling context masks).
     - Verify `ankhdjet_mcp_prototype.py` across all 3 R4 modes (`CUDA_VISIBLE_DEVICES="" python3 -I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts, byte-identical stdout SHA-256).

## Deliverables
1. `scratch/sprint_dec24/ankhdjet_mcp_prototype/ankhdjet_mcp_prototype.py` (3-mode R4 PASS, `>=6` faults caught).
2. `scratch/sprint_dec24/ankhdjet_mcp_prototype/ANKHDJET_PORTAL_AND_MCP_REPORT.md` (`<=100L`, zero em dashes, zero home paths):
   - **Plain-English Intuition (<=12L)**
   - **Portal Excavation of `mpai17/ankhdjet`** (commit SHA, license, branches/PRs, author-graph repos, exact SKY130 metal/via mechanism, real numbers from paper+code).
   - **5-Technology Decision Matrix** (`Ankhdjet`, `HNLPU`, `BEOL MOM-Cap`, `Taalas HC1`, `Taichi` — exact physical mechanism, density/energy strength, exact kill wall, and Go/Watch/Skip verdict).
   - **Prototype Verification Table** (compiled `Ankhdjet` stats + `frozen_only` vs `linear_mcp` vs `bilinear_mcp` vs `random_mask` + switching-activity energy reduction + 3-mode R4 SHA-256 + honest limitations/next steps for `SKY130` `ngspice`).
