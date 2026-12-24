# Brief: Collaborative Share Back to `mpai17/ankhdjet` (Verified ASAP7 Periphery Check + Active Context Layer Prototype)

Working directory: `$HOME/Projects/expedition`
PI explicitly confirmed: `mpai17` is part of our collaborator group, so share our relevant verified findings cleanly back to `mpai17/ankhdjet`.

## Mandatory Prose & Evidence Rules
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST before drafting a single word.
2. Check existing issues/PRs on `mpai17/ankhdjet` (`gh issue list --repo mpai17/ankhdjet --state all --limit 20` and `gh pr list --repo mpai17/ankhdjet --state all --limit 20`) so we match the repo's tone and avoid duplicating anything.
3. Read our verified report `scratch/sprint_dec24/ankhdjet_mcp_prototype/ANKHDJET_PORTAL_AND_MCP_REPORT.md` and `SUMMARY_ANKHDJET_P0_FIX.md` (`9/9` planted faults caught, `8.882e-16` RoPE rotation drift, `ASAP7` periphery kill-gate verified).
4. Draft a concise, collaborator-friendly GitHub issue on `mpai17/ankhdjet` saved to `$HOME/Projects/expedition/scratch/sprint_dec24/ankhdjet_mcp_prototype/COLLAB_ISSUE_ANKHDJET.md` covering ONLY verified facts:
   - **What we tested directly against `ankhdjet` (HEAD `b9e36432`):**
     - Compiled a `128x128` frozen ternary bulk through `ankhdjet.backend.wmat.emit_wmat` + `emit_layer_grid` (embedding `weights/test0.wmat` verbatim in chunk `(1,1)`: `4,573` `+1`, `4,627` `-1`, `7,184` `0`, `22,973` vias, `10,401.0 um` M2 jog, bit-exact across `.wmat` / `.wpos.memh` / `.wneg.memh` / `2,048`-transistor `.lvs.spice`).
     - **7 nm `ASAP7` periphery area boundary (`docs/results.md`):** Comparing `ankhdjet`'s own `ASAP7` scaling numbers (`56.3 mm^2` cells, `+51.7 mm^2` periphery, `17 mm^2` compacted at `2.08B` weights) against an analytic 3 to 5 nm SRAM area wall (`35.433 mm^2` at `0.016124 um^2/bit`): bare cells (`32.616 mm^2`) beat SRAM, adding uncompacted periphery (`45.995 mm^2`) loses to SRAM by `10.56 mm^2`, and compacted layout (`22.509 mm^2`) beats SRAM cleanly. This confirms compact periphery design is the binding lever at advanced nodes.
     - **Active SRAM context layer on top of frozen ternary bulk:** Pairing the frozen `ankhdjet` bulk with a small active SRAM context controller (`14/64 = 21.875%` active tiles per token + rank-8 low-rank residual + rotation-invariant Hermitian bilinear gate for compositional XOR binding) reduced simulated bitline toggles from `9,200` to `2,136.5` per 128-row sweep (`1,052.250 -> 244.362 pJ`, `-76.78%` in a capacitance-only proxy calibrated to Table VII `35.301 fF`) while reaching `100.00%` on `4x4` and `8x8` XOR under nontrivial RoPE rotations (`max drift 8.882e-16`, vs `42.19%` additive-key ceiling; `9/9` planted faults caught, 3-mode deterministic replay).
     - **Explicit limits & collaboration offer:** Note clearly that the `76.78%` cut is a capacitance-only proxy (not yet a gated `ngspice` replay with row-decode/precharge overhead), and ask if they are interested in a follow-up PR or gated `ngspice` corner test (`tt/ss/ff`) on `bitcell_v4` + block enable gating.
5. **CRITICAL `apros` GATE CHECK (BLOCKING):**
   - Zero em dashes, zero double hyphens, zero internal IDs (`LPI-*`, `SOP-*`, `EXP-*`, `Track S*`, `Kaizen`, `F01..F09`), zero `/home/` paths, zero model/CLI/vendor names, zero `@`-mentions!
   - End with the exact blockquote line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes "$HOME/Projects/expedition/scratch/sprint_dec24/ankhdjet_mcp_prototype/COLLAB_ISSUE_ANKHDJET.md"` and confirm **`exit 0`** with `0 failures` BEFORE calling `gh issue create`!
6. Post the issue using `gh issue create --repo mpai17/ankhdjet --title "..." --body-file "$HOME/Projects/expedition/scratch/sprint_dec24/ankhdjet_mcp_prototype/COLLAB_ISSUE_ANKHDJET.md"`, then re-fetch the live issue body (`gh issue view <N> --repo mpai17/ankhdjet --json body --jq .body`) and run `verify_apros_gate.py` on the live body to confirm `exit 0`.
7. Write a `<= 12L` receipt with the live issue URL to `$HOME/Projects/expedition/scratch/sprint_dec24/SUMMARY_ANKHDJET_COLLAB_SHARE.md`.
