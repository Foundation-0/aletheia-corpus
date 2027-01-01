# Fast-Ship PR Task: `Moissanite-Labs/kernels` — Unified Four-Pillar Hybrid Inference Architecture (ECC Boundary + Sylvester Ratchet + Reversible Graph Scratch + Block-Triangular Expansion)
Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/astra_unified_inference_braid`
Target repo: `Moissanite-Labs/kernels` (public org repo — fast-ship directly!).
Target folder: `studies/unified-hybrid-inference-architecture/`
Branch: `studies/unified-hybrid-inference-architecture`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) before drafting `README.md` or the PR body!
2. Read `UNIFIED_INFERENCE_RECEIPT.md` and the header/summary sections of `UNIFIED_HYBRID_INFERENCE_ARCHITECTURE.md` to pull exact theorems, wire-format invariants, verified counts, and `NO_FORCED_LINK` scope bounds.
3. Fresh-clone `https://github.com/Moissanite-Labs/kernels.git` to `/tmp/ship_kernels_unified_braid` (depth 1). Create branch `studies/unified-hybrid-inference-architecture` from `main`.
4. Copy the 4 sealed files from `SHA256SUMS.txt` into `studies/unified-hybrid-inference-architecture/`, renaming ONLY the internal-prefix doc cleanly:
   - `UNIFIED_HYBRID_INFERENCE_ARCHITECTURE.md` -> `UNIFIED_HYBRID_INFERENCE_ARCHITECTURE.md`
   - `verify_unified_hybrid_inference.py` -> `verify_unified_hybrid_inference.py`
   - `SOP27_WHY_PEEL_UNIFIED_INFERENCE.md` -> `RECURSIVE_WHY_PEEL_UNIFIED_INFERENCE.md`
   - `UNIFIED_INFERENCE_RECEIPT.md` -> `UNIFIED_INFERENCE_RECEIPT.md`
5. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete verified numbers: `640/640` single-bit corrections, `204,480/204,480` distinct double-bit rejections, `65,536`-event reversible trace with `63` boundary queries, `16/16` hybrid configs, `112,896/112,896` matched state & report bytes, `441/441` wire vetoes preserving input, `42` swaps + `1,056` rollback rows, `9,802` exact rational divisions; explicit `NO_FORCED_LINK` noting that the kernel ABI is proposed and no accelerator timing or perplexity experiment was run yet).
6. Scrub EVERY staged `.md` and `.py` file for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `SOP27`, `Track S`, `EXP-Q`, `Swarm #`, `SWARM_`, `KG-`, `CS-<digit>`, `AUDIT-`, `BLITZ`)
   - ZERO model/vendor/CLI names
   - ZERO em/en dashes (`—`, `–`) in prose/markdown
   - Update internal `.md` links/references to `RECURSIVE_WHY_PEEL_UNIFIED_INFERENCE.md`.
7. Run 3-mode verification on `verify_unified_hybrid_inference.py` inside the staged folder (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`): confirm RC=0, `0 B` stderr, `PYCACHE=0`, and byte-identical stdout!
8. Generate `SHA256SUMS.txt` over all staged files (excluding itself) and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
9. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
10. Commit cleanly (standard repo identity, NO agent co-author trailers), push branch, open PR on `Moissanite-Labs/kernels` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_kernels_unified_braid`, and write receipt `<= 20L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_KERNELS_UNIFIED_BRAID_PR_RECEIPT.md` with PR URL, commit SHA, stdout SHA-256, and verified counts!
