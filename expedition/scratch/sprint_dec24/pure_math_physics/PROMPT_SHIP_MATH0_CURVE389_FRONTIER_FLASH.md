# Fast-Ship PR Task: `Foundation-0/math0` — Arithmetic Tensor Curve Parts I, XVIII & XX: Exact Shared-Map Rank Bounds, Spectral-Flow Conservation & Quartic Fiber Indistinguishability
Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/astra_curve389_frontier_deep`
Target repo: `Foundation-0/math0` (public org repo — fast-ship directly!).
Target folder: `studies/curve389-frontier-parts-i-xviii-xx/`
Branch: `studies/curve389-frontier-parts-i-xviii-xx`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) before drafting `README.md` or the PR body!
2. Read `CURVE389_FRONTIER_RECEIPT.md` and the opening summary table of `CURVE389_FRONTIER_THEOREMS.md` to capture exact theorems, verbatim citation counts (`19` TeX excerpts), verified check counts (`61,472` positive checks, `145` matched nulls, `2,393` quartic fibers + `127` double covers across `9` primes), and explicit `NO_FORCED_LINK` boundaries.
3. Fresh-clone `https://github.com/Foundation-0/math0.git` to `/tmp/ship_math0_curve389_frontier` (depth 1). Create branch `studies/curve389-frontier-parts-i-xviii-xx` from `main`.
4. Copy ALL 4 sealed files from `SHA256SUMS.txt` into `studies/curve389-frontier-parts-i-xviii-xx/`, renaming ONLY the internal-prefix doc cleanly:
   - `CURVE389_FRONTIER_THEOREMS.md` -> `CURVE389_FRONTIER_THEOREMS.md`
   - `verify_curve389_frontier_theorems.py` -> `verify_curve389_frontier_theorems.py`
   - `SOP27_WHY_PEEL_CURVE389_FRONTIER.md` -> `RECURSIVE_WHY_PEEL_CURVE389_FRONTIER.md`
   - `CURVE389_FRONTIER_RECEIPT.md` -> `CURVE389_FRONTIER_RECEIPT.md`
5. CRITICAL CHECK ON `verify_curve389_frontier_theorems.py`: check whether it reads external raw `.tex` files from `../sparse_repo/...`! If it checks external raw `.tex` files only when present or requires them, make any external `.tex` path check gracefully optional (defaulting to running all `61,472` exact math/null checks standalone inside the cloned PR folder with `RC=0`, `0 B` stderr, `PYCACHE=0` — while keeping optional `--tex-root` verification when the upstream `openai/math` repo is supplied!). DO NOT alter any math formula or check!
6. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete exact findings across Part I shared-map rank & matrix approximation rates, Part XVIII spectral-energy conservation & cubic-field single-share recovery, Part XX 2,393 quartic fibers & local-count pole indistinguishability, and explicit `NO_FORCED_LINK` to global arithmetic/analytic claims; retain `openai/math` strictly as upstream provenance).
7. Scrub EVERY staged `.md` and `.py` file for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `SOP27`, `Track S`, `EXP-Q`, `Swarm #`, `SWARM_`, `KG-`, `CS-<digit>`, `AUDIT-`, `BLITZ`)
   - ZERO model/vendor/CLI names
   - ZERO em/en dashes (`—`, `–`) in prose/markdown
   - Update internal `.md` links/references to `RECURSIVE_WHY_PEEL_CURVE389_FRONTIER.md`.
8. Run 3-mode verification (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_curve389_frontier_theorems.py` inside the staged folder: confirm RC=0, `0 B` stderr, `PYCACHE=0`, and byte-identical stdout!
9. Generate `SHA256SUMS.txt` over all staged files (excluding itself) and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
10. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
11. Commit cleanly (standard repo identity, NO agent co-author trailers), push branch, open PR on `Foundation-0/math0` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_math0_curve389_frontier`, and write receipt `<= 20L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_CURVE389_FRONTIER_PR_RECEIPT.md` with PR URL, commit SHA, stdout SHA-256, and verified counts!
