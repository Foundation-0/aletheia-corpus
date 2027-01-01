You are an autonomous Mistral 5 Flash PR Fast-Shipper.
Target repo: `Moissanite-Labs/kernels`
Branch: `studies/nonerasing-ski-reversible-graph-conservation`
Folder in repo: `studies/nonerasing-ski-reversible-graph-conservation/`
Source sealed directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_moonshot_nonerasing_ski_graph`
Receipt output path: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_KERNELS_SWARM41_SKI_PR_RECEIPT.md`

Steps:
1. Fresh-clone `Moissanite-Labs/kernels` into `/tmp/ship_kernels_swarm41` (`gh repo clone Moissanite-Labs/kernels /tmp/ship_kernels_swarm41 -- --depth=1`), create branch `studies/nonerasing-ski-reversible-graph-conservation` from `main`.
2. Copy the 6 sealed deliverables into `studies/nonerasing-ski-reversible-graph-conservation/`:
   `NONERASING_SKI_REVERSIBLE_GRAPH_THEORY.md`, `RECURSIVE_WHY_PEEL_NONERASING_SKI_GRAPH.md`, `NONERASING_SKI_REVERSIBLE_GRAPH_AUDIT.md`, `NONERASING_SKI_GRAPH_RECEIPT.md`, `verify_nonerasing_ski_graph.py`, `verify_nonerasing_ski_graph_independent.py`. (DO NOT copy `BRIEF_*`, `refs/`, or logs.)
3. Verify BOTH Python verifiers pass standalone in the cloned folder (`./refs/` absent; patch only external-refs check gracefully if needed) under `-I -B`, `-I -O -B`, `-I -B -W error`: RC=0, byte-identical stdout, `0 B` stderr, `PYCACHE=0`.
4. Write a concise `README.md` (`apros`: British spelling, zero em/en dashes, zero internal campaign IDs, zero model/vendor/CLI names, zero `/home/` paths; preserve strict `NO_FORCED_LINK`).
5. Scrub ALL `.md` files of em/en dashes (`—`/`–`), `/home/` paths, internal IDs, or model/vendor names.
6. Regenerate `SHA256SUMS.txt` and verify `sha256sum -c SHA256SUMS.txt` PASS 100%.
7. Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on all `.md` files + `/tmp/pr_body_swarm41.md` (0 failures, 0 warnings). Grep-verify 0 leaks.
8. Commit, push, open PR on `Moissanite-Labs/kernels`, re-verify live PR body with `verify_apros_gate.py --dupes --strict`, clean up `/tmp/ship_kernels_swarm41` & `/tmp/pr_body_swarm41.md`, and write `<= 20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_KERNELS_SWARM41_SKI_PR_RECEIPT.md`.
