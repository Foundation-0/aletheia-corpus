# Fast-Ship Sealed Deterministic Graph-State Inference Layer Reference Bundle to `moissanite-labs/kernels` PR

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
Source sealed directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_graph_det_inference`
(Sealed files listed in `SHA256SUMS.txt`: `graph_det_layer.py`, `verify_graph_det_layer.py`, `verify_graph_det_independent.py`, `compare_graph_oracle.py`, `probe_fold.py`, `fabric_trace.py`, `gen_adversarial_chains.py`, `null_finprec_attention.py`, `scramble_edges.py`, `lint_exact_source.py`, `SWARM_GRAPH_DET_LAYER_REPORT.md`.)

## Exact Fast-Ship Steps
1. Clone `moissanite-labs/kernels` shallowly into `/tmp/ship_kernels_swarm11` (`gh repo clone moissanite-labs/kernels /tmp/ship_kernels_swarm11 -- --depth 1`), inspect repo layout and recent PR paths/conventions (especially referencing issue `#103` and `#113`), and create branch `feat/deterministic-graph-state-inference-layer-reference`.
2. Choose the canonical folder path matching repo conventions (e.g., `studies/deterministic-graph-state-inference-layer/` or `experiments/...` matching existing `moissanite-labs/kernels` PRs).
   - Copy the 10 verified Python scripts (`chmod 644 *.py`) into the target folder.
   - Copy `SWARM_GRAPH_DET_LAYER_REPORT.md` -> `MANUSCRIPT.md` and write a crisp `README.md` (with exact problem statement, `Graph(n, r)` reference semantics, exact prefix-bit / sign-readout rank lower bound, 8-seed finite-precision attention wall `N*=2/5/153/2068/20651` for `b=2..16`, `469,103` primary + `229` independent oracle + `67,392` differential state checks, strict `128/128` vs shuffled `0/128`, `65,536` events `graph=fixed=cache 2/2` vs `pool=bucket=FIFO 1/2`, noisy fold `768 B` retained, honest scope boundary: exact symbolic reference only, no learned/hardware speedup claim yet!).
   - Clean `MANUSCRIPT.md`, `README.md`, and any comment/string in `*.py` of ANY internal IDs (`LPI-`, `SOP-`, `AUDIT_`, `SWARM`, `LOCAL[0-9]`, `CLOUD[0-9]`), model/CLI/vendor names (`ASTRA`, `CODEX`, `VIBE`, `MISTRAL`, `OPUS`, `CLAUDE`, `GEMINI`, `QWEN`), or `/home/` paths! (Keep all math/code logic identical!)
3. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0 failure(s), 0 warning(s)`.
4. Verify inside the cloned target folder:
   - `python3 -I -B verify_graph_det_layer.py` -> rc=0, 0 B stderr (record stdout SHA-256).
   - `python3 -I -B verify_graph_det_independent.py` -> rc=0, 0 B stderr.
   - `python3 -I -B compare_graph_oracle.py` -> rc=0, 0 B stderr.
   - `PYCACHE=0`, `LEAKS=0`.
   - Generate `SHA256SUMS.txt` covering all shipped files (excluding `SHA256SUMS.txt` itself) and verify `sha256sum -c SHA256SUMS.txt` -> all `OK`.
5. Write PR body to `/tmp/pr_body_swarm11.md` (clean `apros`, `0/0` verified via `verify_apros_gate.py --dupes --strict`, explicitly referencing `moissanite-labs/kernels#103`, `moissanite-labs/kernels#113`, and `siliconcordat/weft-loom#96`).
6. Commit, push branch, open PR via `gh pr create --repo moissanite-labs/kernels ...`, and verify LIVE PR body passes `apros --dupes --strict` (`0/0`).
7. Write <=10-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_KERNELS_SWARM11_GRAPH_DET_PR_RECEIPT.md` with PR URL, commit SHA, target path, `sha256sum -c` count, primary stdout SHA-256, `apros 0/0` live, and `LEAKS=0`. Clean up `/tmp/ship_kernels_swarm11` and `/tmp/pr_body_swarm11.md`.
