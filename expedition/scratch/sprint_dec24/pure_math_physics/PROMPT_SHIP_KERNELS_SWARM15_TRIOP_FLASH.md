# Fast-Ship PR Task: `Moissanite-Labs/kernels` — Unified Tri-Operator Inference Architecture, Exact Conservation Laws & 640-bit Boundary ECC
Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_tri_operator_inference`
Target repo: `Moissanite-Labs/kernels` (public org repo — fast-ship directly!).
Target folder: `studies/unified-tri-operator-inference-architecture/`
Branch: `studies/unified-tri-operator-inference-architecture`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) before drafting `README.md` or the PR body!
2. Fresh-clone `https://github.com/Moissanite-Labs/kernels.git` to `/tmp/ship_kernels_tri_operator` (depth 1). Create branch `studies/unified-tri-operator-inference-architecture` from `main`.
3. Copy ALL sealed code + docs into `studies/unified-tri-operator-inference-architecture/` (preserving `refs/graph_det_layer.py` so imports work identically, and renaming `SWARM_` / `SOP27_` prefixes cleanly!):
   - `refs/graph_det_layer.py`
   - `tri_operator_theory.py`, `tri_operator_inference.py`, `frsi_long_seq_operator.py`
   - `verify_tri_operator_independent.py`, `check_tri_operator_differential.py`, `verify_tri_operator_release.py`
   - `TRI_OPERATOR_RELATIONAL_SPEC.md`, `TRI_OPERATOR_RELATIONAL_ADDENDUM.md`, `TRI_OPERATOR_INDEPENDENT_AUDIT.md`
   - `SWARM_TRI_OPERATOR_REPORT.md` -> `TRI_OPERATOR_FINAL_REPORT.md`
   - `SOP27_WHY_PEEL_TRI_OPERATOR.md` -> `RECURSIVE_WHY_PEEL_TRI_OPERATOR.md`
   - Note: check `verify_tri_operator_release.py` — if it checks hardcoded filenames like `SWARM_TRI_OPERATOR_REPORT.md` or `SHA256SUMS.txt`, update its filename list cleanly to match the public filenames (or omit `verify_tri_operator_release.py` if it only wraps `SHA256SUMS.txt` and document running the 5 core scripts directly — verify ZERO broken paths or failures!).
4. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete exact findings: 65,536 binary events exact answer bits = 16 endpoint / 629 boundaries / 53,174 every position; exact boundary ECC optima = 630 detect-1 / 639 correct-1 / 640 correct-1+reject-2 verified on all 640 singles + 204,480 doubles; all 65,536 single words + 3,072 DAG + 876 path reads restored; explicit scope bounds on intact frames, stable KV rows & no-clipping).
5. Scrub EVERY staged file for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `SOP27`, `Track S`, `EXP-Q`, `Swarm #`, `SWARM_`, `KG-`, `CS-<digit>`, `AUDIT-`)
   - ZERO model/vendor/CLI names
   - ZERO em/en dashes (`—`, `–`) in prose/markdown
6. Run 3-mode verification on ALL staged executable Python scripts (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — confirm all runs RC=0, byte-identical stdout per script, `0 B` stderr, `PYCACHE=0`).
7. Generate `SHA256SUMS.txt` over all staged files (excluding itself) and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
8. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
9. Commit cleanly (standard repo identity, NO agent co-author trailers), push branch, open PR on `Moissanite-Labs/kernels` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_kernels_tri_operator`, and write receipt `<= 20L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_KERNELS_SWARM15_TRIOP_PR_RECEIPT.md` with PR URL, commit SHA, stdout SHA-256 digests, and run count!
