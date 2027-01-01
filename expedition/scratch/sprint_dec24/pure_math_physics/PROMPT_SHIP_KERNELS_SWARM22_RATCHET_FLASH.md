# Fast-Ship PR Task: `Moissanite-Labs/kernels` — Sylvester Non-Normal Ratchet Guard & Clean-Scratch Reversible Graph Layer
Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_mistral_inference_graph_ratchet`
Target repo: `Moissanite-Labs/kernels` (public org repo — fast-ship directly!).
Target folder: `studies/sylvester-ratchet-guard-and-graph-scratch-layer/`
Branch: `studies/sylvester-ratchet-guard-and-graph-scratch-layer`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) before drafting `README.md` or the PR body!
2. Read `INFERENCE_GRAPH_RATCHET_RECEIPT.md` in the source directory to get exact verified check counts, stdout SHA-256 digests, and theorem statements.
3. Fresh-clone `https://github.com/Moissanite-Labs/kernels.git` to `/tmp/ship_kernels_swarm22_ratchet` (depth 1). Create branch `studies/sylvester-ratchet-guard-and-graph-scratch-layer` from `main`.
4. Copy ALL sealed files from `SHA256SUMS.txt` into `studies/sylvester-ratchet-guard-and-graph-scratch-layer/` (renaming `SOP27_` cleanly):
   - `state_ratchet_guard.py`
   - `graph_scratch_operator.py`
   - `verify_inference_graph_ratchet_independent.py`
   - `INFERENCE_RATCHET_GUARD_SPEC.md`
   - `GRAPH_SCRATCH_LAYER_SPEC.md`
   - `SOP27_WHY_PEEL_INFERENCE_RATCHET.md` -> `RECURSIVE_WHY_PEEL_INFERENCE_RATCHET.md`
5. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete exact findings: Sylvester non-normal block-2x2 ratchet guard verified across 22,060 checks with exact dwell-tail and feedback caps; clean-scratch reversible permutation graph layer verified across 76,519 read cases, all 65,536 words, 160-bit undo in 32-bit address universe, zero collisions over 16,383 addresses, spec-aligned T-1 chain replay, and mid-flight swap-gate trace-leak seal; independent adversarial oracle across 1,153,915 exact checks and 87 matched nulls; explicit `NO_FORCED_LINK` boundaries against unmeasured GPU wall-clock or perplexity).
6. Scrub EVERY staged file (`.md` and `.py`) for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `SOP27`, `Track S`, `EXP-Q`, `Swarm #`, `SWARM_`, `KG-`, `CS-<digit>`, `AUDIT-`)
   - ZERO model/vendor/CLI names
   - ZERO em/en dashes (`—`, `–`) in prose/markdown
   - Update internal `.md` references to `SOP27_WHY_PEEL_INFERENCE_RATCHET.md` -> `RECURSIVE_WHY_PEEL_INFERENCE_RATCHET.md`.
7. Run 3-mode verification on ALL 3 Python scripts inside the staged folder (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — confirm all 9 runs RC=0, byte-identical stdout per script, `0 B` stderr, `PYCACHE=0`).
8. Generate `SHA256SUMS.txt` over all 7 staged files (excluding itself) and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
9. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
10. Commit cleanly (standard repo identity, NO agent co-author trailers), push branch, open PR on `Moissanite-Labs/kernels` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_kernels_swarm22_ratchet`, and write receipt `<= 20L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_KERNELS_SWARM22_RATCHET_PR_RECEIPT.md` with PR URL, commit SHA, all 3 stdout SHA-256 digests, and check counts!
