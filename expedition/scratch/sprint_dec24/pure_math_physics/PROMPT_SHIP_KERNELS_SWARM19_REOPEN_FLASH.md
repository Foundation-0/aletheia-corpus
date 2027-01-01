# Fast-Ship PR Task: `Moissanite-Labs/kernels` — Reopened Class-A Operator Prototypes (Non-Normal Feedback/Bandpass/Symplectic J4 & Passive DtN/Reversible Gates)
Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_mistral_lpi464_reopen_prototypes`
Target repo: `Moissanite-Labs/kernels` (public org repo — fast-ship directly!).
Target folder: `studies/reopened-non-normal-feedback-dtn-gates/`
Branch: `studies/reopened-non-normal-feedback-dtn-gates`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) before drafting `README.md` or the PR body!
2. Fresh-clone `https://github.com/Moissanite-Labs/kernels.git` to `/tmp/ship_kernels_reopen_prototypes` (depth 1). Create branch `studies/reopened-non-normal-feedback-dtn-gates` from `main`.
3. Copy ALL 7 core sealed files into `studies/reopened-non-normal-feedback-dtn-gates/` (renaming `SOP27_` to clean public naming!):
   - `reopen_feedback_and_bandpass_proto.py`
   - `REOPEN_FEEDBACK_BANDPASS_DESIGN.md`
   - `reopen_passive_dtn_and_gates_proto.py`
   - `REOPEN_PASSIVE_DTN_GATES_DESIGN.md`
   - `verify_reopen_prototypes_independent.py`
   - `REOPEN_PROTOTYPES_INDEPENDENT_AUDIT.md`
   - `SOP27_WHY_PEEL_REOPEN_PROTOTYPES.md` -> `RECURSIVE_WHY_PEEL_REOPEN_PROTOTYPES.md`
4. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete exact check counts & honest Stage-1 scope: `2,957` exact checks for non-normal feedback/bandpass/symplectic lift, `869` exact checks for passive graph-Laplacian DtN `det=1/48` + beat-mixing XOR + `B=2<C=4` FSM + clean-scratch reversible gates, plus 0-shared-code independent oracle!).
5. Scrub EVERY staged file for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `SOP27`, `Track S`, `EXP-Q`, `Swarm #`, `KG-`, `CS-<digit>`, `AUDIT-`)
   - ZERO model/vendor/CLI names (retain `openai/math` ONLY as upstream provenance if referenced)
   - ZERO em/en dashes (`—`, `–`) in prose/markdown
   - Update any internal references to `SOP27_WHY_PEEL_REOPEN_PROTOTYPES.md` -> `RECURSIVE_WHY_PEEL_REOPEN_PROTOTYPES.md` in the `.md` files!
6. Run 3-mode verification on ALL 3 Python scripts inside the staged folder (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — confirm all 9 runs RC=0, byte-identical stdout per script, `0 B` stderr, `PYCACHE=0`).
7. Generate `SHA256SUMS.txt` over all 8 staged files (excluding itself) and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
8. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
9. Commit cleanly (standard repo identity, NO agent co-author trailers), push branch, open PR on `Moissanite-Labs/kernels` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_kernels_reopen_prototypes`, and write receipt `<= 20L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_KERNELS_SWARM19_REOPEN_PR_RECEIPT.md` with PR URL, commit SHA, all 3 stdout SHA-256 digests, and check counts!
