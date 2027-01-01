# Fast-Ship PR Task: `Moissanite-Labs/train` — Non-Normal Ratchet Theory of One-Way Active Channel Capacity Expansion
Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_mistral_expansion_ratchet_bridge`
Target repo: `Moissanite-Labs/train` (public org repo — fast-ship directly!).
Target folder: `studies/non-normal-ratchet-theory-of-capacity-expansion/`
Branch: `studies/non-normal-ratchet-theory-of-capacity-expansion`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) before drafting `README.md` or the PR body!
2. Read `EXPANSION_RATCHET_RECEIPT.md` in the source directory to get exact verified check counts, stdout SHA-256 digests, and theorem statements.
3. Fresh-clone `https://github.com/Moissanite-Labs/train.git` to `/tmp/ship_train_swarm24_expansion` (depth 1). Create branch `studies/non-normal-ratchet-theory-of-capacity-expansion` from `main`.
4. Copy ALL sealed files from `SHA256SUMS.txt` into `studies/non-normal-ratchet-theory-of-capacity-expansion/` (renaming `SOP27_` cleanly):
   - `verify_expansion_ratchet_theory.py`
   - `verify_expansion_ratchet_sim.py`
   - `verify_expansion_ratchet_independent.py`
   - `verify_expansion_ratchet_attacks.py`
   - `EXPANSION_NON_NORMAL_RATCHET_THEORY.md`
   - `EXPANSION_RATCHET_SIM_STUDY.md`
   - `SOP27_WHY_PEEL_EXPANSION_RATCHET.md` -> `RECURSIVE_WHY_PEEL_EXPANSION_RATCHET.md`
   (Omit `verify_expansion_ratchet_sim_output.txt` if redundant or keep only if referenced by a script; check references!)
5. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete exact findings: exact algebraic identity proving that one-way active channel capacity expansion `W_o[old,new]=0, W_o[new,old]=S` paired with anisotropic elastic melting / differential learning rate IS the block-triangular non-normal ratchet and bandpass dwell operator `det(I - A^T A) = (1 - r_old^2)(1 - r_new^2) - S^2 > 0`; explains both naive-freeze degradation and late-cosine birth tax as concrete operator-spectrum obstructions; verified across 4 exact stdlib Python scripts including 92 simulation checks, theory proofs, independent oracle, and adversarial attacks; explicit `NO_FORCED_LINK` boundaries between exact linearised dynamics and full nonlinear GPU training).
6. Scrub EVERY staged file (`.md` and `.py`) for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `SOP27`, `Track S`, `EXP-Q`, `Swarm #`, `SWARM_`, `KG-`, `CS-<digit>`, `AUDIT-`)
   - ZERO model/vendor/CLI names
   - ZERO em/en dashes (`—`, `–`) in prose/markdown
   - Update internal `.md` references to `SOP27_WHY_PEEL_EXPANSION_RATCHET.md` -> `RECURSIVE_WHY_PEEL_EXPANSION_RATCHET.md`.
7. Run 3-mode verification on ALL 4 Python scripts inside the staged folder (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — confirm all 12 runs RC=0, byte-identical stdout per script, `0 B` stderr, `PYCACHE=0`).
8. Generate `SHA256SUMS.txt` over all staged files (excluding itself) and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
9. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
10. Commit cleanly (standard repo identity, NO agent co-author trailers), push branch, open PR on `Moissanite-Labs/train` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_train_swarm24_expansion`, and write receipt `<= 20L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_TRAIN_SWARM24_EXPANSION_PR_RECEIPT.md` with PR URL, commit SHA, all 4 stdout SHA-256 digests, and check counts!
