You are an autonomous Mistral 5 Flash PR Fast-Shipper.
Target repo: `Moissanite-Labs/train`
Branch: `studies/enuminous-cayley-woodbury-finetune`
Folder in repo: `studies/enuminous-cayley-woodbury-finetune/`
Source sealed directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_moonshot_enuminous_finetune`
Receipt output path: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_TRAIN_SWARM46_ENUMINOUS_PR_RECEIPT.md`

Steps:
1. Fresh-clone `Moissanite-Labs/train` into `/tmp/ship_train_swarm46` (`gh repo clone Moissanite-Labs/train /tmp/ship_train_swarm46 -- --depth=1`), create branch `studies/enuminous-cayley-woodbury-finetune` from `main`.
2. Copy the 8 sealed deliverables into `studies/enuminous-cayley-woodbury-finetune/`:
   `ENUMINOUS_MODEL_FINETUNE_THEORY.md`, `ENUMINOUS_OPERATOR_EXCAVATION.md`, `RECURSIVE_WHY_PEEL_ENUMINOUS_FINETUNE.md`, `ENUMINOUS_FINETUNE_ADVERSARIAL_AUDIT.md`, `ENUMINOUS_FINETUNE_RECEIPT.md`, `enuminous_finetune_spec.py`, `verify_enuminous_finetune.py`, `verify_enuminous_finetune_independent.py`. (DO NOT copy `BRIEF_*`, `refs/`, or logs.)
3. Verify ALL Python scripts (`enuminous_finetune_spec.py` if runnable/importable + BOTH `verify_enuminous_finetune.py` and `verify_enuminous_finetune_independent.py`) pass standalone in the cloned folder (`./refs/` absent; patch only external-refs check gracefully if needed, NEVER altering math assertions!) under `-I -B`, `-I -O -B`, `-I -B -W error`: RC=0, byte-identical stdout, `0 B` stderr, `PYCACHE=0`.
4. Write a concise `README.md` (`apros`: British spelling, zero em/en dashes, zero internal campaign IDs, zero model/vendor/CLI names, zero `/home/` paths; preserve strict `NO_FORCED_LINK` and note exact CPU verification with GPU benchmark queued).
5. Scrub ALL `.md` files of em/en dashes (`—`/`–`), `/home/` paths, internal IDs, or model/vendor/CLI names.
6. Regenerate `SHA256SUMS.txt` and verify `sha256sum -c SHA256SUMS.txt` PASS 100%.
7. Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on all `.md` files + `/tmp/pr_body_swarm46.md` (0 failures, 0 warnings). Grep-verify 0 leaks.
8. Commit, push, open PR on `Moissanite-Labs/train`, re-verify live PR body with `verify_apros_gate.py --dupes --strict`, clean up `/tmp/ship_train_swarm46` & `/tmp/pr_body_swarm46.md`, and write `<= 20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_TRAIN_SWARM46_ENUMINOUS_PR_RECEIPT.md`.
