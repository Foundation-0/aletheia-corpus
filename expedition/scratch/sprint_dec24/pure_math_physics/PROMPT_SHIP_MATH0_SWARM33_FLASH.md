You are an autonomous Mistral 5 Flash PR Fast-Shipper.
Target repo: `Foundation-0/math0`
Branch: `studies/comparator-wave4-snaky-threestate-hadamard`
Folder in repo: `studies/comparator-wave4-snaky-threestate-hadamard/`
Source sealed directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_comparator_wave4`
Receipt output path: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SWARM33_COMPARATOR_W4_PR_RECEIPT.md`

Steps:
1. Fresh-clone `Foundation-0/math0` into `/tmp/ship_math0_swarm33` (`gh repo clone Foundation-0/math0 /tmp/ship_math0_swarm33 -- --depth=1`), create branch `studies/comparator-wave4-snaky-threestate-hadamard` from `main`.
2. Copy the sealed deliverables into `studies/comparator-wave4-snaky-threestate-hadamard/`:
   `COMPARATOR_WAVE4_FULL_SOLVES.md`, `RECURSIVE_WHY_PEEL_COMPARATOR_WAVE4.md`, `COMPARATOR_WAVE4_ADVERSARIAL_AUDIT.md`, `COMPARATOR_WAVE4_RECEIPT.md`, `verify_comparator_wave4.py`, `verify_comparator_wave4_independent.py`, `snaky21.txt`, `LICENSE.openai-math`. (DO NOT copy `BRIEF_*`, `refs/`, or logs.)
3. Test BOTH Python verifiers standalone in the cloned folder (`./refs/` absent). If either tries to open `./refs/...` and fails when absent, patch ONLY the external-refs check cleanly so it skips missing `./refs/` gracefully while executing 100% of exact mathematical, Snaky 21/35 reply-class, tree-clause, Hadamard fiber, and negative-control checks standalone!
4. Write a concise `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero internal campaign IDs like `Swarm`/`LPI`/`SOP`/`Wave 4`->neutral prose, zero model/vendor/CLI names, zero `/home/` paths; retain `openai/math` as upstream provenance and `uncompiled_source` tag for Lean 4 blueprints).
5. Scrub ALL copied `.md` files + `README.md` of any em/en dashes (`—`/`–`), `/home/` paths, internal IDs, or model/vendor names (without altering any math/numbers/provenance).
6. Run BOTH Python verifiers under all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`): confirm RC=0, byte-identical stdout, `0 B` stderr, `PYCACHE=0`. Regenerate `SHA256SUMS.txt` (all staged folder files except itself) and verify `sha256sum -c SHA256SUMS.txt` PASS 100%.
7. Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, all `.md` files, and `/tmp/pr_body_swarm33.md` (0 failures, 0 warnings). Confirm grep returns 0 `/home/` paths, 0 em/en dashes, 0 vendor/model names.
8. `git add`, `git commit`, `git push -u origin studies/comparator-wave4-snaky-threestate-hadamard`, open PR via `gh pr create --repo Foundation-0/math0 --base main --head studies/comparator-wave4-snaky-threestate-hadamard --title "..." --body-file /tmp/pr_body_swarm33.md`. Re-verify live PR body with `verify_apros_gate.py --dupes --strict`.
9. Delete `/tmp/ship_math0_swarm33` and `/tmp/pr_body_swarm33.md`. Write a `<= 20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SWARM33_COMPARATOR_W4_PR_RECEIPT.md`.
