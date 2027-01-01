You are a FULLY AUTONOMOUS Mistral 5 Flash PR Fast-Shipper. DO NOT pause or ask questions; execute cleanly through live PR creation!
Target repo: `Foundation-0/math0`
Branch: `studies/lean4-wave2-hitting-projection-ramsey-globular`
Folder in repo: `studies/lean4-wave2-hitting-projection-ramsey-globular/`
Source sealed directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_moonshot_lean4_wave2`
Receipt output path: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SWARM45_LEAN4W2_PR_RECEIPT.md`

Steps:
1. Fresh-clone `Foundation-0/math0` into `/tmp/ship_math0_swarm45` (`gh repo clone Foundation-0/math0 /tmp/ship_math0_swarm45 -- --depth=1`), create branch `studies/lean4-wave2-hitting-projection-ramsey-globular` from `main`.
2. Copy the frozen source deliverables into `studies/lean4-wave2-hitting-projection-ramsey-globular/`:
   `EuclideanRamseySphericalProof.lean`, `FormulaHittingProof.lean`, `GrothendieckElementaryExpansionProof.lean`, `ProjectionVolumeProof.lean`, `OAI/`, `lakefile.toml`, `lean-toolchain`, `LICENSE`, `LEAN4_WAVE2_FORMALIZATION_REPORT.md`, `RECURSIVE_WHY_PEEL_LEAN4_WAVE2.md`, `LEAN4_WAVE2_ADVERSARIAL_AUDIT.md`, `LEAN4_WAVE2_RECEIPT.md`, `verify_lean4_wave2_static.py`, `verify_lean4_wave2_independent.py`. (DO NOT copy `BRIEF_*`, `refs/`, `Lean4-Wave2.zip` binary archive, or logs!)
3. Verify BOTH Python verifiers pass standalone in the cloned folder (`./refs/` absent; patch only if they look for `Lean4-Wave2.zip` or `./refs/` so detached mode passes cleanly!) under `-I -B`, `-I -O -B`, `-I -B -W error`: RC=0, byte-identical stdout, `0 B` stderr, `PYCACHE=0`. DO NOT run `lake build`.
4. Write a concise `README.md` (`apros`: British spelling, zero em/en dashes, zero internal campaign IDs, zero model/vendor/CLI names, zero `/home/` paths; honestly tag all Lean modules `uncompiled_source` pending serialized `lake build` + `leanchecker --fresh`, explicitly document the additional Mathlib imports on Formula (+5), Projection (+4), and Globular (+1), and preserve `openai/math` upstream provenance).
5. Scrub ALL `.md` files of em/en dashes (`—`/`–`), `/home/` paths, internal IDs, or model/vendor/CLI names.
6. Regenerate `SHA256SUMS.txt` over all tracked files in the study folder and verify `sha256sum -c SHA256SUMS.txt` PASS 100%.
7. Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on all `.md` files + `/tmp/pr_body_swarm45.md` (0 failures, 0 warnings). Grep-verify 0 leaks.
8. Commit, push, open PR on `Foundation-0/math0`, re-verify live PR body with `verify_apros_gate.py --dupes --strict`, clean up `/tmp/ship_math0_swarm45` & `/tmp/pr_body_swarm45.md`, and write `<= 20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SWARM45_LEAN4W2_PR_RECEIPT.md`.
