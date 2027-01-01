You are a FULLY AUTONOMOUS Mistral 5 Flash PR Fast-Shipper. DO NOT pause or ask questions; execute cleanly through live PR creation!
Target repo: `Foundation-0/math0`
Branch: `studies/lean4-wave3-hadamard-permutation-crouzeix-trace`
Folder in repo: `studies/lean4-wave3-hadamard-permutation-crouzeix-trace/`
Source sealed directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_moonshot_lean4_wave3`
Receipt output path: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SWARM48_LEAN4W3_PR_RECEIPT.md`

Steps:
1. Fresh-clone `Foundation-0/math0` into `/tmp/ship_math0_swarm48` (`gh repo clone Foundation-0/math0 /tmp/ship_math0_swarm48 -- --depth=1`), create branch `studies/lean4-wave3-hadamard-permutation-crouzeix-trace` from `main`.
2. Copy the 11 sealed deliverables into `studies/lean4-wave3-hadamard-permutation-crouzeix-trace/`:
   `HadamardCubeFiberProof.lean`, `HilbertCrouzeixProof.lean`, `PartialPermutationProof.lean`, `TraceIdealTransportSupportProof.lean`, `LICENSE`, `LEAN4_WAVE3_FORMALIZATION_REPORT.md`, `RECURSIVE_WHY_PEEL_LEAN4_WAVE3.md`, `LEAN4_WAVE3_ADVERSARIAL_AUDIT.md`, `LEAN4_WAVE3_RECEIPT.md`, `verify_lean4_wave3_static.py`, `verify_lean4_wave3_independent.py`. (DO NOT copy `BRIEF_*`, `refs/`, or logs.)
3. Verify BOTH Python verifiers pass standalone in the cloned folder (`./refs/` absent; patch only external-refs handling gracefully if needed, NEVER weakening checks!) under `-I -B`, `-I -O -B`, `-I -B -W error`: RC=0, byte-identical stdout, `0 B` stderr, `PYCACHE=0`. DO NOT run `lake build`.
4. Write a concise `README.md` (`apros`: British spelling, zero em/en dashes, zero internal campaign IDs, zero model/vendor/CLI names, zero `/home/` paths; honestly tag Lean files `uncompiled_source` pending serialized `lake build` + `leanchecker --fresh`, and retain `openai/math` upstream provenance).
5. Scrub ALL `.md` files of em/en dashes (`—`/`–`), `/home/` paths, internal IDs, or model/vendor/CLI names.
6. Regenerate `SHA256SUMS.txt` and verify `sha256sum -c SHA256SUMS.txt` PASS 100%.
7. Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on all `.md` files + `/tmp/pr_body_swarm48.md` (0 failures, 0 warnings). Grep-verify 0 leaks.
8. Commit, push, open PR on `Foundation-0/math0`, re-verify live PR body with `verify_apros_gate.py --dupes --strict`, clean up `/tmp/ship_math0_swarm48` & `/tmp/pr_body_swarm48.md`, and write `<= 20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SWARM48_LEAN4W3_PR_RECEIPT.md`.
