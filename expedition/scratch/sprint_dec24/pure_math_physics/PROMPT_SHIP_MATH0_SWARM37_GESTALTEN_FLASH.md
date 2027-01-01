You are an autonomous Mistral 5 Flash PR Fast-Shipper.
Target repo: `Foundation-0/math0`
Branch: `studies/integral-spectral-gestalten-synthesis`
Folder in repo: `studies/integral-spectral-gestalten-synthesis/`
Source sealed directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_moonshot_integral_spectral_gestalten`
Receipt output path: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SWARM37_GESTALTEN_PR_RECEIPT.md`

Steps:
1. Fresh-clone `Foundation-0/math0` into `/tmp/ship_math0_swarm37` (`gh repo clone Foundation-0/math0 /tmp/ship_math0_swarm37 -- --depth=1`), create branch `studies/integral-spectral-gestalten-synthesis` from `main`.
2. Copy the 6 sealed deliverables into `studies/integral-spectral-gestalten-synthesis/`:
   `INTEGRAL_SPECTRAL_GESTALTEN_SYNTHESIS.md`, `RECURSIVE_WHY_PEEL_GESTALTEN_SYNTHESIS.md`, `INTEGRAL_SPECTRAL_GESTALTEN_AUDIT.md`, `GESTALTEN_SYNTHESIS_RECEIPT.md`, `verify_integral_spectral_gestalten.py`, `verify_integral_spectral_gestalten_independent.py`. (DO NOT copy `BRIEF_*`, `refs/`, or logs.)
3. Test BOTH Python verifiers standalone in the cloned folder (`./refs/` absent). If either tries to open `./refs/...` and fails when absent, patch ONLY the external-refs check cleanly so it skips missing `./refs/` gracefully while executing 100% of exact mathematical & mutation checks standalone!
4. Write a concise `README.md` (`apros`: British spelling, zero em/en dashes, zero internal campaign IDs, zero model/vendor/CLI names, zero `/home/` paths; retain `openai/math` as upstream provenance and preserve strict `NO_FORCED_LINK`).
5. Scrub ALL `.md` files of em/en dashes (`—`/`–`), `/home/` paths, internal IDs, or model/vendor names.
6. Run BOTH Python verifiers under `-I -B`, `-I -O -B`, `-I -B -W error`: RC=0, byte-identical stdout, `0 B` stderr, `PYCACHE=0`. Regenerate `SHA256SUMS.txt` and verify `sha256sum -c SHA256SUMS.txt` PASS 100%.
7. Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on all `.md` files + `/tmp/pr_body_swarm37.md` (0 failures, 0 warnings). Grep-verify 0 leaks.
8. Commit, push, open PR on `Foundation-0/math0`, re-verify live PR body with `verify_apros_gate.py --dupes --strict`, clean up `/tmp/ship_math0_swarm37` & `/tmp/pr_body_swarm37.md`, and write `<= 20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SWARM37_GESTALTEN_PR_RECEIPT.md`.
