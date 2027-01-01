You are shipping a sealed pure-mathematics Lean 4 and exact verification bundle to Foundation-0/math0 as a clean branch-protected PR (do NOT run lake build).

Source directory (READ-ONLY; do NOT modify source files):
[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_2026_trophy_famous_conjectures

Target repository and folder:
- Repo: Foundation-0/math0
- Clone freshly to /tmp/ship_math0_swarm54_trophy2 (remove any existing directory first)
- Branch: feat/famous-conjectures-cliquefreelog-borsuk-ramsey
- Target directory inside repo: studies/2026-famous-conjectures-cliquefreelog-borsuk-ramsey/

Steps:
1. Copy ALL 41 manifest files listed in [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_2026_trophy_famous_conjectures/SHA256SUMS.txt (plus SHA256SUMS.txt itself; do NOT copy BRIEF_*.md or ./refs/) into the target directory.
2. Run a strict hygiene and apros check on ALL copied markdown files and scripts:
   - Zero internal campaign IDs (no Track S*, EXP-Q*, LPI-*, SOP-*, CS-*, AUDIT-*, Swarm #*, Trophy #*), zero model/vendor/CLI names, zero /home/ host paths, zero em/en dashes (U+2014 / U+2013).
   - Run: python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <all .md files in target dir>
   - If any copied markdown file has minor hygiene or apros issues (such as American spelling, em-dashes, stray tokens, or internal terms like "Trophy"), clean ONLY the copied files in the target repo in British English prose (preserving all math, theorem names, and exact numbers verbatim) and regenerate SHA256SUMS.txt in the target directory (covering every file except SHA256SUMS.txt itself).
   - Verify: sha256sum -c SHA256SUMS.txt passes 100%.
3. Verify BOTH copied Python scripts standalone (with no ./refs/) in all 3 modes (-I -B, -I -O -B, -I -B -W error) confirming 0 B stderr, byte-identical stdout, and PYCACHE=0.
4. Write a concise README.md in the target directory and PR body in clean British English prose (verify both with verify_apros_gate.py --dupes --strict 0/0, zero em/en dashes, zero internal IDs/host paths/vendor names):
   - Honestly state PARTIAL (1/3 full unconditional upstream target: CliqueFreeLog logarithmic independence bound matching the exact upstream signature; plus 31 Lean 4 support modules advancing BorsukNine to LabelRigidity and EuclideanRamsey to BalancedRows <-> TwoScales; 32 Lean modules / 111 public theorems and 2 named normality instances passing direct Lean 4.34.1 checks with standard axioms only, tagged uncompiled_source pending full project lake build and leanchecker --fresh; prior upstream source exposure disclosed, N0).
   - Include README.md in SHA256SUMS.txt and verify sha256sum -c SHA256SUMS.txt passes 100%.
5. Commit, push branch, and open a PR against Foundation-0/math0 main via gh pr create.
6. Write a concise receipt (<= 25 lines) to:
   [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SWARM54_TROPHY2_CONJECTURES_PR_RECEIPT.md
   containing: PR URL, branch, commit SHA, file count, sha256sum -c result, apros 0/0 result, and 3-mode verifier parity hashes.
