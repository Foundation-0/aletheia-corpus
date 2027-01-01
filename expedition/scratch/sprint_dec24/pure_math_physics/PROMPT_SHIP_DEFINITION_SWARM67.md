You are shipping a sealed pure-mathematics Lean 4 and exact verification bundle (Martin H. Weissman's Deconstructed Fields digestion x Two-Operation I_1 Equivalence Adversarial Audit & Lean 4 Formalization) to [REDACTED_SECRET:private_org_ref] as a clean branch-protected PR (do NOT run lake build).

Source directory (READ-ONLY; do NOT modify source files):
[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_weissman_deconstructed_fields_i1

Target repository and folder:
- Repo: [REDACTED_SECRET:private_org_ref]
- Clone freshly to /tmp/ship_definition_swarm67_weissman_i1 (remove any existing directory first)
- Branch: feat/weissman-deconstructed-fields-two-op-i1-actor
- Target directory inside repo: studies/2026-weissman-deconstructed-fields-two-op-i1-actor/

Steps:
1. Copy ALL 7 manifest files listed in [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_weissman_deconstructed_fields_i1/SHA256SUMS.txt (plus SHA256SUMS.txt itself; do NOT copy BRIEF_*.md or ./refs/) into the target directory.
2. Run strict hygiene and apros checks on ALL copied markdown files and scripts:
   - Zero internal campaign IDs (no Track S*, EXP-Q*, LPI-*, SOP-*, CS-*, AUDIT-*, Swarm #*, Trophy #*), zero model/vendor/CLI names, zero /home/ host paths, zero em/en dashes (U+2014 / U+2013).
   - Run: python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <all .md files in target dir>
   - If any copied markdown file has minor hygiene or apros issues (American spelling, em-dashes, stray tokens), clean ONLY the copied files in the target repo in clean British English prose (preserving all math, theorem names, and exact numbers verbatim) and regenerate SHA256SUMS.txt covering every file except SHA256SUMS.txt itself.
   - Verify: sha256sum -c SHA256SUMS.txt passes 100%.
3. Verify BOTH copied Python scripts standalone (no ./refs/) in all 3 modes (-I -B, -I -O -B, -I -B -W error) confirming 0 B stderr, byte-identical stdout, and PYCACHE=0.
4. Write a concise README.md in the target directory and a PR body in clean British English prose (verify both with verify_apros_gate.py --dupes --strict 0/0, zero em/en dashes, zero internal IDs/host paths/vendor names):
   - Summarize both parts: (a) full chapter-by-chapter cross-check of Weissman's Deconstructed Fields against [REDACTED_SECRET:private_org_ref]'s four-layer stack, including exact matrix-loss and independent tensor bounds (sharp two-site floor 3/8, countable smooth witnesses, strict NO_FORCED_LINK); and (b) full adversarial proof audit and 872-line standalone Lean 4 formalisation (TwoOpRelationActor.lean, 140 dependency probes using standard foundations only, zero sorry/custom axioms) of the Two-Operation I_1 Equivalence (NOR + relational composition + J(M)=M -> identity, transpose, sharp |D|=lambda equality, transitive repair via unordered pairs with repetition, and full-algebra colouring obstruction; no consistency claim).
   - Include README.md in SHA256SUMS.txt and verify sha256sum -c SHA256SUMS.txt passes 100%.
5. Commit, push branch, and open a PR against [REDACTED_SECRET:private_org_ref] main via gh pr create.
6. Write a concise receipt (<= 25 lines) to:
   [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_DEFINITION_SWARM67_WEISSMAN_I1_PR_RECEIPT.md
   containing: PR URL, branch, commit SHA, file count, sha256sum -c result, apros 0/0 result, and 3-mode verifier parity hashes.
