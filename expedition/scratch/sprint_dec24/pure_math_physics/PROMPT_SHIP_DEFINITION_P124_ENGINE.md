You are shipping a sealed pure-mathematics Lean 4 and exact verification bundle (The Shared P1+P2+P4 Master Cluster-Collapse Engine: Graded Block-Schur Coercivity, Modular Contraction, Discrete Concavity, Dyson RSB Transfer, and Sharp NO_FORCED_LINK Obstructions) to [REDACTED_SECRET:private_org_ref] as a clean branch-protected PR (do NOT run lake build).

Source directory (READ-ONLY; do NOT modify source files):
[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/p1_p2_p4_master_engine_neon_swarm

Target repository and folder:
- Repo: [REDACTED_SECRET:private_org_ref]
- Clone freshly to /tmp/ship_definition_p124_master_engine (remove any existing directory first)
- Branch: feat/p124-master-engine-cluster-collapse
- Target directory inside repo: studies/2026-p124-master-engine-cluster-collapse/

Steps:
1. Copy ALL 14 manifest files listed in [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/p1_p2_p4_master_engine_neon_swarm/SHA256SUMS.txt (plus SHA256SUMS.txt itself; do NOT copy BRIEF_*.md or ./refs/) into the target directory.
2. Run strict hygiene and apros checks on ALL copied markdown files and scripts:
   - Zero internal campaign IDs (no Track S*, EXP-Q*, LPI-*, SOP-*, CS-*, AUDIT-*, Swarm #*, Trophy #*), zero model/vendor/CLI names, zero /home/ host paths, zero em/en dashes (U+2014 / U+2013).
   - Run: python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <all .md files in target dir>
   - If any copied markdown file has minor hygiene/apros issues (such as stray host paths in FINDINGS.md or American spelling), clean ONLY the copied files in the target repo in clean British English prose (preserving all math, theorem names, and exact numbers verbatim) and regenerate SHA256SUMS.txt covering every file except SHA256SUMS.txt itself.
   - Verify: sha256sum -c SHA256SUMS.txt passes 100%.
3. Verify ALL FOUR copied Python verifier scripts standalone (with no ./refs/) in all 3 modes (-I -B, -I -O -B, -I -B -W error) confirming 0 B stderr, byte-identical stdout per script, and PYCACHE=0.
4. Run a quick direct standalone Lean check on copied P124MasterEngine.lean (`lean P124MasterEngine.lean`) confirming exit code 0 (imports Std only; do NOT run lake build).
5. Write a concise README.md in the target directory and PR body in clean British English prose (verify BOTH with verify_apros_gate.py --dupes --strict 0/0, zero em/en dashes, zero internal IDs/host paths/vendor names):
   - Summarise the unified bare-operator engine: 1,356-line standalone Lean 4 module P124MasterEngine.lean (74 public theorems + 1 private, import Std only, zero sorry/admit/axiom/native_decide, standard foundations only with 2 zero-axiom theorems), 60,059 total exact integer/Fraction checks across 4 zero-shared-code standalone verifiers (master 31,147 + arithmetic 16,537 + PDE/spin-glass 7,579 + motives/walls 4,796).
   - Highlight the core upgrades: Joint Modular Contraction Envelope (L1 k-fold blowup cut from 2^k to O(k), L_0+2kG), Discrete Concavity of truncatedIndex (1-step plateau -> zero tail), Graded 2-stage HierBlock2 identity (unifying indefinite Hodge-Riemann boost and definite Hessian floor gamma_Sch = ab/(a+b+at) beating Gershgorin), universal >2x Dyson vs 1D KAS margin gain, CAT(0) binary cone-tree Bessel/Schur coercivity, Weissman rank-integrality Galois-fixed collapse (eps < 1/4), and exact NO_FORCED_LINK walls (4-spin RSB non-ultrametricity, Z/4Z ring, P5 viscous shear 2^(-k^2), Chopra ST_{omega^2} ATR_0 wall, PolySatElim 2^k prime-implicate blowup, Witt superadditive tower wall; honest scope: global Millennium conjectures and AdelicModel.nonempty remain open/conditional).
   - Include README.md in SHA256SUMS.txt and verify sha256sum -c SHA256SUMS.txt passes 100%.
6. Commit, push branch, and open a PR against [REDACTED_SECRET:private_org_ref] main via gh pr create.
7. Write a concise receipt (<= 25 lines) to:
   [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_DEFINITION_P124_MASTER_ENGINE_PR_RECEIPT.md
   containing: PR URL, branch, commit SHA, file count, direct lean exit status, sha256sum -c result, apros 0/0 result, and 3-mode verifier parity hashes.
