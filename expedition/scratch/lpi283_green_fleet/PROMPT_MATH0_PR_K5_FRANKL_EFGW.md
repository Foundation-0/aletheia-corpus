You are packaging three already-verified pure-mathematics results into a clean public pull request on `Foundation-0/math0` (do NOT touch `site/` — a teammate is actively reworking the site).

### Scope & Git Hygiene
1. Repository: `[REDACTED_SECRET:unix_home_path]/Projects/math0`.
2. First run `git fetch origin` and inspect `origin/main` and existing directory layout in `[REDACTED_SECRET:unix_home_path]/Projects/math0` (and check open PRs #309 and #310 ONLY via local git branches or `gh pr view 309 --json files` / `gh pr view 310 --json files` so we follow the exact repository conventions and don't collide with PRs #309 or #310!).
3. **DO NOT modify the current branch `palomar/all-r-fcq`!** Create an isolated git worktree off `origin/main`, e.g.:
   `git worktree add /tmp/math0_pr_green_fleet -b feat/odd-girth-k5-frankl-efgw origin/main`
   Do all your edits, tests, commits, and pushes inside `/tmp/math0_pr_green_fleet`, and remove the worktree cleanly (`git worktree remove /tmp/math0_pr_green_fleet`) ONLY AFTER pushing & opening the PR.
4. **DO NOT touch `site/` or any website files!**

### Three Verified Artifacts to Package (Check & Clean Every Header!)
1. **Odd girth >= 11 bipartite deletion (`k = 5`, $D_2(G) \le N^2/121$):**
   - Source files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/erdos23_k5/`:
     - `ERDOS23_K5_CERT.json` (exact rational certificate, 200 KB)
     - `verify_erdos23_k5_4col.py` (exact verifier; verify whether renaming or keeping CLI clean makes sense — keep exact verification logic intact and ensure 3-mode R4 parity!)
     - `audit_r1/independent_verify_k5.py` (optional zero-shared-code independent verifier, if clean and self-contained!)
     - `REPORT_LPI283_G1_ERDOS23_K5.md` -> rewrite/distill into a clean `README.md` for this subdirectory following `apros`!
2. **Union-Closed Sets Frontier (`27/55` and `23/47` for pairs of 3-sets):**
   - Source files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/frankl_frontier/`:
     - `FranklFrontierBounds.lean` (Lean 4.37.1, zero `sorry`)
     - `verify_frankl_frontier.py` (1,490 checks, 15/15 tampers)
     - `REPORT_LPI283_G3_FRANKL.md` -> clean `README.md` (note: fix the empty-set fibre slip noted in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/RECEIPT_POST2.md` — use the enumeration argument, not adding empty set to an L-closed fibre!).
3. **Square Energy of Cones and Joins (EFGW $s^- \ge n$ for non-dominating joins):**
   - Source files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/efgw_square_energy/`:
     - `SquareEnergyConesJoins.lean` (Lean 4.36.0, zero `sorry`)
     - `verify_efgw_cones_joins.py` (35,576 checks, 12/12 tampers)
     - `REPORT_LPI283_G4_EFGW.md` -> clean `README.md`.

### Mandatory Cleaning & Verification Before Commit/Push
1. **Read `apros`** (`[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `references/clean-writing.md`) before writing the `README.md` files and PR description: British English, crisp technical voice, **ZERO em dashes (`—`, U+2014)** and **ZERO en dashes (`–`, U+2013)**.
2. **Strip ALL internal IDs & host paths from every packaged `.py`, `.lean`, `.md`, and `.json` file!** Specifically check and remove any `LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `Track S*`, `AUDIT-*`, `G1-R2`, `G3-R2`, `G4`, `[REDACTED_SECRET:unix_home_path]`, `shahid`, or scratch path references in header comments, docstrings, or JSON metadata!
   - IMPORTANT: Do NOT alter the mathematical data in `ERDOS23_K5_CERT.json` (only check if any metadata string leaks an internal ID/path; if `ERDOS23_K5_CERT.json` is already 100% clean, keep its exact byte-for-byte SHA-256 `9486070a64a341defddc8e3dd96d457e83449d86e7f29a1ad37bd7678309179a` intact!).
3. **Re-run ALL verifications on the cleaned packaged files inside `/tmp/math0_pr_green_fleet`:**
   - All Python verifiers in 3-mode R4 (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) — confirm ALL PASS and bit-identical stdout SHA-256 across all 3 modes, with zero `__pycache__`!
   - Compile `FranklFrontierBounds.lean` and `SquareEnergyConesJoins.lean` with Lean (`lean` via elan/installed toolchains, confirming `rc=0` and `0 sorry` and empty axioms `#print axioms` where applicable!).
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py` on all newly added directories/files — must exit `0` (`home=[] id=[] priv=[] dash=0 pyc=0`)!
4. **Commit, push, and open PR on `Foundation-0/math0`:**
   - Push branch `feat/odd-girth-k5-frankl-efgw` to `origin`.
   - Open a clean, `apros`-polished PR against `main` via `gh pr create` with exact verification receipts, Lean versions, R4 hashes, and honest novelty/scope notes (`k=5` provisional, Frankl & EFGW with Zhang 2024 / Wójcik citations clearly distinguished).
   - Remove the temporary worktree `/tmp/math0_pr_green_fleet` cleanly after pushing.
5. **Write Receipt (<=20 lines):**
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/RECEIPT_MATH0_PR_GREEN_FLEET.md` with PR URL, commit SHA, packaged file list + SHA-256s, 3-mode R4 + Lean results, and hygiene `0/0/0/0` confirmation.
