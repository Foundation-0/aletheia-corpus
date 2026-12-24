You are a strict Lean 4.36.0 & exact-arithmetic Python verifier and PR staging engineer for `Foundation-0/math0`.

### Mission: Independently Verify and Locally Stage TWO Pure-`Init` Lean 4.36.0 Theorems from Wave 10
Verify both papers below from scratch on this machine (do NOT trust prior claims — run every check yourself!), stage each as a separate clean local git commit ON DISK under `$HOME/Projects/expedition/scratch/pr_stage/` (NEVER `/tmp`!), and **DO NOT push or open PRs**.

#### Item 1 — Exact Eight-Row Bipartite Ramsey Multiplicity ($M_8(n,t)$ for all $n \ge 8, t \ge 2$)
- Source Lean file: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud1_w10_bipartite_ramsey_general/PART1_LEAN.md`
- Source Python + summary: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud1_w10_bipartite_ramsey_general/PART2_PY.md`
- Output verified artifacts dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud1_w10_bipartite_ramsey_general/verified/`
- Staging repo clone: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_eight_row_bipartite_ramsey` (`git clone --depth 1 https://github.com/Foundation-0/math0.git ...`)
- Branch: `feat/eight-row-bipartite-ramsey-multiplicity`
- Study path: `studies/eight-row-bipartite-ramsey-multiplicity/`

#### Item 2 — Exact $K_s$-Spine / Complete-Spine Signed Frustration Law (from Wave 10 #3)
- Source Lean file: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_w10_ks_spine_frustration/PART1_LEAN.md`
- Source Python + summary: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_w10_ks_spine_frustration/PART2_PY.md`
- Output verified artifacts dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_w10_ks_spine_frustration/verified/`
- Staging repo clone: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_ks_spine_frustration_w10` (`git clone --depth 1 https://github.com/Foundation-0/math0.git ...`)
- Branch: `feat/ks-spine-signed-frustration-law`
- Study path: `studies/ks-spine-signed-frustration-law/`

### Mandatory Verification Gates (For BOTH Items)
1. **Extract** the Lean 4 file from `PART1_LEAN.md` and the Python script from `PART2_PY.md`. Do NOT weaken any theorem statement! (If a minor Python assertion syntax needs converting from bare `assert` to `if not ...: raise RuntimeError(...)`, do so while preserving every check.)
2. **Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`):**
   - Verify ZERO Mathlib imports (`Init` only), zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `partial`.
   - Compile with `lean -DwarningAsError=true -o <out.olean> <file.lean>` (in a scratch dir outside git so ZERO `.olean` files ever touch the git worktree!).
   - Verify `#print axioms` on EVERY public theorem (`⊆ [propext, Classical.choice, Quot.sound]`).
   - Run BOTH `$HOME/.local/bin/leanchecker -v` AND `$HOME/.local/bin/leanchecker --fresh` (must exit 0!).
3. **3× R4 Exact-Arithmetic Python Verification:**
   - Verify ZERO `float` and ZERO AST `Assert` nodes (`if not ...: raise RuntimeError(...)`).
   - Run 3× and confirm byte-identical stdout under:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B <script.py>`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B <script.py>`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error <script.py>`
4. **Stage Clean Local Commits & PR Docs:**
   - Inside each staging repo: add `README.md` (clean, direct British-English research prose — zero stock intros, zero personal paths, zero internal IDs, zero model/CLI/vendor names, zero `Co-Authored-By`, honest novelty status), Lean file, Python script, and `manifest.json` (with SHA-256 hashes). Ensure ZERO `.olean` or `__pycache__` files are tracked!
   - Set git author & committer to `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`. Commit locally on the target branch. **DO NOT push!**
   - Write `PR_BODY.md` and `HEADLINER_ENTRY.json` inside each item's `verified/` dir.
5. **Final stdout receipt (`<=20` lines):** report PASS/FAIL, branch, commit SHA, suggested PR title, Lean theorem count, axioms, Lean & Python SHA-256, and `PR_BODY.md` path for each item.
