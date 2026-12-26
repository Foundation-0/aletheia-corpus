You are a strict Lean 4.36.0 & exact-arithmetic Python verifier and PR staging engineer for `Foundation-0/math0`.

### Mission: Independently Verify and Locally Stage TWO Pure-`Init` Lean 4.36.0 Theorems from Wave 10
Verify both papers below from scratch on this machine (do NOT trust prior claims — run every check yourself!), stage each as a separate clean local git commit ON DISK under `$HOME/Projects/expedition/scratch/pr_stage/` (NEVER `/tmp`!), and **DO NOT push or open PRs**.

#### Item 1 — Sharp Dyadic Valuation Law for Mixed Differences of Reversed Laguerre Polynomials
- Source file: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud2_w10_orthogonal_poly_padic/CLOUD_OUTPUT.md`
- Output verified artifacts dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud2_w10_orthogonal_poly_padic/verified/`
- Staging repo clone: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_reversed_laguerre_dyadic_law` (`git clone --depth 1 https://github.com/Foundation-0/math0.git ...`)
- Branch: `feat/reversed-laguerre-dyadic-valuation-law`
- Study path: `studies/reversed-laguerre-dyadic-valuation-law/`

#### Item 2 — Sharp Frobenius Theorem Under Adversarial Generator Deletions
- Source file: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud4_w10_covering_semigroup_thresholds/CLOUD_OUTPUT.md`
- Output verified artifacts dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud4_w10_covering_semigroup_thresholds/verified/`
- Staging repo clone: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_adversarial_frobenius_deletions` (`git clone --depth 1 https://github.com/Foundation-0/math0.git ...`)
- Branch: `feat/adversarial-frobenius-deletion-threshold`
- Study path: `studies/adversarial-frobenius-deletion-threshold/`

### Mandatory Verification Gates (For BOTH Items)
1. **Extract** the Lean 4 file and Python verification script cleanly from `CLOUD_OUTPUT.md`. Do NOT weaken any theorem statement! (If a minor Python assertion syntax needs converting from bare `assert` to `if not ...: raise RuntimeError(...)`, do so while keeping all mathematical checks intact.)
2. **Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`):**
   - Verify ZERO Mathlib imports (`Init` only), zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `partial`.
   - Compile with `lean -DwarningAsError=true -o <out.olean> <file.lean>` (in a scratch temp dir so `.olean` is NEVER inside the git working tree!).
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
5. **Final stdout receipt (`<=20` lines):** report PASS/FAIL, branch, commit SHA, Lean theorem count, axioms, Lean & Python SHA-256, and `PR_BODY.md` path for each item.
