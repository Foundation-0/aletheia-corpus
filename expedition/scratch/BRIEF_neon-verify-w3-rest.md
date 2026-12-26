# Brief: `neon-verify-w3-rest` — Local Kernel Verification, SOP-27 Peel & `Foundation-0/math0` PR Staging for Bessel 2-Adic Lifting (`cloud4`) & Arbitrary-Tree 2-Adic Nested Nonlinear Determinants (`cloud5_w3`)

## Mission
You are a Pure-Neon (`gemini-4-neon-xhigh`) mathematician and release engineer working under `LPI-173` & `LPI-174`.
Verify and stage TWO completely harvested Pure-`Init` 2-adic Cloud Codex breakthroughs into TWO separate clean `Foundation-0/math0` local PR branches (DO NOT PUSH!):

### Breakthrough 1: Complete Iff 7-Coefficient Classification & Lifting Theorem for Bessel Polynomial 2-Adic Divided-Difference Congruences (`cloud4`)
- **Sources:**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud4_diophantine_valuation_walls/PART1_LEAN.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud4_diophantine_valuation_walls/PART2_PYTHON.md`
- **Target PR:** `/tmp/pr_math0_bessel_2adic` on branch `feat/bessel-polynomial-2adic-divided-differences`, directory `studies/bessel-2adic-divided-differences/`.

### Breakthrough 2: Exact 2-Adic Valuation Theorem for Arbitrary-Tree Nested Nonlinear Difference Determinants $v_2(M_T(a,b,c)) = W(T) + v_2(\Delta)$ (`cloud5_w3`)
- **Source:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud5_w3_egyptian_diophantine_walls/CLOUD_OUTPUT.md`
- **Target PR:** `/tmp/pr_math0_tree_2adic_det` on branch `feat/nested-nonlinear-difference-2adic-determinants`, directory `studies/nested-nonlinear-2adic-determinants/`.

## Mandatory Verification Steps (For EACH Breakthrough)
1. **Extract & Independent Local Lean 4.36.0 Kernel Verification:**
   - Extract verbatim `.lean` and `.py` files into `<dir>/verified/`.
   - Compile with Lean 4.36.0 (`$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true -o <mod>.olean <mod>.lean`). Fix any minor Lean 4.36.0 syntax/deprecation warnings without weakening any theorem!
   - Replay with BOTH `$HOME/.local/bin/leanchecker -v` AND `$HOME/.local/bin/leanchecker --fresh` (with `LEAN_PATH` pointing to `<dir>/verified`).
   - Run `#print axioms` on EVERY public theorem (must lie strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` anywhere, including comments).
2. **Independent Exact Python `3x R4` Verification:**
   - Verify AST has ZERO `Assert` nodes and ZERO float literals/calls.
   - Run under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, confirming byte-identical stdout and all negative controls rejected.
3. **Concise SOP-27 Why-Peel (`SOP27_PEEL.md`):**
   - Peel the exact 2-adic structural mechanism and sharpness boundary (tag `LPI174_ESCALATE: YES/NO`).
4. **Stage TWO Clean `Foundation-0/math0` PRs Locally (DO NOT PUSH!):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write all external prose (`README.md`, `PR_BODY.md`, `HEADLINER_ENTRY.json`) in Raz's voice (`apros`).
   - Author/committer: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
   - Strict Zero-Leak Audit: ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `cloud*`, `neon-*`, `duo-*`), ZERO model/vendor/CLI names, ZERO `Co-Authored-By`.
   - Validate each `HEADLINER_ENTRY.json` against `Foundation-0/math0` `site/records.json` headliner schema (`title`, `tex`, `text`, `evidence`, `url`, `problem`).
   - Save `PR_BODY.md` and `FINDINGS.md` (`<=18L`) in each `<dir>/verified/`. Delete `.olean` files before `git add`.
5. Post a compact `<=8L` `[done]` summary on the board with both `FINDINGS.md` paths, sha256s, branches, commit SHAs, verdicts, and any `LPI174_ESCALATE` tags, then park on `swarm_wait`.
