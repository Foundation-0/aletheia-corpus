# Brief: `neon-verify-w4-b2` — Local Kernel Verification, SOP-27 Peel & `Foundation-0/math0` PR Staging for Arbitrary Triangle Clique-Book Frustration (`cloud4_w4`) & Prime-Endpoint Mixed Rado Obstruction (`cloud3_w4`)

## Mission
You are a Pure-Neon (`gemini-4-neon-xhigh`) mathematician and release engineer working under `LPI-173` & `LPI-174`.
Verify and stage TWO harvested Wave 4 Cloud Codex breakthroughs into TWO separate clean `Foundation-0/math0` local PR branches (DO NOT PUSH!):

### Breakthrough 1: Exact Maximum Frustration of Arbitrary Clique Books Over a Triangle (`cloud4_w4`)
- **Sources:**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud4_w4_teorth_new_records/PART1_LEAN.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud4_w4_teorth_new_records/PART2_PYTHON.md`
- **Target PR:** `/tmp/pr_math0_clique_book_frustration` on branch `feat/triangle-clique-book-exact-frustration`, directory `studies/triangle-clique-book-frustration/`.

### Breakthrough 2: Prime-Endpoint Obstruction for Mixed Linear–Reciprocal Rado Numbers $F(4, \ell) = 4\ell + 4$ (`cloud3_w4`)
- **Sources:**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_w4_mixed_rado_even_distinct/PART1_LEAN.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_w4_mixed_rado_even_distinct/PART2_PYTHON.md` (if still finishing, verify Breakthrough 1 first!)
- **Target PR:** `/tmp/pr_math0_mixed_rado_prime_jump` on branch `feat/mixed-rado-prime-endpoint-obstruction`, directory `studies/mixed-rado-prime-obstruction/`.

## Mandatory Verification Steps (For EACH Breakthrough)
1. **Extract & Independent Local Lean 4.36.0 Kernel Verification:**
   - Extract verbatim `.lean` and `.py` files into `<dir>/verified/`.
   - Compile with Lean 4.36.0 (`$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true -o <mod>.olean <mod>.lean`).
   - Replay with BOTH `$HOME/.local/bin/leanchecker -v` AND `$HOME/.local/bin/leanchecker --fresh` (with `LEAN_PATH` pointing to `<dir>/verified`).
   - Run `#print axioms` on EVERY public theorem (must lie strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` anywhere).
2. **Independent Exact Python `3x R4` Verification:**
   - Verify AST has ZERO `Assert` nodes and ZERO float literals/calls; pass identically under `-I -B`, `-I -O -B`, and `-I -B -W error`, rejecting all negative controls.
3. **Concise SOP-27 Why-Peel (`SOP27_PEEL.md`):**
   - Peel the exact structural mechanism and remaining boundary wall (tag `LPI174_ESCALATE: YES/NO`).
4. **Stage TWO Clean `Foundation-0/math0` PRs Locally (DO NOT PUSH!):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write all external prose (`README.md`, `PR_BODY.md`, `HEADLINER_ENTRY.json`) in Raz's voice (`apros`).
   - Author/committer: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
   - Strict Zero-Leak Audit: ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `cloud*`, `neon-*`, `duo-*`), ZERO model/vendor/CLI names, ZERO `Co-Authored-By`.
   - Validate each `HEADLINER_ENTRY.json` against `Foundation-0/math0` `site/records.json` headliner schema (`title`, `tex`, `text`, `evidence`, `url`, `problem`).
   - Save `PR_BODY.md` and `FINDINGS.md` (`<=18L`) in each `<dir>/verified/`. Delete `.olean` files before `git add`.
5. Post a compact `<=8L` `[done]` summary on the board with both `FINDINGS.md` paths, sha256s, branches, commit SHAs, verdicts, and any `LPI174_ESCALATE` tags, then park on `swarm_wait`.
