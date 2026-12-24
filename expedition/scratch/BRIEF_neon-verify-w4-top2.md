# Brief: `neon-verify-w4-top2` — Local Kernel Verification, SOP-27 Peel & `Foundation-0/math0` PR Staging for Towell's 4th Conjecture ($k \equiv 1 \pmod 4$, Completing All Odd $k \ge 9$) & Exact Binary Gram Singleton Obstruction (`cloud4_w3`)

## Mission
You are a Pure-Neon (`gemini-4-neon-xhigh`) mathematician and release engineer working under `LPI-173` & `LPI-174`.
Verify and stage TWO harvested Cloud Codex breakthroughs into TWO separate clean `Foundation-0/math0` local PR branches (DO NOT PUSH!):

### Breakthrough 1: Towell's Fourth Conjecture Complementary Odd Class $k = 4t + 1$ ($t \ge 2$) — Completing Every Odd $k \ge 9$ (`cloud1_w4`)
- **Sources:**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud1_w4_towell_fourth_conjecture_full/PART1_LEAN.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud1_w4_towell_fourth_conjecture_full/PART2_PYTHON.md` (if still writing, verify Breakthrough 2 first!)
- **Note:** `PART1_LEAN.md` states the Lean proof candidate was uncompiled on Cloud because Lean was unavailable there — compile, fix any Lean 4.36.0 elaboration/tactic issues cleanly without weakening any theorem, verify `leanchecker -v` & `--fresh` PASS!
- **Target PR:** `/tmp/pr_math0_towell_rado_4tplus1` on branch `feat/towell-fourth-conjecture-4t-plus-1`, directory `studies/towell-distinct-rado-4t-plus-1/`.

### Breakthrough 2: Exact Iff Binary Gram Off-Diagonal / Hamming Distance Spectrum with Sharp Singleton Obstruction $O - E \le S$ (`cloud4_w3`)
- **Source:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud4_w3_spectral_graph_eigenvalue/CLOUD_OUTPUT.md`
- **Target PR:** `/tmp/pr_math0_binary_gram_singleton` on branch `feat/binary-gram-singleton-obstruction`, directory `studies/binary-gram-singleton-obstruction/`.

## Mandatory Verification Steps (For EACH Breakthrough)
1. **Extract & Independent Local Lean 4.36.0 Kernel Verification:**
   - Extract verbatim `.lean` and `.py` files into `<dir>/verified/`.
   - Compile with Lean 4.36.0 (`$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true -o <mod>.olean <mod>.lean`).
   - Replay with BOTH `$HOME/.local/bin/leanchecker -v` AND `$HOME/.local/bin/leanchecker --fresh` (with `LEAN_PATH` pointing to `<dir>/verified`).
   - Run `#print axioms` on EVERY public theorem (must lie strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` anywhere, including comments).
2. **Independent Exact Python `3x R4` Verification:**
   - Verify AST has ZERO `Assert` nodes and ZERO float literals/calls.
   - Run under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, confirming byte-identical stdout and all negative controls rejected.
3. **Concise SOP-27 Why-Peel (`SOP27_PEEL.md`):**
   - Peel the exact structural mechanism and remaining boundary wall (tag `LPI174_ESCALATE: YES/NO`).
4. **Stage TWO Clean `Foundation-0/math0` PRs Locally (DO NOT PUSH!):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write all external prose (`README.md`, `PR_BODY.md`, `HEADLINER_ENTRY.json`) in Raz's voice (`apros`).
   - Author/committer: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
   - Strict Zero-Leak Audit: ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `cloud*`, `neon-*`, `duo-*`), ZERO model/vendor/CLI names, ZERO `Co-Authored-By`.
   - Validate each `HEADLINER_ENTRY.json` against `Foundation-0/math0` `site/records.json` headliner schema (`title`, `tex`, `text`, `evidence`, `url`, `problem`).
   - Save `PR_BODY.md` and `FINDINGS.md` (`<=18L`) in each `<dir>/verified/`. Delete `.olean` files before `git add`.
5. Post a compact `<=8L` `[done]` summary on the board with both `FINDINGS.md` paths, sha256s, branches, commit SHAs, verdicts, and any `LPI174_ESCALATE` tags, then park on `swarm_wait`.
