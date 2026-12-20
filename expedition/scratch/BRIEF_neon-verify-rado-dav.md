# Brief: `neon-verify-rado-dav` — Local Kernel Verification, SOP-27 Peel & `Foundation-0/math0` PR Staging for Two Harvested Combinatorial Breakthroughs

## Mission
You are a Pure-Neon (`gemini-4-neon-xhigh`) mathematician and release engineer working under `LPI-173` & `LPI-174`.
Verify and stage TWO completely harvested Cloud Codex breakthroughs into TWO separate clean `Foundation-0/math0` local PR branches (DO NOT PUSH!):

### Breakthrough 1: Mixed Linear–Reciprocal Rado Numbers $F(k, \ell) = k\ell + k - 1$ (`cloud5_w2`)
- **Sources:**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud5_w2_erdos_additive_number_theory/PART1_LEAN.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud5_w2_erdos_additive_number_theory/PART2_PYTHON.md`
- **Target PR:** `/tmp/pr_math0_mixed_rado` on branch `feat/mixed-linear-reciprocal-rado-thresholds`, directory `studies/mixed-linear-reciprocal-rado/`.

### Breakthrough 2: Exact Three-Support Davenport Spectrum of Integer Rectangles $D^{(3)}(R) = 4mn - \delta(m,n)$ (`cloud2_w2`)
- **Sources:**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud2_w2_extremal_spectral_zerosum/PART1_LEAN.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud2_w2_extremal_spectral_zerosum/PART2_PYTHON.md` (if still writing, wait a few seconds or verify Breakthrough 1 first!).
- **Target PR:** `/tmp/pr_math0_rectangular_davenport` on branch `feat/rectangular-three-support-davenport-spectrum`, directory `studies/rectangular-davenport-spectrum/`.

## Mandatory Verification & Upgrade Steps (For EACH Breakthrough)
1. **Extract & Independent Local Lean 4.36.0 Kernel Verification:**
   - Extract the verbatim `.lean` file and `.py` oracle into `<dir>/verified/`.
   - Compile with Lean 4.36.0 (`$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true -o <mod>.olean <mod>.lean`). Fix any minor Lean 4.36.0 syntax/deprecation issues if needed without weakening any theorem!
   - Replay with BOTH `$HOME/.local/bin/leanchecker -v` AND `$HOME/.local/bin/leanchecker --fresh` (with `LEAN_PATH` pointing to `<dir>/verified`).
   - Run `#print axioms` on EVERY public theorem (must lie strictly within `[propext, Classical.choice, Quot.sound]` — even better if zero axioms!) and confirm ZERO `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` tokens anywhere (including comments).
   - **Bonus check on Breakthrough 2 (`cloud2_w2`):** Notice `PART1_LEAN.md` mentioned Lean proved normalized rank-two circuits and normalization/collinearity was stated in prose — if you can ALSO formalize the normalization & collinearity reduction cleanly in Lean 4.36.0 so the FULL end-to-end rectangular Davenport theorem is 100% kernel-verified with ZERO prose gap, DO IT!
2. **Independent Exact Python `3x R4` Verification:**
   - Verify AST has ZERO `Assert` nodes and ZERO float calls/literals.
   - Run under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, confirming byte-identical stdout and all negative controls rejected.
3. **Quick SOP-27 Why-Peel (`SOP27_PEEL.md`):**
   - For each theorem, peel the bare algebraic/combinatorial mechanism: why does $(kt+k-1) \mid (k-1)(\ell-t)$ lock $F(k,\ell) = k\ell+k-1$, and can we tighten even-$\ell$ $k\ell+2k$ or odd-$\ell$ $k\ell+k$? Why does $gL + (z-y)(w-u) = (z-x)(w-v)$ lock $D^{(3)}(R)$? If a genuine next-level open wall emerges, tag `LPI174_ESCALATE: YES` with the exact 1-equation wall!
4. **Stage TWO Clean `Foundation-0/math0` PRs Locally (DO NOT PUSH!):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write all external prose (`README.md`, `PR_BODY.md`, `HEADLINER_ENTRY.json`) in Raz's voice (`apros`).
   - Author/committer: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
   - Strict Zero-Leak Audit on every committed file & `PR_BODY.md`: ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `cloud*`, `neon-*`, `duo-*`), ZERO model/vendor/CLI names, ZERO `Co-Authored-By`.
   - Validate each `HEADLINER_ENTRY.json` against `Foundation-0/math0` `site/records.json` headliner schema (`title`, `tex`, `text`, `evidence`, `url`, `problem`).
   - Save `PR_BODY.md` and `FINDINGS.md` (`<=18L`) in each `<dir>/verified/`.
   - Remove `.olean` artifacts from git repos (never commit `.olean`!), keep `/tmp/pr_math0_mixed_rado` and `/tmp/pr_math0_rectangular_davenport` clean and ready for coordinator push.
5. Post a compact `<=8L` `[done]` summary on the board with both `FINDINGS.md` paths, sha256s, branches, commit SHAs, verdicts, and any `LPI174_ESCALATE` tags, then park on `swarm_wait`.
