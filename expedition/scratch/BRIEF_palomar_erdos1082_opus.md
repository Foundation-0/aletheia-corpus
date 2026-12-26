# Brief: Palomar Submission Package + Forum/Post Drafts for Erdős #1082 Record

ALETHEIA-SCOPE: pure-math
Work as a SINGLE agent — do NOT spawn background subagents!
Git author/committer: `Ahraz Arifuddin <shahid@askaconsult.com>`. Never force-push. Never add `Co-Authored-By`.

## Mandatory Writing Gate (SOP-24)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` before writing ANY README, Palomar sheet, or forum/announcement draft.

## Context
The user approved building a complete Palomar Registry submission package AND drafting public forum/announcement posts (DO NOT submit to Palomar UI or post to external forums!) for our blinded-audited Erdős `#1082` record currently live in `Foundation-0/math0#185` (`b6c35d7`):
- **Headline Record:** Unconditional **$D(P) > \frac{79}{234} n \approx 0.337607 n$** for every $n \ge 4$ planar points in general position (no three collinear), via a completely self-contained successive-deletion proof with **ZERO dependency on unrefereed preprints**!
- **Sharp Exact Companion Results:** Exact `36/107` scalar potential-method ceiling, `106/315` affine bound, exact proofs for concentric circles and hyperbolas for all $n \ge 4$, 960 lens-configuration exclusions, 166/166 negative controls, and Lean 4.36.0 `Init`-only formalization (`0 sorry`).

## Exact Steps
1. **Inspect Exact Palomar Registry Layout & Audit Rules FIRST (Zero Guessing!):**
   - Inspect existing Palomar branches to match EVERY schema/file requirement:
     * `Foundation-0/math0` branch `palomar/strassen-converse` (and `palomar/all-r-fcq` if present),
     * `Foundation-0/ground0` branch `palomar/barba-dyadic` (especially `formalization.yaml`, `Challenge.lean`, `Solution.lean`, `comparator.json`, `README.md`, `SHA256SUMS`),
     * `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_audit_e676a48c_review.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PALOMAR_E676A48C_RESUBMIT_SHEET.md`.
   - Note especially: valid `formalization.yaml` schema enums (NEVER use invalid enum `"ai-assisted"`!), exact `Challenge.lean` vs `Solution.lean` theorem signature alignment, exact honest AI provenance (per Palomar's schema), and zero stale `SHA256SUMS` lines!

2. **Inspect Verified `#1082` Sources:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_records_311_1082/studies/erdos-1082-distinct-distances/` (and inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/peel_1082_astra/` + `full_solve_1082_astra/` for exact theorem statements, scripts, negative controls, and Lean modules).

3. **Build Dedicated Palomar Branch `palomar/erdos-1082-record` on `Foundation-0/math0`:**
   - Clone `Foundation-0/math0` (`main`) into `/tmp/math0_palomar_1082`.
   - Create branch `palomar/erdos-1082-record` off `origin/main` (dedicated Palomar branch — do NOT open a PR against `main`!).
   - Package the Erdős `#1082` record cleanly following the exact Palomar Registry directory structure observed in Step 1 (`Challenge.lean` with clean target theorem specs + `Solution.lean` with `0 sorry` proofs, `formalization.yaml`, `comparator.json` if required by reference layout, `lakefile.toml`/`lakefile.lean`, `lean-toolchain`, standalone exact-arithmetic verification script(s) including negative controls, `README.md` in `apros` prose, and `SHA256SUMS`).
   - **Mandatory Verification:**
     * Run `lake build` -> exit code `0`, `0` sorry in `Solution.lean` (and verify `#print axioms` has only standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound` — note `Init`-only Lean 4.36.0 builds in seconds!).
     * Run `$HOME/.local/bin/leanchecker --fresh` on all compiled Lean modules -> exit code `0`!
     * Run all exact Python verification scripts under R4 `3/3` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, `0` bare `assert`s, `0` floats in exact core, `PYTHONDONTWRITEBYTECODE=1`, `0` `__pycache__`).
     * Generate `SHA256SUMS` covering every tracked submission file (excluding `.git`/`.lake`) and verify `sha256sum -c SHA256SUMS` -> exit code `0`!
     * Run `$HOME/.local/bin/aletheia audit-check <pkg_dir> --safety-scan` -> PASS!
     * Hygiene check: ZERO internal IDs (`Track S*`, `SOP-*`, `EXP-*`, `LPI-*`, `V2`, `v2`, `AUDIT-*`, `CS-*`), ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO `Co-Authored-By`. (In `formalization.yaml` AI provenance fields only, follow Palomar's exact schema enums and honest provenance truthfully; keep Lean identifiers and prose clean.)
   - Commit with `Ahraz Arifuddin <shahid@askaconsult.com>` and push NON-FORCE to `Foundation-0/math0` branch `palomar/erdos-1082-record`.
   - Export a clean local copy (no `.lake`/`.git`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_packages/erdos-1082-record/` so the user has an exact local folder too! Clean up `/tmp/math0_palomar_1082`.

4. **Write Submission Sheet + Draft Public Posts (DO NOT POST EXTERNALLY!):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PALOMAR_ERDOS_1082_SUBMISSION_SHEET.md` with every exact copy-paste field for `submit.palomar-registry.org` (repo URL, branch `palomar/erdos-1082-record`, exact commit SHA, title, abstract in `apros` voice, theorem inventory, AI provenance fields, reproduction commands, and verification receipt).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/DRAFT_FORUM_AND_POST_ERDOS_1082.md` in Raz's genuine `apros` prose (dense, direct, exact, no stock AI intros, British spelling where natural, honest about scope/caveats) containing:
     1. **Draft Comment for `https://www.erdosproblems.com/forum/thread/1082`** (concise mathematical summary of the unconditional `D(P) > 79n/234` theorem, zero unrefereed preprint dependency, exact `36/107` potential ceiling, `106/315` affine bound, concentric circles & hyperbolas, and Lean 4 formalization, linking `Foundation-0/math0#185` and `palomar/erdos-1082-record`).
     2. **Draft Short Announcement Post (X / GitHub)** (tight, factual, zero hype).

5. **Write Concise Receipt (`<=20L`):**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_erdos1082_receipt.txt` with `BRANCH`, `COMMIT_SHA`, `LOCAL_PKG_DIR`, `SUBMISSION_SHEET`, `DRAFT_POSTS_FILE`, `LAKE_BUILD_RC`, `LEANCHECKER_RC`, `R4_PARITY`, `SHA256SUMS_RC`, `AUDIT_CHECK`, and `HYGIENE_LEAKS`.
