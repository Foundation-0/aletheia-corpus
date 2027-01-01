# Dual Fast-Ship PR Task (`[REDACTED_SECRET:private_org_ref]`):
# Part A: Apply Tested Factor-of-4 Wick-Bernoulli Erratum Commit to Live PR #67
# Part B: Ship New PR `studies/twopass-analytic-sufficiency-and-3d-cascades/` (35,307 Exact Checks, 2,072 Nulls)

Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/astra_twopass_analytic_theorem`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) BEFORE drafting any Markdown, commit message, or PR body/comment!
2. Read `TWOPASS_ANALYTIC_THEOREMS.md` (especially Theorem T2 and the literal erratum diff for `[REDACTED_SECRET:private_org_ref]#67`) and `TWOPASS_ANALYTIC_RECEIPT.md` in the source directory.

### Part A — Surgical Erratum Commit on Live `[REDACTED_SECRET:private_org_ref]#67`
3. Inspect `gh pr view 67 --repo [REDACTED_SECRET:private_org_ref] --json headRefName,headRefOid` to get the exact branch name of PR #67.
4. Clone `https://github.com/[REDACTED_SECRET:private_org_ref].git` to `/tmp/ship_def67_erratum` and checkout PR #67's branch.
5. Apply the EXACT literal erratum fix verified in `TWOPASS_ANALYTIC_THEOREMS.md` (correcting the single-pass Wick-Bernoulli prefactor from `16` to `4` in the affected study doc/verifier files on PR #67's branch, plus adding a clean negative control rejecting the old factor `16` if included in the diff).
6. Re-run 3-mode verification (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on every Python script in PR #67's study folder (confirm RC=0, byte-identical stdout, `0 B` stderr, `PYCACHE=0`), regenerate & verify `SHA256SUMS.txt` (`sha256sum -c`), and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every modified `.md` file (0 failures, 0 warnings).
7. Commit cleanly (standard repo identity, NO agent co-author trailers), push to PR #67's branch, and post a brief, transparent erratum comment on `[REDACTED_SECRET:private_org_ref]#67` (first passing `verify_apros_gate.py --dupes --strict` 0/0, British spelling, zero em/en dashes, zero internal IDs/model names) noting the exact `16 -> 4` single-pass prefactor fix and re-verified checksums! Delete `/tmp/ship_def67_erratum`.

### Part B — Ship New PR `studies/twopass-analytic-sufficiency-and-3d-cascades/` to `[REDACTED_SECRET:private_org_ref]`
8. Fresh-clone `https://github.com/[REDACTED_SECRET:private_org_ref].git` to `/tmp/ship_def_twopass_analytic` (depth 1). Create branch `studies/twopass-analytic-sufficiency-and-3d-cascades` from `main`.
9. Copy ALL sealed files into `studies/twopass-analytic-sufficiency-and-3d-cascades/` (renaming `SOP27_` cleanly!):
   - `TWOPASS_ANALYTIC_THEOREMS.md`
   - `verify_twopass_analytic_theorems.py`
   - `SOP27_WHY_PEEL_TWOPASS_ANALYTIC.md` -> `RECURSIVE_WHY_PEEL_TWOPASS_ANALYTIC.md`
10. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete exact results: T1 analytic corner formula `-2 <= bc/Delta <= 0`; T2 factor-of-4 single-pass kernel prefactor and two-pass exact threshold; T3 unique gain-interval characterization, sharp critical shear, exact norm maximum, complete certified integer dwell window `4 <= k <= 17`; T4 sharp `7/9` critical-shear ratio in 3D cascades and explicit exponential shear with exactly two disjoint gain windows; `35,307` exact checks, `2,072` matched nulls, `0` failures, explicit `NO_FORCED_LINK` to continuum instability).
11. Scrub EVERY staged file (`.md` and `.py`) for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `SOP27`, `Track S`, `EXP-Q`, `Swarm #`, `SWARM_`, `KG-`, `CS-<digit>`, `AUDIT-`)
   - ZERO model/vendor/CLI names
   - ZERO em/en dashes (`—`, `–`) in prose/markdown
   - Update any `.md` reference to `SOP27_WHY_PEEL_TWOPASS_ANALYTIC.md` -> `RECURSIVE_WHY_PEEL_TWOPASS_ANALYTIC.md`.
12. Run 3-mode verification on `verify_twopass_analytic_theorems.py` inside the staged folder (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — RC=0, byte-identical stdout, `0 B` stderr, `PYCACHE=0`).
13. Generate `SHA256SUMS.txt` over all 4 staged files (excluding itself) and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
14. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
15. Commit cleanly, push branch, open PR on `[REDACTED_SECRET:private_org_ref]` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_def_twopass_analytic`, and write receipt `<= 25L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_DEF67_ERRATUM_AND_TWOPASS_PR_RECEIPT.md` with:
   - PR #67 erratum commit SHA & comment URL
   - New PR URL & commit SHA
   - Exact stdout SHA-256 digests and check counts!
