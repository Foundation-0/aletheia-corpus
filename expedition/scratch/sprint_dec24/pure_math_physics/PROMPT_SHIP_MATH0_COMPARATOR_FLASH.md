# Fast-Ship PR Task: `Foundation-0/math0` — Dec 31 ComparatorChallenges Static Audit & Exact Shadow Atlas
Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/comparator_challenges_sweep`
Target repo: `Foundation-0/math0` (public org repo — fast-ship directly!).
Target folder: `studies/dec31-comparator-challenges-audit-and-shadows/`
Branch: `studies/dec31-comparator-challenges-audit-and-shadows`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) before drafting `README.md` or the PR body!
2. Fresh-clone `https://github.com/Foundation-0/math0.git` to `/tmp/ship_math0_comparator` (depth 1, leave any other clones untouched). Create branch `studies/dec31-comparator-challenges-audit-and-shadows` from `main`.
3. Copy `COMPARATOR_CHALLENGES_OPERATOR_ATLAS.md` and `verify_comparator_challenges_shadows.py` into `studies/dec31-comparator-challenges-audit-and-shadows/`.
   - **CRITICAL PORTABILITY CHECK:** Inspect `verify_comparator_challenges_shadows.py` for any hardcoded `[REDACTED_SECRET:unix_home_path]` path to `ComparatorChallenges/`! If it points to a local `[REDACTED_SECRET:unix_home_path]` directory, make it cleanly accept an optional `--challenges-dir` CLI arg (defaulting to running all 6 exact finite-shadow suites standalone with `0` external path dependency when `--challenges-dir` is omitted, while running the 504-pair static Lean hygiene parse when `--challenges-dir` is supplied — AND verify zero hardcoded `/home/` paths remain!).
4. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete numbers, exact run instructions).
5. Scrub EVERY staged file for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `Track S`, `EXP-Q`, `Swarm #`, `KG-`, `CS-<digit>`, `AUDIT-`)
   - ZERO model/vendor/CLI names (retain `openai/math` ONLY as upstream provenance for commit `a2bbc6fd`)
   - ZERO em/en dashes (`—`, `–`) in prose/markdown
6. Run 3-mode verification inside the staged folder (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — confirm RC=0, byte-identical stdout, `0 B` stderr, `PYCACHE=0`).
7. Generate `SHA256SUMS.txt` over all staged files excluding itself and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
8. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
9. Commit cleanly (standard repo identity, NO agent co-author trailers), push branch, open PR on `Foundation-0/math0` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_math0_comparator`, and write receipt `<= 20L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_COMPARATOR_PR_RECEIPT.md` with PR URL, commit SHA, stdout SHA-256, and check counts!
