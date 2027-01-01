# Fast-Ship PR Task: `[REDACTED_SECRET:private_org_ref]` — Wick-Bernoulli Ratchet Unification & Factor-of-4 Prefactor Audit
Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_mistral_wick_bernoulli_ratchet`
Target repo: `[REDACTED_SECRET:private_org_ref]` (public org repo — fast-ship directly!).
Target folder: `studies/wick-bernoulli-ratchet-and-prefactor-audit/`
Branch: `studies/wick-bernoulli-ratchet-and-prefactor-audit`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) before drafting `README.md` or the PR body!
2. Read `WICK_BERNOULLI_RECEIPT.md` in the source directory to get exact verified check counts, stdout SHA-256 digests, and theorem statements.
3. Fresh-clone `https://github.com/[REDACTED_SECRET:private_org_ref].git` to `/tmp/ship_def_wick_bernoulli` (depth 1). Create branch `studies/wick-bernoulli-ratchet-and-prefactor-audit` from `main`.
4. Copy ALL sealed files from `SHA256SUMS.txt` into `studies/wick-bernoulli-ratchet-and-prefactor-audit/` (renaming `SOP27_` cleanly):
   - `verify_wick_bernoulli_ratchet.py`
   - `verify_wick_bernoulli_independent.py`
   - `verify_wick_bernoulli_addendum.py`
   - `WICK_BERNOULLI_RATCHET_UNIFICATION.md`
   - `WICK_BERNOULLI_INDEPENDENT_AUDIT.md`
   - `SOP27_WHY_PEEL_WICK_BERNOULLI.md` -> `RECURSIVE_WHY_PEEL_WICK_BERNOULLI.md`
5. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete exact findings: exact factor-of-4 correction in the one-pass Wick-Bernoulli prefactor from 16 to 4 verified at r=3/5, t=5/13 with true |s|=24/7 vs 48/7; exact two-pass threshold with odd nu powers and K-arguments 2a, 2b; exact higher-order expansion coefficients through nu^12; 9,869 prover checks + independent oracle checks + matched nulls; explicit `NO_FORCED_LINK` boundaries).
6. Scrub EVERY staged file (`.md` and `.py`) for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `SOP27`, `Track S`, `EXP-Q`, `Swarm #`, `SWARM_`, `KG-`, `CS-<digit>`, `AUDIT-`)
   - ZERO model/vendor/CLI names
   - ZERO em/en dashes (`—`, `–`) in prose/markdown
   - Update internal `.md` references to `SOP27_WHY_PEEL_WICK_BERNOULLI.md` -> `RECURSIVE_WHY_PEEL_WICK_BERNOULLI.md`.
7. Run 3-mode verification on ALL 3 Python scripts inside the staged folder (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — confirm all 9 runs RC=0, byte-identical stdout per script, `0 B` stderr, `PYCACHE=0`).
8. Generate `SHA256SUMS.txt` over all 7 staged files (excluding itself) and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
9. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
10. Commit cleanly (standard repo identity, NO agent co-author trailers), push branch, open PR on `[REDACTED_SECRET:private_org_ref]` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_def_wick_bernoulli`, and write receipt `<= 20L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_DEF_SWARM20_WICK_PR_RECEIPT.md` with PR URL, commit SHA, all 3 stdout SHA-256 digests, and check counts!
