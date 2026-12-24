# Deep Portal Excavation & Exact-Q Cross-Pollination: 1337isnot1337/solved-conjectures (research branch wave 2)

You are executing a rigorous Aletheia Method (`Laws 1-5`, `SOP-9`, `SOP-18`, `SOP-19`, `SOP-23`, `K-11`) deep excavation of the newest commits on `https://github.com/1337isnot1337/solved-conjectures` (especially the `research` branch `+24` commits around `48396a21` — restricted selector cycle threshold `h+1`, marble walk stretched lower tail, and any other new results or branches/open PRs since our Dec 16 morning Černý + Trifference wave).

## Strict Guardrails
- **NO `lake build` or Lean compilation** (host `MemAvailable < 8 GiB`; pure exact-Z/Q Python verification only).
- **NO external PRs or comments** in this excavation pass (`external_PRs=0`); log all concrete upstream improvement/bug/sharpening candidates in `cartography/UPSTREAM_PR_QUEUE.md` as `LOGGED_AWAITING_PI_SIGNOFF` (or `READY_COLLAB_FOLLOWUP` with exact diff sketch).
- **Discovery naming discipline (`LPI-108`):** Write your findings report to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_wave2/REPORT_1337_RESEARCH_WAVE2.md`
  Do **NOT** create any `SOP27_WHY_PEEL_*.md` file and do **NOT** call `--mark-peeled` on `breakthrough_autopeel_check.py`. Any genuine verified `N1` breakthrough will be automatically picked up for an independent `SOP-27` Why-Peel.
- **Clone hygiene:** Clone into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/excav_1337_wave2/` via HTTPS (`git clone --no-single-branch` or fetch all refs/branches), inspect all branches/commits/open PRs, and `rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/excav_1337_wave2/` cleanly before finishing.
- **Verification hygiene:** `PYTHONDONTWRITEBYTECODE=1`, zero bare `assert` statements, exact integer / `fractions.Fraction` arithmetic (no floating-point proof claims), verify every script under `3x -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), run `$HOME/.local/bin/aletheia audit-check` on your artifact directory, zero `/home/<user>` path leaks inside reports/certs/scripts.

## Mission
1. **Check prior context quickly:** Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` for the latest collaborator pulse receipt (`collab_pulse_iter3*` if present) and our earlier `portal_1337_dec16_wave` / `math0#139` scope so you do NOT duplicate already-covered Černý/Trifference work (unless new commits directly update them!).
2. **Full-Branch, Commit & Open-PR Excavation (`SOP-9`, `K-11`):**
   - Inspect ALL branches, tags, open PRs, and recent commits on `1337isnot1337/solved-conjectures` (especially `research` branch commits since our prior wave, including restricted selector cycle threshold `h+1`, marble walk stretched lower tail, and any other newly added problems/results/scripts/proofs).
   - Read the primary mathematical files completely (not just READMEs/abstracts!) and inventory every theorem, conjecture, constant, edge case, open question, and verification script.
3. **Domain-Stripped Interposition (`SOP-19`, `Law 5`):**
   - Strip labels (`Stage A -> Stage B`) to raw exact operators (combinatorial automata/transition graphs, Markov/random-walk martingales & stretched tails, LP/moment duals, hypergraph/selector cycles, boundary obstructions).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` against our 7 pillars (`math0`, `quotient-lp-bounds`, `point-charges`, `incentre-lattices`, `SiliQuant`/`Weft`, `Aletheia`, `Bayt al-Hikma`) and check honestly which links are genuine exact-operator transfers vs `N0` false analogies.
4. **Adversarial Verification, Steelmanning & New Exact-Z/Q Discovery (`Laws 2-4`):**
   - Independently re-verify key claims/constants of the new `research`-branch results from zero shared code using exact `int` / `fractions.Fraction`.
   - Hunt specifically for:
     - **Sharpenings / exact formulas / closed-form thresholds** (e.g., exact characterization of the restricted selector cycle threshold `h+1`, extremal graphs/selectors, exact rational constants or tail exponents in the marble walk stretched lower tail, or generalizations across parameters);
     - **Subtle edge cases, off-by-one bounds, unproved gaps, or counterexamples** in the new drafts/scripts;
     - **Braid opportunities** with our recent `math0#139` (Bellman transition-graph `rt(Q)` / moment-LP bounds) or `math0#135` (Tao ISP resolvent/LP bounds) — ONLY claim transfer where an exact typed operator map + exact-Q/Z check passes!
   - Tag every finding strictly with `N0` / `N1` / `N2` after checking prior art / existing commits in the repo, and write a self-contained deterministic verifier script `verify_1337_wave2.py` + `PORTAL_1337_WAVE2_CERT.json` (SHA-256 recorded) inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_wave2/`.
5. **Disk-Backed Ledgers (`SOP-7`):**
   - Append concise entries to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`, and (if candidates found) `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md`.

## Output Receipt
Write a concise receipt (<= 25 lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_wave2_receipt.txt`
containing:
- Repo HEAD/branch SHAs audited, number of new commits/files/problems read
- Exact verdict (`N0`/`N1`) + crisp formula/numbers for every verified finding & honest `N0` controls
- `VERIFY_3X_I=PASS`, `CERT_SHA256=...`, `AUDIT_CHECK=PASS`, `bare_asserts=0`, `path_leaks=0`, `lake_builds=0`, `external_PRs=0`
- Count and short list of `SOP-23` upstream candidates logged
- `CLEANUP_OK`
