# Portal Excavation (SOP-9/10/12/18): `github.com/enuminous` Portfolio, "Zoo" Audit System & LPI-417 Intake

GitHub user `enuminous` reached out to the PI about cross-pollination with our work, welcomed contributions back to his repo(s), and asked us to pick ONE piece of our work to run through his **"zoo" audit system** to see how it can be enhanced & improved.

## Tasks
1. **Full Author-Graph & Branch/PR Excavation (`SOP-9`, `SOP-10`, `SOP-18`):**
   - Query `gh api users/enuminous` and `gh api --paginate "users/enuminous/repos?per_page=100&type=owner"` (public repos only, `isPrivate==false`). Also check any linked orgs (`users/enuminous/orgs`), gists, blog/website URLs, or HF profiles referenced in profile/READMEs.
   - For EVERY public repo of `enuminous`, enumerate: name, description, license, default branch, **all non-default branches**, **open PRs**, **open issues**, last pushed timestamp, language, and top-level directory tree. Save raw JSON metadata under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/raw/` (`PYTHONDONTWRITEBYTECODE=1`).
   - Do NOT limit to `rsi`, `rotation`, `efmw`, `efmw-full` — inspect EVERY public repo!

2. **Locate & Dissect the "Zoo" Audit System:**
   - Search across all `enuminous` repos (names, descriptions, READMEs, files, branches) for `"zoo"` (case-insensitive) and any audit/review/critique/benchmark harness.
   - Read the exact source code, prompts/rubrics/CLI/schemas, and docs of the "zoo" audit system (T^0 raw files — zero skimming!).
   - Document:
     (a) Exact repo, branch, file paths, license, and how to run/invoke it (local CLI vs agent prompt vs structured submission).
     (b) What exact inputs it expects (code repo? research paper/proof? math study? ML architecture? spec/protocol?) and what exact failure modes/enhancements it checks for.
     (c) **Top-3 candidate pieces of our work** to run through it, with ONE clear **#1 Recommendation** (e.g., `LFM3-1.7B-SphereMap-LUT4-Deconv-v2` / `Moissanite-Labs/kernels#82`, `QldpcHook` / `Foundation-0/math0`, `aletheia` verification engine, `Weft`, `GPU_STRIKE22` Dory mismatch study, or `KrawtchoukZero` — choose strictly based on what the "zoo" system actually audits best for max mutual signal!).

3. **SOP-12 Immediate Living Ledger Registration (`LPI-417`):**
   - Inspect tail/latest IDs in:
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl`
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (strictly preserve `<= 25` open WIP cap — archive/close 1 completed row if at 25!)
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`
   - Register the next free `LPI-*` ID (check exact max existing `LPI-*` first — use `LPI-417` if 416 is max, otherwise `max+1`) for the `enuminous` cross-pollination + "zoo" audit + reciprocal contribution thread across all 5 files cleanly!

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/ENUMINOUS_PORTFOLIO_MAP.md` (`<= 80` lines) with:
- Complete table of ALL public `enuminous` repos (with branches, open PRs, license, primary primitive/operator).
- Exact anatomy of the **"zoo" audit system** (repo, files, mechanism, input format) + our #1 recommended Aletheia artifact to run through it (and 2 alternates).
- Confirmed `LPI-*` ID and SOP-12 registration receipt across the 5 cartography/verification files.
