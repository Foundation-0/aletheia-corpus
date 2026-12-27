# Task: Savant Strike 5 — Batch Ledger Reconciliation & SOP-8 Corpus Sync

You are executing **Savant Strike 5** to eliminate all Dec 27 cartography/ledger staleness identified in Savant Sweep #11 and sync `Foundation-0/aletheia-corpus` cleanly under `SOP-8`.

## Primary Evidence to Harvest First (No Guessing!)
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SAVANT_4M_SWEEP_11_REPORT.md` (specifically the stranded-item list `S-1..S-21`, integrity risks `R-1..R-21`, and Strike 5 checklist).
2. Read ALL Dec 27 shipping & review receipts under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/` (`find [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24 -maxdepth 3 -name "*RECEIPT*.md" -o -name "FINDINGS.md"` — read the relevant Dec 27 receipts including `math0#366..#372`, `definition#39..#44`, `V9` PR, `silic0n#22`, Unitary `#18384/#18385/#18386/#18389`, `Dory-2.0-4B-SphereMap-v3-LUT4`, `Gemma-4-E4B-it-SphereMap-v3-LUT4`, and `frontier_v4_open_conjectures/deliverable/FINDINGS.md` 34-point Kalmanovich-Nivasch record).
3. Inspect the current cartography & verification files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`:
   - `cartography/PI_INBOX.jsonl` (CHECK AND FIX the duplicate `LPI-356` entry — renumber the second one cleanly to the next unused `LPI-*` ID or check if `LPI-379` is free, and update any matching reference in `PI_IDEAS_LEDGER.md`!)
   - `cartography/PI_IDEAS_LEDGER.md` (ensure `LPI-378` Anti-Prior Invisible Assumptions + golden-ratio keystone + OpenAI Dec 25 8-paper Why-Peel + Kalmanovich-Nivasch 34-pt record + `V8`/`V9`/`V10` are accurately recorded)
   - `cartography/EXPERIMENTATION_QUEUE.md` (update completed Dec 27 strikes to `DONE` / archive stale rows so open WIP count is strictly `<= 25`!)
   - `cartography/UNLOCK_FRONTIER.md` (add Dec 27 breakthroughs & Savant 11 `BR-1..BR-6` braids)
   - `cartography/UPSTREAM_PR_QUEUE.md` (record all shipped org PRs + pending PI-sign-off upstream candidates: `google-deepmind/formal-conjectures` 34-pt record & `kolinhuang0427/open-math-results` `M3` `17/15` + Homma)
   - `cartography/frontier_portals.md` (ensure Dec 27 portals including `openai/math` Dec 25, `kolinhuang0427`, `shivakintali`, `zenodo 25633004`, `scaled-kannan`, `quantizedreza`, `duje/torsquad`, `nrdxp/grounding-necessity`, `openevidence/meridian` have accurate statuses & PR pointers)
   - `cartography/HF_MODEL_CATALOG.md` (if present — record live `ahrazzle/Dory-2.0-4B-SphereMap-v3-LUT4` and `ahrazzle/Gemma-4-E4B-it-SphereMap-v3-LUT4` exact commit/metrics from primary receipts!)
   - `verification/AUDIT_LOG.md` (append a clean, factual Dec 27 batch audit entry covering all newly shipped & verified Dec 27 PRs + Savant Sweep #11 receipt `dc51bffc5e37...` + 34-pt Kalmanovich-Nivasch record; preserve exact existing formatting and Law-4 tags!)

## Mandatory Validation & SOP-8 Sync
1. Verify `PI_INBOX.jsonl` has valid JSON on every line and ZERO duplicate `id` fields.
2. Verify `EXPERIMENTATION_QUEUE.md` open WIP count `<= 25`.
3. Run `aletheia` / `audit-check` or `epistemic_health_check.py` if available (`python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py"` — capture exact exit status & metrics).
4. Locate the secret-scrubbed `SOP-8` `aletheia-corpus` sync script under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (check `scripts/` or `publish/`), run its `3x -I --verify-only` + `sha256sum -c SHA256SUMS` + `SECRET_SCRUB_RECEIPT.json` (`0` secrets) verification, and ONLY push if the sync script passes cleanly with `0` secrets and `0` conflicts (if `git push` requires unsandboxed network or hits auth, report exact status and leave verified local commit ready).

## Final Output
Write a compact receipt (`<= 30 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SAVANT11_LEDGER_SYNC_RECEIPT.md` listing:
- Every updated file + SHA-256
- Duplicate `LPI-356` resolution details
- `EXPERIMENTATION_QUEUE.md` open WIP count (`<= 25`)
- `epistemic_health_check.py` summary
- `SOP-8` `aletheia-corpus` sync verdict, `SECRET_SCRUB_RECEIPT.json` secret count (`0`), and commit/push SHA.
