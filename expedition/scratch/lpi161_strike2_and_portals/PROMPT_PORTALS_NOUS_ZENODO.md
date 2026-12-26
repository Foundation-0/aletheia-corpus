# LPI-161 Portal Excavation A: NousResearch/math-and-science + Zenodo 25259393

## Mission
Excavate two new high-priority portals thoroughly under Aletheia Laws 1–5 + SOP-9 (all branches & open PRs), SOP-10 (author/org graph), SOP-16 (historical corpus), SOP-18 (nested links), and SOP-19 (Turn-0 domain-stripped interposition):
1. **Portal P1:** `https://github.com/NousResearch/math-and-science`
   - Enumerate repo structure, commits, **ALL non-`main` branches**, **ALL open PRs and recently merged PRs** (`gh api` / `gh pr list --state all`), files, Lean/Python/LaTeX proofs, and open issues!
   - Also scan `NousResearch` public repos (`isPrivate==false`, `SOP-10`) for adjacent math/science/verification/Lean repos.
2. **Portal P2:** `https://zenodo.org/records/25259393`
   - Fetch Zenodo API JSON (`https://zenodo.org/api/records/25259393`) and inspect title, authors, abstract, keywords, license, attached files (download/inspect text/README/PDF/code if public and reasonable size — NO CAPTCHA bypass!), outbound links (`SOP-18`), and author's other public Zenodo/GitHub works (`SOP-10`).

## Required Cross-Pollination (`SOP-19` + `Law 5` Stage A -> B)
1. Strip domain labels to raw mathematical/computational operators (Stage A -> B; zero vocabulary smuggling!).
2. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` for BOTH portals (saving JSON outputs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/portals_nous_zenodo/`) against our `epistemic_rag.sqlite` 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliSense`, `math0`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Hikma`, plus `continuum`/`fractals` and `LPI-159`/`LPI-160`).
3. For every high-signal theorem, open PR, conjecture, proof artifact, or dataset found:
   - Assess novelty (`N0`/`N1`/`N2`), proof/verification hygiene (any sorrys, missing guards, sharpenable bounds, or false-bedrock walls?),
   - Identify **exact-operator cross-pollinations** with our repos (`math0`, `continuum`, `fractals`, `bayt-al-hikma`, `siliquant`, `aletheia`) AND any high-value contribution opportunities (`SOP-23` — log only, do NOT open any 3rd-party PR!).

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/portals_nous_zenodo/`)
1. `REPORT_PORTALS_NOUS_ZENODO.md` (full inventory of branches, open PRs, Zenodo contents, stripped operators, `SOP-19` interposition hits, and top actionable follow-up strikes).
2. `SUMMARY_PORTALS_NOUS_ZENODO.md` (strictly `<= 30L`: exact counts of branches/PRs/files, Zenodo record summary, top 5 cross-pollinations/opportunities with file/URL refs, and any honest dead ends).
