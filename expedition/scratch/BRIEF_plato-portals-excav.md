# Brief: plato-portals-excav

Role: Portal excavator, domain-stripped interposer (SOP-18/19), and prior-art cartographer for 3 new Plato's Key adjacent portals + synthesis prep for publishing our own Plato's Key / HBRI paper.

## Targets
1. `https://arxiv.org/pdf/2610.12871` (also check `/abs/2610.12871` and `/html/2610.12871v1` if available)
2. `https://www.alphaxiv.org/pdf/2611.shared-representations-scientific-discovery` (also try alphaXiv MCP tools `get_paper_content` / `discover_papers` or web/curl public fetch if accessible; never bypass CAPTCHAs)
3. `https://arxiv.org/html/2612.05815v1`

## Tasks
1. Fetch and read all three portals in full (extract titles, authors, dates, exact theorems/definitions/operators, empirical setups, quantitative claims, code/repo URLs, and depth-1 outbound links per SOP-18).
2. Run Turn-0 domain-stripped interposition (`SOP-19`):
   `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json`
   across all 7 pillars + `Foundation-0/bayt-al-hikma` (`SOP-16`).
3. Cross-compare all three papers directly against our verified Plato's Key / HBRI findings:
   - Read our HBRI Stage-1 report/audit (`AUDIT_HBRI_STAGE1_R3_DEC05.md`) and `HBRIIntertwiner.lean` (`353/353 []` Pure-Init Lean `4.36.0` in `Foundation-0/aletheia-frontier-specs`, covering independent `ccaOperator` vs read-weighted `hbriOperator`, CSR sparse-edit zero-spillover vs dense spillover, and constructive Gaussian-elimination bottleneck holonomy obstruction `forall d_hub < d_true`).
   - Also check any prior Plato's Key / Ladybug Memory notes in `$HOME/Projects/expedition/cartography/frontier_portals.md` and `studies/`/`tracks/`.
   - Classify exact novelty (`N0`/`N1`/`N2`) of each of our mechanisms vs the 3 papers (zero vocabulary smuggling, Law 5).
4. Check linked public repos of those 3 papers (`SOP-9`/`SOP-23`) for open issues, branches, or verifiable fixes/extensions.
5. Write comprehensive structured report + exact publication outline (target venues/preprint/GitHub+HF artifact package, theorem map, positioning vs 2610.12871, 2611.shared-representations-scientific-discovery, 2612.05815v1, Plato's Key, Ladybug Memory) to:
   `$HOME/Projects/expedition/scratch/PLATO_ADJACENT_PORTALS_REPORT.md`
6. Update `$HOME/Projects/expedition/cartography/frontier_portals.md`, `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`, and append timestamped Preregistration Amendment + SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (`SOP-7`/`SOP-12`).

## Constraints
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/scout.md` if present; stay `<350K` context (`rg -n`, `<=120L` slices).
- Zero host paths (`[REDACTED_SECRET:unix_home_path]`) or secrets in public-facing outlines; no CAPTCHA bypass.
- When done, post a concise `<=8L / <=1,500 B` `[done]` message with report path, SHA-256, key findings, and exact novelty verdicts, followed immediately by `swarm_wait`.
