# Brief: Full T0 Excavation of `https://www.mmaaz.ca/writings/tensorgeometry.html` & `https://rysana.com/ftlc` (SOP-10, SOP-18, SOP-19)

Target directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_1225/` (mkdir -p).
Output reports:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_1225/PORTAL3_MMAAZ_TENSORGEOMETRY.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_1225/PORTAL4_RYSANA_FTLC.md`

## Mandatory Excavation Steps (NO SKIMMING — FULL T0!)
For EACH URL (`https://www.mmaaz.ca/writings/tensorgeometry.html` and `https://rysana.com/ftlc`):
1. **Raw T0 Fetch (public only, never bypass CAPTCHAs):**
   - Fetch full HTML/text (and any embedded JS/JSON/PDF/GitHub/arXiv links it points to, depth 1 -> 2!). If a page is JS-rendered or returns a challenge, document that honestly (do NOT bypass any anti-bot/CAPTCHA gate) and fetch any openly linked GitHub/arXiv/raw docs instead.
   - Check the author's other writings on `mmaaz.ca` and `rysana.com`, plus any linked GitHub/HF profiles (`isPrivate==false`, `SOP-10`/`SOP-18`)!
2. **Exact Extraction:**
   - Capture every mathematical definition, formula, theorem, construction, diagram/algorithm structure, and claim verbatim (no hand-wavy summaries).
3. **Stage A -> B Bare-Operator Interposition (`SOP-19` & Law 5):**
   - Strip vocabulary to bare operators/invariants/obstructions.
   - Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "<portal>" --text "<bare-operator summary>" --json` for EACH portal and log all pillar hits, exact-operator transfers, and obstructions.
   - Specifically check convergences with our active pillars: `math0`, `continuum` (`phi-keystone`, `industrial-operators`), `definition`, `SiliQuant`/`Weft`/`HoloSphere`, `LPI-358..361c` (equidistance/equilibrium/metriplectic/industrial geometry), and `LPI-357` (MoE / quantization / inference).
4. **Output Format:** Start each report with a <=20L executive receipt header (exact claims, key equations, nested links, top convergence hits, why-peel hooks), followed by complete T0 notes. Print SHA-256 of both reports at exit.
