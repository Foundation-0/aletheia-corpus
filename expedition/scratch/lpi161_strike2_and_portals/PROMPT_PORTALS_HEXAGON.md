# LPI-161 Portal Excavation B: HexagonMath 2612.03803v1 & 2612.03876v1

## Mission
Excavate two new HexagonMath preprints thoroughly under Aletheia Laws 1–5 + SOP-10 (author graph), SOP-16 (historical corpus), SOP-18 (nested outbound links/repos), and SOP-19 (Turn-0 domain-stripped interposition):
1. **Portal P3:** `https://hexagonmath.org/2612.03803v1`
2. **Portal P4:** `https://hexagonmath.org/2612.03876v1`

## Execution Steps
1. Fetch both URLs (plus any linked PDF/HTML/LaTeX/GitHub/Lean code repos referenced inside them; public-only, zero CAPTCHA bypass!). If PDF, extract text cleanly via `pdftotext` or Python (`pypdf`/`pymupdf` if available) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/portals_hexagon/`.
2. Read the FULL main theorems, proof mechanisms, constants, obstructions, and open problems of BOTH papers (never skim abstracts only — `K-11` anti-skim!).
3. Check outbound links (`SOP-18`) and author GitHub/public works (`SOP-10`).
4. Strip domain labels to exact mathematical operators (`Law 5` Stage A -> B; zero vocabulary smuggling) and run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` for BOTH papers against our 7 pillars (`epistemic_rag.sqlite`).
5. Apply a fast **4-Test False-Bedrock & Unlock Check**:
   - Do either of these papers collide with, sharpen, or get sharpened by our recent proofs (`math0#191` Universal Curvature-Rigidity, `continuum#87/#88` TapTripod/SchurGreenMaster, `fractals#71` SabraPrime, Erdős tracks, `LPI-159` neural mediums, `LPI-160` False-Bedrock list, `incentre-lattices`, `Bayt al-Hikma`)?
   - Identify concrete falsifiable exact-Q or Lean 4 follow-up strikes (or honest `NO_TRANSFER` verdicts if no exact operator bridge exists).

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/portals_hexagon/`)
1. `REPORT_PORTALS_HEXAGON.md` (full technical digest of both papers, exact main theorems/formulas, outbound links/repos, `SOP-19` interposition hits, exact-operator transfer/obstruction analysis, and top ranked follow-up strikes).
2. `SUMMARY_PORTALS_HEXAGON.md` (strictly `<= 30L`: exact titles/authors/main theorems of both papers, linked code/Lean repos if any, top exact-operator cross-pollinations, and honest kill/no-transfer calls).
