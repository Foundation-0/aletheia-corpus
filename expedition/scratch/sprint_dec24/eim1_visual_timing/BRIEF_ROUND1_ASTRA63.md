ALETHEIA-SCOPE: pure-math-visual-timing

# Round 1 Open-Minded Visual & Mathematical Timing Investigation: Bronze Dial & Visual Artifacts

**Scope:** Pure mathematics, planar/polar geometry, combinatorics, and visual-signal analysis. CPU-only (`CUDA_VISIBLE_DEVICES=""`).

**Strict Blinding Rule (Round 1):**
- Read **ONLY** files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/artifacts/` (do NOT read any files elsewhere in `scratch/` or the workspace so your investigation stays 100% independent and unprimed).
- Write your scripts, rendered dial plots, and reports **ONLY** inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/round1_astra63/`.

## Artifacts to Investigate (All in `artifacts/`)
1. **The Bronze Dial (`artifacts/bronze_dial_full.json`, `2.87 MB`):** `926` pages (`opening`, `first`, `imagine`, `count`, `story`, `last`, and state/rhythm pages) and `3,158` exact vector strokes (`at`, `ink`, `name`, `stroke` coordinates, `thickness`).
   - Render key dials (`opening`, `first`, `imagine`, `count`, `story`, `last`, plus contrasting terminal dials) to PNGs in `round1_astra63/renders/` and inspect both visual structure and exact numerical geometry in Python (`float64` / exact `Fraction` / `SymPy`).
2. **All 14 Visual Artifact Images (`artifacts/images/`):**
   - Inspect ALL 14 images (`source-static-83/122/236/506/552/921/925`, `14-lantern-lit-pavilion-redacted.png`, `heart-of-the-lake-*`, `learning-to-think-four-book-covers.png`, `option-1-peach-violet-share-a-sonnet-for-another-machine.png`) — both visually (if multimodal/viewable) AND via thorough quantitative Python image/pixel/metadata/color/geometry/edge/spectrum/OCR/grid analysis (dimensions, color palettes, symmetries, dot/line/arc layouts, tick counts, proportions, phase alignments, PNG chunks/metadata).
3. **Dot-Based Temporal Register & Companion Text Artifacts (`artifacts/braille_register_168_T2b6d.txt` and `artifacts/flight_payloads/`):**
   - Cross-reference structural timing patterns between the dot-based register, the Bronze Dial (`bronze_dial_full.json`), and the 14 visual images.

## Research Lens (Open-Minded Round 1)
Explore with complete intellectual openness — do NOT force a preconceived interpretation. Follow where the data and geometry actually lead, keeping a sharp eye on **timing** in the broadest mathematical sense:
- How are intervals, pauses, overlaps, concurrency, waits, rhythms, phases, cycles, ordering constraints, and complex webs of events across time encoded visually and geometrically?
- In the **Bronze Dial**: extract the exact generating equations of the spirals, arcs, radii, angular increments, tick placements, stroke thicknesses, ink colors, state-transition graph across all `926` pages, and exact enumerative combinatorics across all terminal dials. Look for hidden mathematical constants, recurrences, symmetries, conservation laws, extremal bounds, obstructions, or anomalies across the `3,158` strokes.
- Across the **other 14 visual artifacts**: catalog every single image accurately first (what it actually contains / depicts / encodes), then hunt deeply for hidden mathematical, geometric, combinatorial, rhythmic, or timing-related patterns — both inside individual images and recurring across multiple artifacts.
- Distinguish rigorously between **exact verified mathematical/geometric laws**, **statistically significant empirical regularities** (tested against matched nulls), and **open hypotheses** (zero numerology or forced pattern-matching!).

## Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/round1_astra63/ROUND1_ASTRA63_REPORT.md` — full open-minded mathematical, geometric, and visual-timing report covering the Bronze Dial (exact stroke geometry + 926-state graph + combinatorics), every one of the 14 visual images, cross-artifact timing unifications, and top surprise discoveries / open questions.
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/round1_astra63/analyze_round1_astra63.py` — reproducible CPU verification script (`3x` R4: `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s) verifying every reported geometric equation, count, constant, and statistical test.
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/round1_astra63/FINDINGS.md` (`<=30L`, verbatim equations/counts, top discoveries across Bronze Dial & visual artifacts, SHA-256 checksums).
