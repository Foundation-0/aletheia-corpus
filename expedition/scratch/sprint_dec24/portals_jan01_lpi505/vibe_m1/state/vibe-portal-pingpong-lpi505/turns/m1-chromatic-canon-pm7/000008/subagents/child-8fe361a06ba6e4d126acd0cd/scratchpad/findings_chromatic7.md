# n1_chromatic7 — Phase-1 read-only dissection of claimed χ(R²)=7 proof

Scope: read-only. No files edited, nothing posted, no lake build, no Grok/Lean/R4 boilerplate.
Base dir: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi505/raw_t0/n1_chromatic7/
Main text: text/chromatic7_real.txt (12,683 lines). Line refs below are to this file unless noted.

## 1. What is actually in the cache (verified facts)
- text/chromatic7_real.txt — full paper text (PDF→text; some "√" radicals detached onto adjacent lines).
- chromatic7.pdf, chromatic7_real.pdf — PDFs (not parsed here).
- oai/README.md — repo README: "raw research data… Some of the unformalized results could have issues."
- oai/formalization.yaml — catalog; claims PlaneColoring solution files (see §4 gap).
- oai/lean/ComparatorChallenges/PlaneColoring.lean — **a `sorry` STUB** (see §4).
- oai/lean/ComparatorChallenges/PlaneColoring.json — comparator config; points to a solution module.
- oai/lean/ComparatorChallenges/README.md — comparator instructions.
- oai/verification_contents.json — GitHub API *manifest* (names/SHA/size/URL) of the `verification/` supplement. **Metadata only — no source code is cached.**
- openai_math_tree.tsv — repo file tree.
- pdf.headers —HTTP headers only.

## 2. Proof architecture (claims, from the text)
- Theorem 1.1 (lines 22–30): χ(R²)=7; Borel 7-coloring exists; every Lebesgue-measurable 6-coloring has a positive-measure set of monochromatic unit pairs.
- Upper bound: Isbell hexagonal tiling, Proposition 3.1 (line 375) — Borel 7-coloring avoiding a distance interval.
- Lower bound strategy (lines 34–35, 126–127): reduce ARBITRARY 6-coloring → WEAK MEASURABLE 6-coloring via **external transfer theorem [34, Thm 1.3]** (= Theorem 5.1, lines 636–637). Then exclude weak-measurable 6-coloring.
- Measurable → closed "regular cover": Theorem 5.3 (lines 638–641), via stationary-law minimization (Sec 5.1–5.2, Lemma 5.4/5.5).
- Local geometry of 6-color cover: Sec 6 (palettes, live sets, Straddle Rule Lemma 6.1).
- **Computational classification** (the heart):
  - Sec 8 (line 1615): monadic SAT; Proposition 8.1 solver guarantee (~line 1660). "Only a negative answer certifies an exclusion."
  - Sec 10: exclude multiplicity-six (Theorem 10.1) via sixfold.py.
  - Sec 16 (line 4517): "Book" of square/pair/ray tables (score.py/scoredata.rs).
  - Sec 18 (line 5112): worlds / crown profiles (worlds.rs).
  - Sec 27 (line 7075): Theorem 27.1 Band Theorem (line 7081); **Corollary 27.2 (line 7148): no fivefold point** — proof rests on "This assertion passed in the computation" (~line 7152); final live-Voice counts (D,P,T,S)=(15,0,68,113), 16,026 squares (line 7156).
  - Sec 29 (line 7635): **Theorem 29.1 Ribbon Theorem (line 7640)** — signs constant unless 6-cycle; called "the last use of computation" (line 272). Lemma 29.2 distance bounds.
- Cover → plane map / skeleton: Part V (Sec 32–36).
- **Two obstructions** (case split on wheel-5, Sec 2.4 line 289):
  - Part VI (no wheel-5): winding around two holes; Lemma 41.3 winding test (line 11250); contradiction Sec 42.
  - Part VII (wheel-5 present): icosahedral transport → positive curvature; Lemma 44.1 orbit infinite (line 11940), Lemma 44.2 centers multiplicity one (line 11954), **Lemma 44.4 (line 12058): valence-5/10 triangulation with no adjacent 10-valent vertices is FINITE** (Bonnet–Myers-style diameter ≤ π); applied at line 12108 to contradict Lemma 44.1. Remark 44.5 total-curvature alt proof (line 12128); Proposition 44.6 sharp bounds (valence ≤11 → ≤84 vertices; valence 12 admits infinite example).
- Conclusion (lines 12112–12116): no weak-measurable 6-coloring → (Thm 5.1) no proper 6-coloring → + Prop 3.1 → χ=7.
- Appendix A (line 12216): reproduction instructions; recorded run 20m40s, CPython 3.12.13/rustc 1.95.0; book digest 324bc7e6…; Table 2 counts; A.3 scope.

## 3. Finite unit-distance graph?
- **Corollary 4.1 (line ~456): a finite 7-chromatic unit-distance graph EXISTS — but the proof is non-constructive** (de Bruijn–Erdős compactness) and states explicitly (line 473): "This argument gives no explicit witness or upper bound on its size." → NO explicit finite obstruction is exhibited (contrast de Grey's explicit 1581-vertex graph for the 5-color bound, lines 66–71).
- Background finite graphs described (Sec 1.1): Moser spindle (lines 55–60), de Grey hexagon+center (lines 66–71), Heule 553 / Parts 509 vertices.

## 4. FATAL GAPS / single points of failure (ranked)
(G1) **No machine-checked proof exists; the Lean artifact is a `sorry`, and the referenced solution module is ABSENT from the repo.**
  - PlaneColoring.lean lines 20–23 header: "The answer is fixed at seven and the proof is left as a placeholder"; lines 50–54: `theorem HadwigerNelsonProblem : χ(ℝ²) = … := by sorry`.
  - PlaneColoring.json: "solution_module": "OAI.Geometry.PlaneColoring.Erdos508".
  - formalization.yaml lines 2309–2311 claim file `OAI/Geometry/PlaneColoring/Erdos508.lean`; line 1735 claims `OAI/Geometry/PlaneColoring/Five.lean`.
  - openai_math_tree.tsv contains ONLY `lean/ComparatorChallenges/PlaneColoring.{json,lean}`; `grep -c "lean/OAI/Geometry"` = **0**. The solution module and Five.lean do not exist in the tree. → Any "formalized/verified in Lean" claim is false; the catalog references non-existent files.
(G2) **The entire lower bound is computer-assisted and the code is not in the cache / not independently reproducible from these materials.** verification_contents.json is only a GitHub manifest (no source). Load-bearing Corollary 27.2 and Theorem 29.1 rest on computational assertions. A.3 (line ~12300) narrows the guarantee: "Only False certifies an exclusion. Neither True nor None carries a logical guarantee," and "We rely on the compiler, interpreter, standard libraries, operating system and hardware to function correctly."
(G3) **Single external point of failure for the FULL (arbitrary-class) problem: the transfer theorem [34, Thm 1.3] (Theorem 5.1).** The 240-page geometric/computational argument only excludes WEAK-MEASURABLE 6-colorings; the step to arbitrary color classes is entirely outsourced. If [34] fails, the proof yields only the measurable/Borel case, not Hadwiger–Nelson.
(G4) **No explicit finite 7-chromatic unit-distance graph** (Corollary 4.1 non-constructive) — no checkable finite witness is produced.

Note on (G1)-(G4): these are fatal to any *verification/reproducibility* claim. I did NOT find a confirmed *mathematical* error in the informal argument from the cache; the portions I checked are internally consistent (below). A definitive mathematical gap would require reproducing the computation (code absent) or line-by-line review of Parts I–VII.

## 5. Exact adversarial probe — RUN, results (verified facts)
Probe: scratchpad/probe_chromatic7.py. Pure int/Fraction; coordinates in Q(√3) as (a,b)=a+b√3. No floats.
- Hexagon+center wheel W7 (de Grey's "hexagon with its center", lines 66–71): all 12 edges (6 rim + 6 spokes) have squared-distance EXACTLY 1; no accidental extra unit pairs; **χ(W7)=3 exactly** (a single wheel is only 3-chromatic — consistent with the text: the χ≥5 obstruction comes from the *assembly* of many hexagons, not one wheel).
- Moser lozenge = K4−e (lines 55–60): all 5 unit edges exactly 1; long diagonal |OT|² = 3 exactly (|OT|=√3 — confirms line 60's "length 3" is a detached-√ extraction artifact for √3); in all 6 proper 3-colorings the two tips share a color (tip-forcing confirmed exactly) — this is the engine of the spindle's χ≥4.
- Density claim (line 106): open disks r=1/2 on 2Z² — distinct-disk distance >1 (strict, open), within-disk <1 (strict) ⇒ unit distance avoided; density π/16 > 1/6 confirmed exactly (π > 8/3).
- Positive-curvature arithmetic (Lemma 44.4 / Prop 44.6, lines 12058–12145) checked by hand: center triangle 34°+73°+73°=180°; center sum 10·34=340<360; normal sum ≤4·73+60=352<360; valence-11 variant 11·32=352, 4·74+60=356<360; **valence-12 → 12·32=384>360 breaks positive curvature** (matches "valence twelve admits an infinite example"). Internally consistent.

## 6. Recommended tiny exact probe (to falsify/stress the proof)
Best adversarial target = the finite-obstruction thread the proof invokes but never exhibits:
1. Extend probe to the FULL Moser spindle in Q(√3,√11) (4-tuple Fractions; the two far tips need angle arccos(5/6) ⇒ √11) and exhaustively confirm χ=4 — validates the "finite obstruction" method at the largest exactly-checkable scale the text describes.
2. Exact integer re-derivation of the Lemma 44.4/Prop 44.6 angle-sum bounds and the valence-12 curvature threshold (all integer degree arithmetic) — confirms the Part VII contradiction is arithmetically sound and locates the exact breaking point.
3. If the `verification/` source is ever obtained: re-run `sha256sum -c original.sha256 && bash verify.sh` and independently re-implement the Proposition 8.1 monadic-SAT checker (a `False` must come with a valid clause core) — this is the only way to audit load-bearing Corollary 27.2 / Theorem 29.1.

## 7. Claims vs verified — quick legend
- VERIFIED (from cache/probe): Lean stub is `sorry`; solution module absent from tree; verification source absent (manifest only); W7/lozenge/density/curvature arithmetic exact.
- CLAIMED (not independently verified): Theorem 1.1 itself; transfer theorem [34]; all computational counts (Table 2, digest); Corollary 27.2; Theorem 29.1; both obstruction contradictions.
