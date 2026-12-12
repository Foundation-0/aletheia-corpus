# Wave 3G · LPI-28 AutoCAD TTF Hole Seam-Slicing Fix + Synthetic End-to-End CAD-to-BOM Bridge

You are working inside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3g-lpi28-seam` (create this fresh local git repo; NO remotes, NO pushes, NO PRs, NO Lean/Lake builds, NO GPU, NO paid APIs). Keep RAM < 300 MiB and run strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Ironclad Confidentiality Constraint
- **NEVER access, list, read, or reference `[REDACTED_SECRET:unix_home_path]/private-data/` or any client file, name, address, or price.**
- Inspect ONLY public/synthetic local repos:
  1. `[REDACTED_SECRET:unix_home_path]/Projects/blueprint-vcsg` (specifically `src/.../tt_outline_font.py`, `vcsg_extract.py`, `synth_cad_gen.py`, `pipeline.py` — READ-ONLY! Do NOT modify `[REDACTED_SECRET:unix_home_path]/Projects/blueprint-vcsg` directly; emit a verified drop-in patch + standalone module in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3g-lpi28-seam`).
  2. `[REDACTED_SECRET:unix_home_path]/Projects/astra-w2b-cad-cert` (exact rational 2D CAD affine-scale & topology verifier — READ-ONLY).
  3. `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3d-railing-bom` (exact rational cutting-stock railing BOM & revision-delta engine — READ-ONLY).

## Scientific & Engineering Mission (2 Concrete Deliverables)

### Part 1 — Exact AutoCAD PDF TTF Hole Seam-Slicing Simulator (`autocad_hole_seam.py` + drop-in patch for `tt_outline_font.py`)
Our Stage-2A.5 real-CAD transfer diagnostic identified the single remaining geometric domain gap before launching 10k training:
- AutoCAD's PDF driver exports filled TrueType glyphs that contain interior holes (`A, B, D, O, P, Q, R, 0, 4, 6, 8, 9`, plus lowercase `a, b, d, e, g, o, p, q` if in vocab) by **seam-slicing the outer contour + inner hole contour(s) into touching non-overlapping simple polygons** (e.g., splitting `P` into an `F`-like stem + closed `)` lobe, or splitting `O`/`0`/`8`/`B` across horizontal/vertical/bridge seam cuts so the PDF uses nonzero/simple fills without even-odd holes).
- Build a mathematically exact, deterministic, pure-Python stdlib (`fractions.Fraction` / exact integer/rational geometry — zero external deps!) **Hole Seam-Slicing Engine**:
  1. Given a TTF glyph's outer CCW contour and 1 or more inner CW hole contours (matching the exact contour representation in `[REDACTED_SECRET:unix_home_path]/Projects/blueprint-vcsg`'s `tt_outline_font.py`), implement **3 realistic AutoCAD-style seam-slicing topologies**:
     - `bridge_cut` (zero-width keyhole slit joining hole to outer boundary along horizontal/vertical minimum-distance chord, creating 1 simple polygon),
     - `two_piece_slice` (vertical or horizontal sweep-line cut bisecting the hole(s) into 2 touching non-overlapping simple polygons — the exact `P -> F + )` and `O -> ( + )` failure mode!),
     - `multi_hole_strip` (for `B`, `8` with 2 holes: 2–3 touching simple strips/polygons).
  2. **Exact Conservation Proofs (Tested Across ALL 26 System Open-License TTFs used by `tt_outline_font.py`, ALL hole-bearing glyphs in vocab!):**
     - Exact signed shoelace area conservation: $\sum_k \operatorname{Area}(P_k) = \operatorname{Area}(P_{\mathrm{outer}}) - \sum_j \operatorname{Area}(H_j)$ (`0` rational error on polygonized outlines, and `<1e-12` if float-checked after conversion).
     - Exact point-in-polygon union equivalence on a dense rational test grid (interior points of outer \ holes lie in exactly 1 piece; hole interior points lie in 0 pieces; exterior points lie in 0 pieces).
     - Zero self-intersections inside every output piece, and exact preservation of glyph bounding box (`xmin, xmax, ymin, ymax`).
  3. Generate a clean, verified unified diff `patches/tt_outline_font_seam.patch` (tested cleanly via `patch --dry-run` against a temporary copy of `blueprint-vcsg`'s `tt_outline_font.py`, NEVER modifying `blueprint-vcsg` in place!) that adds configurable AutoCAD seam-slicing augmentation (`seam_prob`, deterministic seeded RNG) to `tt_outline_font.py`, plus exact compatibility test running `vcsg_extract` on sliced vs unsliced glyphs!

### Part 2 — Pure-Synthetic End-to-End `Vector Sheet -> Exact Affine-Scale Cert -> Exact Interval Cutting-Stock BOM` Bridge (`e2e_bridge.py`)
Connect the verified pure-math engines from `astra-w2b-cad-cert` and `astra-w3d-railing-bom` into ONE seamless, end-to-end, fail-closed synthetic blueprint-to-quote verifier pipeline:
1. Synthesize a rich suite of `>= 60` multi-balcony/stair/gate synthetic vector CAD drawing jobs (including `>= 15` adversarial `MUST_ABSTAIN` failure cases: inconsistent dual scales, rank-deficient collinear scale anchors, unclosed/dangling balcony spans, conflicting revision callouts, over-stock single piece exceeding max extrusion bar length, negative/zero clearances, ambiguous seam-sliced glyph OCR with low confidence).
2. Extract vector runs & dimension anchors -> verify exact affine scale recovery + ambiguity check (using the exact rational equations from `astra-w2b-cad-cert`) -> propagate scale/measurement interval bounds `[L, U]` directly into `astra-w3d-railing-bom` cutting-stock optimization & exact USD cent intervals `[floor(100*L), ceil(100*U)]` + deterministic `ACCEPT` / `ABSTAIN(reason_code)` decision!
3. Prove **0/N silent quote errors** across the entire synthetic + adversarial suite, **100% `MUST_ABSTAIN` recall** with exact reason codes, exact bidirectional revision delta round-trip (`apply(B, inverse(delta)) == A`), and generate an interactive single-file HTML estimator review sheet `examples/e2e_review.html`.

## Verification Rigor (Mandatory)
- Zero bare `assert`s anywhere in Python (`if not ...: raise ...`).
- `3x` Python parity: byte-identical verification stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
- R5 mutation testing: `>= 20` independent mutants (area leak, hole drop, wrong winding, bad scale recovery, dropped abstain guard, kerf omission, cent-rounding flip) — verify `100%` killed!
- Generate `SHA256SUMS`, verify `sha256sum -c SHA256SUMS`, commit cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3g-lpi28-seam`.
- Write a crisp `<=35`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3G_LPI28_SEAM_DEC11.md` with exact equations, counts, mutant kill ratio, Law-4 caveats, commit hash, and key SHA-256s.
