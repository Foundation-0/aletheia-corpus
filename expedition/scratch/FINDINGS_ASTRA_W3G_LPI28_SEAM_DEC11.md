# ASTRA W3G · LPI-28 · 11 Dec 2026
Local repository `astra-w3g-lpi28-seam` at `e9e24a4a32286b69d42df8701dec049098c465c5`, clean with no remotes.
## Seam simulation
26 open TTFs × 256 code points yielded 4,912 outlines and 1,782 holed glyphs, including all 20 targets per font.
1,870 holed components and 2,071 holes produced 1,870 bridge, 1,870 two-piece and 200 strip checks.
2A = Σ(xᵢyᵢ₊₁ − yᵢxᵢ₊₁). Opposed seams cancel, so ΣA(Pₖ) = A(outer) − Σ|A(Hⱼ)|.
Exact error 0, identical boxes and directed boundaries, unit-box float error <1e-12, 6,623,140 half-open grid probes.
Zero improper crossings. Two-piece and strip polygons are simple. A doubled zero-width slit is necessarily weakly simple.
Patch dry run and temporary application passed with zero fuzz. All 156 in-memory extractor comparisons passed.
## Synthetic CAD to BOM
vᵀMv = ax² + 2bxy + cy² = ℓ². Require (u×v)(v×w)(w×u) ≠ 0, a > 0, ac > b² and consistent dimensions.
s = √(UᵀMU) ∈ tick bounds ∩ ⋂ᵢ[lᵢ/dᵢ,hᵢ/dᵢ]. Bar load = Σcuts + (n−1)kerf ≤ stock.
USD [L,U] maps to cents [⌊100L⌋,⌈100U⌉]. Independent SKU and stock oracle checked 56 scale regimes.
48 ACCEPT, 24 ABSTAIN, 0/72 silent errors. MUST_ABSTAIN recall 24/24 with exact codes across eight fault types.
32 nonzero scale widths, 8 threshold crossings. All 24 pairs satisfy apply(A,Δ)=B and apply(B,inverse(Δ))=A.
R5 killed 27/27 mutants. No bare assertions. Normal, optimized and warnings-as-errors isolated stdout identical.
CPU only. An early font probe reported 369,856 KiB peak RSS, exceeding 300 MiB. Capped final runs peaked at 62,292 KiB.
## Law-4 limits
Exact on polygonized fills. Cubic control boxes differ by 0.03 pt on Adwaita Sans Italic in both probe orientations.
Synthetic OCR confidence and material rules only. No driver equivalence, PDF round-trip, training transfer or field accuracy claim.
## SHA-256
- autocad_hole_seam.py `c152ea799537567a60b174726c2d0473ea759f14ac8d9a6dcf560eba3bbd059b`
- patches/tt_outline_font_seam.patch `fad80fefc9fdc1ea6252d3296b9f3e8ea6d93d7801942c978a2fc73376e4c5f1`
- e2e_bridge.py `e31bbd96fab2b374197b137e7c9298f1a401cc12274d1c0bfb05c9f47e99b4b7`
- examples/e2e_review.html `3bbb636d55eda1600938e912130fc64e0254b0935c235373b223aa2b043ab3ac`
- evidence/verification.stdout `b3fcbccc89990eae1030ddb79ac12d59d1f3f45413eee190e5c4bfabb3e63a16`
- SHA256SUMS `dfdefde070498274e51c6a5a9c6751867a7b6a2291443dbdfe9d2fc8d4202db4`
