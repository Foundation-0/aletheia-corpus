# LPI-167 · Counting DAZE zeros

Counting bypasses the normalized inlet at a hypothetical off-line zero.
Let N count strip zeros, N₀ line zeros and R right-half-strip zeros, with multiplicities up to height T.
For a certified line count C ≤ N₀, the exact shortfall is N − C = 2R + (N₀ − C).
Even N − C ≤ 1 at arbitrarily large heights excludes all off-line pairs.

## What the archive gives

PDF (11.4) counts every arithmetic zero locally. The regularized spike trace recovers −ζ′/ζ.
PDF (12.33) gives a positive crossing form and explicitly requires separate multiplicity registration.
The uncut diagonal return has crossings at (arg ωₚ + 2πk)/log p, dense in every interval.
Its raw count is infinite. The piecewise strip return also jumps at the line on a single prime coordinate.
A selected sector or relative count needs both arithmetic soundness and an independent lower bound.

## What a pair does

For u = t − γ, B = (−δ + iu)/(δ + iu) has phase velocity −2δ/(δ² + u²) and full turn −2π.
PDF (12.26) at matching center and width is exactly 1/B, giving +2π. The symmetric product has constant phase.
B itself is inner. Contractivity alone permits its right zero. The inverse finite product has R negative squares.
Davenport–Heilbronn has a certified right zero near 0.80851718 + 85.69934849i, so N(86) − N₀(86) ≥ 2.
Henriksson’s degree-25 theorem also gives a pair. Its constructed branch varies the parameter by prime.
The fixed 1 < t ≤ 12/11 product has noninteger singular order at 1 and cannot serve as that example.

All three Python modes passed. Six Lean lemmas checked. The peer’s global counting equality remains open.

## Draft reply

Counting gets around needing a nonzero closed state at an off-line zero.
Which crossings count on the way out, given that the raw prime crossings are dense?
How do you show they’re zeta zeros and get the same total with multiplicity?
An off-line pair can hide on the line and gives a −2π turn in the Blaschke ratio.
What rules that out for zeta when Davenport–Heilbronn and Henriksson’s Selberg example both have off-line pairs?
