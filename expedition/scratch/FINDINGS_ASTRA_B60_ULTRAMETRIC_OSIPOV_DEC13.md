# Exact ultrametric quantisation and equilibrium obstruction
[PR 52](https://github.com/Foundation-0/continuum/pull/52) · signed off `0ecc70cc924a2a07a39b19092ab7a71e52d600f7` · 10 added files, +2,030/−0.
[Osipov, arXiv:2612.00614](https://arxiv.org/abs/2612.00614) · read only. Exact finite prefix trees, p = 2, 3, 5.
Open d < r cuts give clopen cells. Q_r preserves mass, Q_r² = Q_r and Q_s Q_r = Q_s for s ≥ r.
d_hat is the largest discrepant open level (zero for equality), equivalently the least agreeing closed cut. d_hat(μ,Q_r μ) < r.
The 64 two-point weights 2⁻ᵐ are pairwise unit-separated while W₁ to the limit falls to 2⁻⁶⁴.
γᵢ is the largest within-cell pure-response range over opponent tuples. Every restricted equilibrium lifts with gain ≤ γᵢ ≤ ωᵢ.
The four-leaf game attains γ = (1/3, 1/5). Finite separate affinity reconstructs the payoff from Dirac tuples.
The own-affine two-point threshold game has min max regret 1/2 at (1/2,1/2), proved by cases over the whole square.
Binary64 rounds 1/2 ± 2⁻⁵⁵ to 1/2, hiding gain 2⁻⁵⁴ and reporting d_hat 1/16 instead of 1. Rounding r = 1/2 + 2⁻⁵⁵ hides a unit gain.
16 paired synthetic trials · 256 leaves · 16 cells · mean γ in prefix / Euclidean Lloyd / spherical order.
Tree 0.062500 / 1 / 1 · equal tree-circle mix 0.149351 / 0.499293 / 0.499293 · circle 0.281635 / 0.196186 / 0.190664.
All 12 γ and response MSE tests gave raw p = 1/32768, Holm p = 3/8192 over 65,536 paired sign permutations. The panel crosses over.
KILL on the separate clustered control. Both rivals lower mixed γ from 0.126096 to 0.070717 and circle γ from 0.194465 to 0.017027.
Tree-feature Lloyd, uniform rank grid and nested 2-adic discs tie. A padded bank routes 10,240 active leaves to 80 cells with γ = 1/128.
Rejected 96/96 invalid cuts or metrics, accepted 32/32 valid reorderings. Both strict C11 builds matched 212 queries and rejected 13 bad streams each.
Three isolated Python modes gave identical JSON SHA-256 `3fb8e9e33ef2047f7a1179522bb11108c48ddcc557ced87921f5b1a986c5fd40`. ASan and UBSan clean.
Optimised in-memory C11 kernel measured 86,994,046 four-leaf certificates/s and 2,637,446 256-leaf certificates/s, excluding I/O.
Lean 4.36.0 pure Init · 29 theorems · all [] · lean and leanchecker --fresh Quantisation RC 0 · peak 163,692 / 122,304 KiB RSS.
Scope is finite rational support, common integer scales in Lean, two C opponent columns and synthetic routing. No general tree advantage or trained-bank claim.
Single non-blocking `gh pr checks 52` returned 8 with 25 pending. No follow-up poll.
