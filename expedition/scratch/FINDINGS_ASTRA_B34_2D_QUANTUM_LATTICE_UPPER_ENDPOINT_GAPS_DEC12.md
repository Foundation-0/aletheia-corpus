# Exact local spectral gaps on lattices and graph covers
[PR #37](https://github.com/Foundation-0/point-charges/pull/37) · `ed34df98a7c7bc51a35bdb554bcd78d63034a68f` · `feat/2d-lattice-upper-endpoint-gaps` → `main` · 1 commit, 20 files under `studies/lattice_spectral_gaps/` only.
Strict local thresholds in patch order. K = uniform Knabe counting, W = weighted support square, C = joint endpoint with radius m. K/W are same-cover tests. All three have matching class duals.
| Patch | K | W | C |
|---|---|---|---|
| Open sites 4,5,6,7 | 1/3,1/4,1/5,1/6 | 3/10,1/5,1/7,3/28 | 8/27,15/76,12/85,7/66 |
| Square rough sides 2,4,6,8 | 1/2,1/4,1/6,1/8 | 1/2,2/9,1/8,2/25 | 1/2,127/572,431/3450,341/4264 |
| Square full sites 2×2,2×3,3×3,4×4 | 3/2,1,2/3,5/12 | 3/2,19/20,21/32,117/305 | 3/2,114/121,238/363,3679/9604 |
| Same with straight gaps ≥5/6 | 2/3,11/21,7/18,5/18 | 2/3,21/41,5/14,2/9 | 2/3,68/133,1045/2934,427/1926 |
| Honeycomb hexagons 1,2,3,ring with spokes | 1/2,4/11,3/10,1/4 | 1/2,44/137,25/104,1/5 | 1/2,468/1463,147/614,47/236 |
| Triangular triangle,diamond,wheel | 25/12,2,3/2 | 25/12,111/56,3/2 | 25/12,333/169,3/2 |
| Same with 120° and straight gaps ≥9/10 | 4/5,17/25,9/20 | 4/5,19/28,36/85 | 4/5,2052/3025,693/1640 |
| Vertex stars on all three lattices | 1/2 | 1/2 | 1/2 |

Open shorter ends suffice at 5/17,7/36,5/36,2/19. Lemm–Mozgunov G=2/(k+√(k²+binom(k,3))) lies strictly between W and K, k=n−1. Path dual gives α≤1/(N−1) at threshold.
Square rough sides n=4,6,8 have Gosset–Mozgunov Eq. (62) 3/13,15/116,7/85. For every even n>2, C<W=8/(n+2)²<GM. Published open rhomboids and slanted grids use different inputs.
Plane dual with support last has Bx=u, S=uᵀx, T=1ᵀB1, C=(mM−T)/(MS−m). Minimal support and Schur ranks r,r−1 at fixed bond moments. Endpoint atoms obstruct every positive gain in class.
Full rectangles and triangular clusters without extra gaps allow one marked boundary edge per square plus vertex squares. Shell weights on rough squares. Free profiles on honeycomb and pair-augmented covers.
Matching model gives exact M=5,6,6 on dimer, triple and outgoing hexagon, C=204/641,285/1198,23/116 respectively. Polarised AKLT reaches m. Separate noncommuting honeycomb model saturates 1/3, checked on 4,096 states.
Graph K₂,₂,₂,₂ raw lower-only −2 → trace 16/7 → exact radius 4, with catalogue duals. Enforcing disjoint caps pushes trace to −16/23. Oppenheim and actual gap 6. K₅ minus one edge 0 → 3 exact.
Cycle 1000 and honeycomb 968 give zero. Grid 900 gives 0 → 1/24 with winding rows. S₆ transpositions 720 and Hamming 1000 reach exact 6 and 10. Weighted prism 2 vs 4, frustrated prism 3/2 exact.
Cubic PSL₂(5,7,11) at 60,168,660 vertices give vacuous −2. Independent 128-step bounds ≥31/250,43/500,31/1000.
CPU only, WEIGHTS=0. C11/GMP -O3 strict and ASan/UBSan agree. 1,000 × (36 moment + 45 LDL checks) in 1,485,896,241 ns, 672 passes/s, 3,708,802,555 TSC ticks, 2,680 KiB RSS.
PASS `bash studies/lattice_spectral_gaps/check.sh`, Python 3.12.16, 15,493,710,429 ns, 152,324 KiB peak child. Isolated -I -B, -I -O -B, -I -B -W error with regeneration and rejection controls.
PASS interval and known examples, Arb on committed and rebuilt certificates, negative controls, Juno suite. Same study passed on Python 3.10.22, 3.11.18 and 3.14.8.
Independent review found no float divisions. Documentation matches certificates. Direct midpoint autocorrelations passed for every even n from 2 through 24.
GitHub CI pending, 4 jobs queued on this SHA. Existing workflows are unchanged and the new suite ran locally.
Bare form — on the support, (D−gG)(MG−D) ≥ 0 retains a negative D² term. For incidence blocks disjoint products vanish, so a negative patch coefficient can correct overlap using its upper radius.
