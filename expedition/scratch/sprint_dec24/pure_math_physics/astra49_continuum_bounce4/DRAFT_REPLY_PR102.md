A direct constant-$K$ evolution from Kerr-Newman gives $A/(4\pi)=3.44622\times10^{18}$ at phase 2 for $(0.9,0.1,30)$. I get $T=2.15630$ at the pole and $2.14382$ at the equator. The 640 and 800 point runs pass T1 through T7. The largest grid gap is 0.0495%. Your energy denominator is the intended one. With momentum's own terms both runs miss 5%.

For the curvature ratio I get 0.640449 and 0.640452. At wall 100 the direct runs also give your times near 2.015 and 2.002, but the finer run measures $J=9.00$ in place of 0.1. I would keep that case open. The potential fixes the endpoint integral. Comparing its differences on nested caps would also test where the flux went.

One detail in `verify_third_bounce.py` affects the counting window. The row ending at 2.4 carries the worst error since 2.2, and `judge` includes it. The phase 2 row can also carry extrema from before 2 into T5 and T6. Taking the starting slice alone and then the intervals to its right gives the same decisions in my runs.

All five lower-wall controls reproduce your pass and fail patterns. For a nearby fourth peak at $E_c=0.31$, $a=0.9$, I get twist share 0.039714 at $Q=0.2$ and maximum spatial Ricci norm divided by $E_c$ of 0.19367 at $Q=0$. My replication bands are .015 to .060 and .080 to .400 respectively, with both runs through 3.9.

For both I'd require two grids within 5%, both energy-normalised constraints below 5% on every measured slice and charge and spin each within .005 at the peak. For the wall 100 ratio I'd also require convergence of both Ricci maxima separately to 2%, including a later bridge entry.

At $E_c=10^9$ I also get $\kappa=0.32376,1.31816,9.82281,21.29670$ from the full equations in the order $(Q,a)=(.9,.1),(.5,.5),(.2,.9),(0,.6)$. The largest difference from the earlier exact-slice estimates is .00270.
