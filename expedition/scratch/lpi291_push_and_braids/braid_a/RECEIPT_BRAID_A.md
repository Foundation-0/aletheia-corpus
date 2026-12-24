# Rank-three cone receipt
For every $w\ge3$, join $m=\lfloor w/2\rfloor$ heptagon cycles and $w-2m$ independent heptagons scaled by $1/\sqrt2$. Clique number $w$, Gram rank three.
With $x=2\cos(2\pi/7)$, $\rho=(2+x)^2/21>21316/42525>1/2$.
$R\ge N/D=1-1/w+4m(\rho-1/2)/w^2$ and $\lim w(R-1+1/w)=2\rho-1$.
Upper arc $(E,F)=(5/16,1/32)$, $H=2r^3=1/32$. The integer family stays interior with $D-3L=261387886$ in its seed.
All 39 supplied projections are interior and off the singular line. One of 13 Gram matrices is DNN. Every supplied $N/D$ is strictly below $R$.
Equal moments can give opposite support verdicts. On the seven-cycle CP gives $1/2$ and rank-five DNN gives $1/(1+\cos(\pi/7))$.
Python passed all three requested modes with identical 1455-byte stdout and eight rejected tampers. No bare assertions or bytecode caches.
Lean 4.37.1 returned 0. All 14 pure Init theorems have empty axiom sets and no placeholders. Spectral and geometric arguments are in the report.
## SHA-256
```
28a406b1e09521cfd6faf6a147b8d026f67e2a187192f191c160dc1a2ddb0033  Python stdout
5d46d612d6c67e975a2c3410ba22a618c0ce50cce3bb120889484790cb30879c  Lean stdout
be0c747a59df6db5e693e5c1b50daed2f71331c799c07b85188267e9c8a7d698  BRAID_A_RANK3_CONE_OBJECT.md
a0656c2cbf41b10633d1dc8223fe8902889af351ee7729b661e4ef7212e82855  BraidAUniversalRank3.lean
9fff47666e2b64db320f4260535241e3bde913cd03fc32c71ff4680d192b35b2  verify_braid_a_exact.py
ff1c77d8bb44d911b8b870a3c86151573392f304b96091d8f02946c8977f500d  braid_a_moments.tsv
f20735cd934afd9f679ee77de1dc8f4464e42884e987255a8e5b7bf6a4c62159  braid_a_spectra.tsv
1ad8964d8d3a793c7958abaa9ab2960e57928ac012b08091e5693da80c2c714d  braid_a_moments.svg
41cd2d68d6a74fbbf36bfd727ab151bc83a68880815d0e442d703eb3326af31f  inputs/verify_cluster2_exact.py
```
