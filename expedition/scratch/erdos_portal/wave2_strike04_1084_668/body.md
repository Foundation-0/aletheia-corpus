A missing contact contributes one to a local degree deficit. How much area can it expose? On the sphere of directions about a site in three dimensions, a graph one edge short of a triangulation has just one quadrilateral face. The exposed patch would have to fit inside that face, and its perimeter gives a useful obstruction.

## Written arguments

* [Three dimensions](https://github.com/Foundation-0/incentre-lattices/blob/f1dc2f1797c1b48b63db608bd299e2359326bb9f/erdos_1084_668/contact3.md) gives $f_3(n)<6n-(7/2)n^{2/3}$ for every positive $n$. I used the covering and truncated Voronoi estimates of [Bezdek and Reid](https://arxiv.org/pdf/1210.5756). Their unrestricted coefficient is 926/1000.
* [Surface area](https://github.com/Foundation-0/incentre-lattices/blob/f1dc2f1797c1b48b63db608bd299e2359326bb9f/erdos_1084_668/surface.md) derives the cap inequality in [Bezdek's Conjecture 3.11](https://arxiv.org/pdf/1102.1198#page=16) by rotating a kissing code. It gives all-order defect coefficients 16/5, 71667/10000 and 200841/10000 in dimensions 4, 8 and 24. [The lattice cuts](https://github.com/Foundation-0/incentre-lattices/blob/f1dc2f1797c1b48b63db608bd299e2359326bb9f/erdos_1084_668/lattice.md) bound the other side. The sharp unrestricted coefficients remain open.
* [The planar calculation](https://github.com/Foundation-0/incentre-lattices/blob/f1dc2f1797c1b48b63db608bd299e2359326bb9f/erdos_1084_668/plane.md) lifts the graphs of [Alexeev, Mixon and Parshall](https://arxiv.org/pdf/2412.11914v2) to congruence classes. On 18 points 35 classes give 34 distance multisets. The two remaining alternatives on the same graph have different sums of squared distances at their degree-three sites. The witness list retains one per spectrum.
* [Extensions](https://github.com/Foundation-0/incentre-lattices/blob/f1dc2f1797c1b48b63db608bd299e2359326bb9f/erdos_1084_668/extension.md) exhaust the 45 classes on 22 points with 60 unit pairs and a degree-three site. The larger upper-bound computations are external. [The moving blocks](https://github.com/Foundation-0/incentre-lattices/blob/f1dc2f1797c1b48b63db608bd299e2359326bb9f/erdos_1084_668/motion.md) give highly connected examples with vanishing relative loss. Whether the number of exact maximisers tends to infinity remains open.

## Evidence and scope

The proofs are written arguments for review. The finite checks use integer and rational arithmetic. I searched the problem pages and forums, arXiv, Hexagon and recent public computations. [Bezdek and Khan](https://arxiv.org/pdf/1601.00145) already give a general surface-order estimate. [Strachan](https://arxiv.org/abs/2609.31331) treats the FCC asymptotics. The planar note compares the existing flexible examples, uniqueness results and classifications at twenty points. I make no priority claim.

Only `erdos_1084_668/` is added. No existing checker, workflow or certificate changes. The new verifier is separate from the repository-wide build.

```sh
cd erdos_1084_668
python3 -I -B verify.py | cmp - CERT.json
python3 -I -O -B verify.py | cmp - CERT.json
python3 -I -B -W error verify.py | cmp - CERT.json
```

All three runs reproduced the same certificate. The 78,941 checks include 78,873 independent comparisons and 20 rejected algebraic mutations. At dimension 24 the independent check uses a section and the full shell moments. The graph input is pinned by digest. The calculation does not repeat the original extremal graph search.

AI assistance was used for mathematical exploration, proofs, implementation, checking and drafting. Human review is outstanding.
