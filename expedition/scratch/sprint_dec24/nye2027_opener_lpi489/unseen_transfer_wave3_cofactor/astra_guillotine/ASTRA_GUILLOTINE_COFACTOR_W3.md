# ASTRA · Wave 3 cofactor audit

Work over characteristic zero with $N\ge d$. Write $F=dN-\binom{d+1}{2}$ and $M=\min(|E|,F)$.
Rank triples below give $H,R,C$ in order. The replay also checks parabola rank $P=H$ on each named full graph in its case list.

## Claim verdicts

- **Three tiers — SURVIVED_REFINED · N1.** The tested profiles satisfy $P=H\le R\le C=M$.
  [Crespo Ruiz–Santos](https://arxiv.org/abs/2106.08923) identify the conic with moment-curve hyperconnectivity (N0).
  Generic $H$ needs a separate argument. Whole-graph ranks alone cannot establish weak order on all edge subsets.
  General multipartite Maxwell equality beyond the proved regimes remains open in the supplied proof.
- **Dimension 3 — SURVIVED_SHIP_MATH0 · N1.** The prior audit checked all 127 profiles for $3\le N\le10$.
  At minimum degree $\le3$, peel the largest part, then the remaining graph has at most three vertices.
  Otherwise for $N\ge10$ merge parts to sides of size at least four. A largest part of size at least four works directly.
  With smaller parts, accumulate until reaching four, hence at most six. Start from spanning $K_{6,4}$ or $K_{5,5}$ and add vertices with three independent incident rows.
  This gives $R=C=M$, also consistent with [Clinch–Jackson–Tanigawa](https://arxiv.org/abs/1911.00205) maximality (N0). Replace strict $\theta<0$ by $\theta\le0$ in the cited subcase, e.g. $K_{2,2,2}$ has zero.
- **Original bipartite blocks — SURVIVED_SHIP_MATH0 · N2.** For $a,b>d$, put $q=a-d$. The stress rescaling sign is global.
  After column scaling the exponent $j+d(d-r)$ determines $j$ modulo $d$, then $r$. Negative powers are harmless for nonzero parameters.
  The zero split is a polynomial specialization. Pivoting the $qd$ columns leaves rank $\sum_{m=0}^{\min(q,d-1)-1}\min(b-d,d-1-m)$.
  This proves independence for $a+b\le3d$ and spanning for $a,b\ge2d-1$. The split alone gives 13 of 14 at $(6,7,4)$.
- **Extra spanning clause — FALSIFIED_COUNTEREXAMPLE · N0.** $a=d+1$ alone fails at $d=3$, $K_{4,4}$, with $16<18$.
  For this side size spanning requires $b\ge\binom{d+1}{2}$. The large-$b$ claim holds for $a>d$.
- **[All-d closure](../closure/NEON_COFACTOR_ALL_D_CLOSURE.md), Theorem A — SURVIVED_SHIP_MATH0 · N2.** The middle strip closes.
  For $\min(a,b)\le d$ peel directly. Otherwise distinct scaled roots give invertible moment coordinates off zero.
  Reduction of powers $n\ge a$ contributes only $\varepsilon^{n-d-m}$ with exponent at least one, so a nonzero constant minor lifts.
  Dividing by $t_v^m$ leaves strictly increasing exponents $(d+q+1)j+s$. Lexicographic minimization uniquely takes each earliest available row block.
  After column reversal a full single-level block has entries $\binom j{r+i-l}$ and positive MacMahon count for a $q\times r\times(j-r)$ box.
  A crossing block splits at the tail length into two unit anti-triangular blocks. The final partial tail has zeros for $i+m>k^*-1$ (below the anti-diagonal), so its absolute determinant is one.
  Thus the Laplace coefficient survives and $C=M$ for every bipartite profile. For $a,b\ge d+2$ the gap is $\max(0,\min((a-d-1)(b-d-1),\binom{d+2}{2}-N))$.
- **Gap census and separations — SURVIVED_SHIP_MATH0 · N2.** Prior independent run in `astra_guillotine_cofactor.log`, item 75, reused without rescanning.

| $d$ | Profiles below $\binom{d+2}{2}$ | Bipartite | Cones | Other | Total gaps |
|---|---:|---:|---:|---:|---:|
| 3 | 86 | 0 | 0 | 0 | **0** |
| 4 | 490 | 4 | 0 | 0 | **4** |
| 5 | 2686 | 16 | 4 | 0 | **20** |
| 6 | 14701 | 42 | 20 | 3 | **65** |

Above or at the cutoff, peel if minimum degree is at most $d$. Otherwise merge to sides at least $d+1$ by the same accumulation argument (at most $2d$ vertices), then extend the checked cutoff seeds.
At $d=4$ the entire list is $K_{6,6},K_{7,6},K_{8,6},K_{7,7}$ with respective gaps $1,2,1,1$.
Among 673 nontrivial non-cone cases with $k\ge3$ through 15 vertices, only $K_{7,6,2}$ separates, at $d=6$ with $(63,67,68)$.
The other two at $d=6$ are $K_{7,7,2}$ and $K_{8,6,2}$, each $(69,74,75)$.
At $d=14$, $K_{13,8,8,2}$ has 330 edges and $(317,328,329)$, hence $C$ spans and $R$ misses by one. Both star and triangle bounds give deficiency one.
**Named deletions — SURVIVED_REFINED · N1.** Both primes reproduce all six reported $R,C$ outcomes. No general deletion theorem follows.

## R4 receipt

Default replay recomputes bipartite counts, lifts cones and uses the saved non-cone classification. It checks eight profiles over $\mathbb Q$ and primes 1000003 and 2147483647, plus 4752 integer slice determinants and partial tails.
Modular minors give lower bounds. The verifier pairs them with edge, Maxwell and Gale intersection upper bounds. AST audit found 0 float literals, 0 true divisions and 0 asserts.
CPython 3.14.8 ran `verify_cofactor_guillotine.py` with empty stderr and byte-identical stdout (613 bytes, compared directly).

| Command prefix | RC | Wall time |
|---|---:|---:|
| `python3 -I -B` | 0 | 1.931 s |
| `python3 -I -O -B` | 0 | 1.884 s |
| `python3 -I -B -W error` | 0 | 1.867 s |

`sha256sum verify_cofactor_guillotine.py` → `e8a477a988b2a97d1436311ef8b91220504dfc3cfa7fa2ab22509b29565a34b5`
Stdout SHA-256 → `b19de059c8b6d5cfa5cc022657067e89fc8070bce883460c4b65835e441cd32d`

Novelty is provisional. N0 denotes background, N1 a synthesis or refinement, N2 a candidate new result.
[Whiteley](https://www.researchgate.net/publication/239568905_Some_matroids_from_discrete_applied_geometry) supplies the cofactor framework. The [2024 Cruickshank–Jackson–Tanigawa paper](https://arxiv.org/abs/2204.02503) concerns triangulated manifolds. This limited comparison cannot establish priority.
