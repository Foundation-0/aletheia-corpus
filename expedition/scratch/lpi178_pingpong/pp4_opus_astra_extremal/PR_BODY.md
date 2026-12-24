## Summary

This study proves a lower bound for every even number of rows, identifies a family of widths where it is strict, and gives exact minima at ten, twelve and fourteen rows in the ranges below. The Lean 4.36.0 proof imports only `Init`.

Let $M_{2k}(n,t)$ count the minimum number of monochromatic copies of $K_{2,t}$ in a red–blue colouring of $K_{2k,n}$, with the two-vertex part on the rows and $t\ge2$.

| Rows | Widths proved exact | Lean theorem in `EvenRows` |
| --- | --- | --- |
| 10 | Every $n\ge0$ | `Ten.exactTenAll` |
| 12 | Every $n\ge12$ | `Twelve.exactTwelve` |
| 14 | $14,15,16$ and every $n\ge18$ | `Fourteen.exactFourteen` |

At each covered width a single explicit colouring attains all the minima. For $n\ge 2k$ in the table, every rectangle minimizer does so, by the three `optimal_iff` theorems. Width 17 at fourteen rows remains unresolved here.

## Formula and obstruction

Put $N=2k(2k-1)$, $K=k(k-1)$, $P=4k-2$ and $nK=Nq+s$ with $0\le s<N$. Start with $F=N\binom qt+s\binom q{t-1}$. When $n=Pu+4j+1$ with $u\ge0$ and $1\le j\le k-2$, put $m=(k-1)u+j$ and add

$$
\left(k\min(j,k-1-j)+[k\text{ and }j\text{ both odd}]\right)\binom{m-1}{t-2}.
$$

The resulting $L_k(n,t)$ is a lower bound at every width (`plainBound`, `residueBound`, `formulaBound`). It is the exact minimum in all table entries with $n\ge2k$. There is one correction class at six rows and two at eight. The coefficients in order of increasing residue are $6,10,6$ at ten rows, $6,12,12,6$ at twelve and $8,14,22,14,8$ at fourteen.

The parity increment comes from a majority cut. In the equality case before the increment, the crossing red total would be $mk^2$. Each balanced column contributes $u(k-u)$ when it has $u$ red entries on one side of the cut. That contribution is even for odd $k$. The contradiction for odd $m$ yields the increment (`oddBound`). A uniform block of $P$ columns propagates the profile to the next period (`extendLaw`).

At $n=2k-1$ every rectangle count strictly exceeds $L_k(n,2)$ for $k\ge4$ (`boundaryObstruction`). At ten rows and widths 0 through 9 the exact rectangle counts are $0,0,0,4,8,20,30,54,72,104$. All higher minima there vanish except $M_{10}(9,3)=12$.

## Verification

- The standalone file compiles with `-DwarningAsError=true`. Ordinary and fresh `leanchecker` replay both exit 0.
- All 68 public theorems were checked with `#print axioms`. Each uses a subset of `propext`, `Classical.choice` and `Quot.sound`.
- The Python verifier checks the four Lean seed tables, 54,264 pair cases, 230,242 formula comparisons, 497 boundary gaps and 22,940 constructed cases. It includes bit-flip, balanced-swap, short-width and parity controls.
- The three isolated modes `-I -B`, `-I -O -B` and `-I -B -W error` give byte-identical output. The syntax tree contains no floats, true division or assertion statements.

Reproduction commands and hashes are in `studies/even-row-bipartite-ramsey-multiplicity/`. The result extends the lower bounds of #250 and #264. [Alm and Miller, Table 2](https://arxiv.org/pdf/2611.19635#page=4) concerns dimensions 3 through 8. The study makes no priority claim and leaves general attainment open.
