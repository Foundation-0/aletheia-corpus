# Cyclic lifted products

Run from the project root with one CPU thread.

```sh
. ./env.sh
python3 lp/replay.py > .work/lp-replay.csv
cmp lp/scan.csv .work/lp-replay.csv
```

The replay compiles the C11 screen and the separate project certifier. It regenerates the five mode-0 hits, recomputes their two CSS minima, and compares the generated supports and construction strings with the search JSON here. Only entries under `candidates/` belong to the final selection. Use the parent report and the final Pareto table for novelty and official verification.

## Construction

Use the sparse protograph of [the challenge's 102-2-12 entry](https://github.com/unitaryfoundation/qldpc-challenge/blob/dbd3b361c63cfc24e0abc45ee9a2d1b05fa59025/codes/102-2-12.json) and vary its cyclic period and shifts. This is an existing construction family. Write $x$ for the $p$-by-$p$ shift with a 1 in column $i+1$ of row $i$ modulo $p$. Work over $\mathbb F_2[C_p]$, with $B=1+x$ and

$$
 A=\begin{pmatrix}
 1&1&1\\
 1+x^u&0&x^a\\
 0&1+x^v&x^b
 \end{pmatrix},\qquad
 H_X=[A\mid I_3\otimes B^T],\quad H_Z=[I_3\otimes B\mid A^T].
$$

| Search hit | p | u | v | a | b |
|---|---:|---:|---:|---:|---:|
| 66-2-9 | 11 | 3 | 4 | 1 | 9 |
| 78-2-10 | 13 | 3 | 5 | 1 | 11 |
| 90-2-11 | 15 | 4 | 6 | 7 | 4 |
| 120-2-13 | 20 | 4 | 7 | 2 | 11 |
| 132-2-14 | 22 | 4 | 8 | 2 | 12 |

Each row and combined column has weight five. Commutativity follows from the scalar circulant block commuting with each entry of $A$. A check dependence is constant on each of its three fibres by the $1+x$ block. Its three constants give a dependence in $A(1)$ or its transpose. Both have rank two, so each expanded matrix has rank $3p-1$ and $k=2$.

Mode 0 scans $d\le p\le26$, $1\le u\le v\le\lfloor p/2\rfloor$, $0\le a,b<p$ with $2+u+v\ge d$, skipping cells whose CSS threshold already reaches two. The last inequality comes from a Z logical using the offset-zero site in each of the first two columns of $A$. The syndromes outside the first block row cancel along paths of lengths $u$ and $v$ in the two corresponding $B^T$ blocks. Its odd parity on each of those first two fibres excludes the Z stabilizer span. Stop on the first passing lift for each target. Distance 12 yielded no improvement within that scan.

## What the other modes test

For general factor matrices $A$ of size $r\times c$ and $B$ of size $s\times t$, expand $[A\otimes I_t\mid I_r\otimes B^T]$ and $[I_c\otimes B\mid A^T\otimes I_s]$ over the same ring. The transpose includes inversion of shifts.

* Mode 1 samples pairs of rectangular 2 by 3 and 3 by 4 factors, including mixed sizes, with balanced multiedges. Mode 2 uses one of those rectangles with a scalar of weight two through four. Mode 3 tries cubic square factors of orders three through seven with a binomial.
* Modes 4 through 6 vary square cubic factors, including rank-deficient projections with four logical qubits. Mode 7 tests six quartic three-by-three templates. Modes 8 and 9 use two-by-two matrices with scalar trinomials and binomials respectively. Mode 10 is a supplementary, slower weight-seven option outside the replay.
* The CSV counts constructed matrices after algebraic filters. Screened matrices also clear the rank and board filters. Emitted matrices clear both bounded searches. Repetitions and equivalent lifts can occur. For modes other than 0 the program keeps up to five hits per length, weight and target. The replay compares only the mode-0 hits to saved search examples. A failed sweep supplies no global nonexistence result.

The search tests one offset per first occupied fibre, since simultaneous cyclic translation of every fibre permutes the check rows and preserves both stabilizer spans. A nonempty proper syndrome-free subset of a minimum logical would give a shorter logical by itself or by subtraction. Every incomplete branch can therefore select a violated row and split on its first remaining chosen qubit. The number of violated rows cannot exceed the remaining budget times the maximum column degree. Final certification in the parent project uses the actual submitted matrices and no assumed translation symmetry.
