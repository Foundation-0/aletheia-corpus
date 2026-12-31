## Fixed matrix multiplication and every two-term replacement

Take the integer target
\[
 M_h=\sum_{0\le i,j<3,\ 0\le k<h}
 e_{3i+j}\otimes e_{hj+k}\otimes e_{3k+i}.
\]
For \(p=2,3\) set \(h=p+1\). The two explicit schemes in `SEEDS` in `fmm_family.py` have the following properties. Each factor is given as a nonnegative integer whose base-\(p\) digits, least significant first and padded to lengths \((9,3h,3h)\), give the entries. Each detector is a dictionary of zero-based tensor coordinates and coefficients. Omitted coefficients vanish.

| Format | Field | Terms | Rank of term columns | Detector support | Carry pairing | Tangent rank | Rank with carry |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(\langle3,3,3\rangle\) | 2 | 43 | 43 | 12 | 1 | 640 | 641 |
| \(\langle3,3,4\rangle\) | 3 | 56 | 56 | 15 | 1 | 1057 | 1058 |

Each seed therefore fails to lift with these reductions even at the first step. Linear independence excludes every nonempty zero subsum. In particular these schemes cannot be decomposed into a smaller scheme and a separate cancellation. The term counts make no claim of minimum rank.

Replace any two summands by any two nonzero pure tensors with the same sum. Identify permutations and within-term rescalings of product one. The following table counts **all distinct changed schemes** at distance one. Each lift in the last column is through the first step only.

| Field | Pairs sharing a factor direction | Neighbors | Obstructed by displayed detector | Obstructed with different detector | Lift modulo \(p^2\) |
|---|---:|---:|---:|---:|---:|
| 2 | 100 | 200 | 78 | 3 | 119 |
| 3 | 154 | 770 | 423 | 20 | 327 |

Thus a two-term change can remove the first obstruction in either format. Conversely, losing the displayed detector can leave a nonzero obstruction.

**Exhaustion.** The verifier checks that no pair shares two projective factor directions. If a pair shares none, flatten across the first mode. The image on the last two modes is the span of two products whose two left and two right factors are each independent. In these bases a combination is diagonal, hence has rank one only on the original two lines. Every two-term decomposition must use both lines and the remaining factors are then forced.

For a pair sharing one direction, absorb the scalar to write the sum, after permuting modes, as
\[
 a\otimes (U W^t+V Z^t).
\]
The matrix has rank two. Any two-term decomposition must have both first factors proportional to \(a\), since the two products in the other modes must be independent to produce that matrix by contraction. Its column space is \(\langle U,V\rangle\). Every new choice gives an unordered pair of distinct lines in this plane. Choose representatives by taking distinct rows from \((1,t)\) for \(t\in\mathbb F_p\) and \((0,1)\). If these rows form \(G\), act on the list \((U,V)\) by \(G\) and on \((W,Z)\) by \(G^{-t}\). This gives the unique complementary factors and exhausts the choices. Omitting the original pair leaves \(\binom{p+1}{2}-1\) changes. The verifier normalizes each term's first two vectors to have leading nonzero entry one, compensates in the last, sorts the terms and checks for duplicate outputs.

**Exact checks.** The verifier tests all 729 and 1,296 target coefficients, the three detector contractions at each seed term and the divided pairing. It computes ranks by elimination on the product columns and on the derivatives obtained by replacing each factor in turn by each coordinate vector. Two disjoint integer bit planes encode entries 1 and 2. For the ternary field negation swaps the planes, and addition puts a 1 wherever one entry is 1 and the other 0 or both entries are 2, with the symmetric rule for 2. Binary elimination uses XOR.

For every replacement, the verifier checks divisibility of each coordinate of the integer difference of the new and old pair sums, adds that difference divided by \(p\) to the original carry, and tests membership in the full updated tangent space. Only derivative columns of unchanged terms are reused. If the old detector kills both new terms' derivatives as well, it still pairs to one. Indeed choose equal lifts of the shared factor, lift the change of basis invertibly modulo \(p^2\), and apply its inverse transpose on the complementary side. This preserves the pair sum exactly modulo \(p^2\). Returning to the digit representatives changes the two carries by their respective tangent vectors, both killed by the detector.

**Extension.** Embed either seed into a larger multiplication format and adjoin standard terms for the remaining index triples. Extend the detector by zero. Each added triple has an external index, hence at least two external factors. Every first derivative retains one of them. The pairing is unchanged, and independent seed terms stay independent because the extra terms are distinct basis tensors outside the original box. The resulting lengths in \(\langle m,n,k\rangle\) are \(mnk+16\) for binary when \(m,n,k\ge3\), and \(mnk+20\) for ternary when \(m,n\ge3,\ k\ge4\). This gives lengths 96 and 100 for \(\langle4,4,5\rangle\), and 70 and 74 for \(\langle3,3,6\rangle\). These certificates leave the low-rank cases at lengths 22 and 62 open.
