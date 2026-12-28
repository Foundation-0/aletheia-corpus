# Why the extra words fit

## Why can a small final search improve two entries?

At lengths 57 and 60 the published lower bounds for weight eight and distance ten were 2,905 and 3,146. Both codes start with the same 2,401 words. An algebraic construction fixes a large part of the problem before the search begins.

## Why do cubic polynomials help?

Give each of eight groups seven positions. Evaluate a polynomial of degree at most three over the field with seven elements at the seven field points. Use its cubic coefficient for the eighth group. Each evaluation selects one position. Distinct polynomials agree in at most three groups, including the coefficient group.

Fix any four groups. The 2,401 polynomials give 2,401 different tuples there and exhaust all possible tuples. A new word using four groups would share four ones with a polynomial word. Two weight eight words sharing four ones differ in only eight positions. Distance ten forces the new words into three or fewer old groups.

## Why use cycles after the algebraic step?

Number each old point by its symbol times eight plus its group number. Decrement that number modulo 56. For length 60 also advance the extra point labels modulo four. This operation permutes the groups, so every shift of a word that meets at most three groups still has that property.

The action need not preserve the list of polynomial words. It preserves the set of forbidden selections of four points from distinct groups. For the remaining search, labels for translated four element subsets turn each compatibility test into a check for common labels.

Eight full cycles supplied 448 words at length 57. Thirteen supplied 728 at length 60. The two searches deliberately chose different starting sets. The shorter code does not come from cutting the longer one.

## Why stop taking complete orbits?

After the fixed words, every surviving candidate is legal by itself. The obstruction comes from other candidates. The replay sorts them by orbit, discards internally conflicting orbits for the whole orbit comparison, then checks every union of the surviving orbits.

| Length | Fixed words | Legal candidates | Maximum extra in whole orbits | Selected individually | Difference |
|---:|---:|---:|---:|---:|---:|
| 57 | 2,849 | 456 | 56 | 67 | 11 |
| 60 | 3,129 | 176 | 8 | 20 | 12 |

At length 57 the search selected 3, 30, 11, 9, 4 and 10 words from six orbits of size 56. Four of those orbits contain conflicts. Discarding them wholesale would lose 26 selected words. At length 60 eight additions each occupy an entire group and an extra point. Twelve more come from a single orbit whose internal minimum distance is four. Taking only a compatible part of that orbit gives the gain.

The whole orbit limits are exact for these two fixed starting families. They say nothing about the best possible starting family. The formal results concern the final codes and give lower bounds only.

## Why should the proof survive a mistake in the search?

A shared four element subset would force two rows to read the same owner index in Lean. The kernel checks every row against all its four element subsets. It also checks a pair attaining ten. The three independent distance calculations use character comparisons, integer XOR and intersections of column sets. The construction, the formal argument and the exhaustive counts can therefore fail separately.

## What carries over to Weft or SphereMap?

In a sparse quantizer the support tells the decoder which eight coordinates to keep. Both lists fit in twelve bits per support index. A ternary vector can use a sign on each selected coordinate. With a quaternary alphabet containing zero there can be three nonzero symbols to choose from. These symbol costs are additional to the support index.

Across different supports the ten differing zero versus nonzero positions remain different after labelling. Two label choices on the same support differ in at most eight positions. Thus keeping distance ten allows one labelling per support in this construction. Taking all labellings would lose the guarantee.

For a spherical code, divide each binary vector by the square root of eight. Distinct vectors have inner product at most 3/8, so their squared Euclidean distance is at least 5/4. With real signs the same upper bound on inner products still holds across distinct supports. This is a separation guarantee. It leaves reconstruction error, support selection cost and performance on actual data to measurement.

The families omit zero and are nonlinear. A quantum stabilizer construction would need separate commutation and distance checks. The intersection bound alone supplies neither.
