# Root calculations for the exceptional Deligne–Simpson problem

[Global Langlands Parameters and the Exceptional Deligne–Simpson Problem](../../papers/09-Global-Langlands-Parameters.pdf) gives 18 cases in Table 1. The following command checks the centralizer dimensions in all 18. Run it in this directory with Python 3.10 or later and assertions enabled. It uses only the standard library.

```sh
python3 -B verify.py
```

The [reference output](verify.log) lists the results row by row. The fourteen pairs of weighted diagrams agree in type E. The four differences between the dimension of tame invariants and the Swan conductor in the smallest representation are 1, 2, 1 and 1, in table order.

## The two diagrams in type E

[Table 2](../../papers/09-Global-Langlands-Parameters.pdf#page=12) is transcribed in [e-types.tsv](e-types.tsv). Read the node sets and diagrams as strings, preserving leading zeros. Node 0 is the affine node. A dash denotes the empty set.

The two constructions in [verify.py](verify.py) start from different columns.

* The first computes the Richardson labels on the subdiagram **J** with Levi nodes **I**. It uses the classical partition rules and the diagram 000200 for the E₆ factor in the row of slope 3/10, as in Section 6.
* The second starts from the standard Levi on **S**. It takes principal triples on the type A factors and the partitions (5,3) and (9,5) on the D₄ and D₇ factors.

The same exact linear solver and Weyl reflections carry both sets of labels into the dominant chamber of the ambient group. The program compares the two results with the printed diagram. It then enumerates the roots by simple reflections and checks the dimension in the last column by equation (10).

For instance, at slope 2/15 in E₈, the D₈ calculation on **J** and the D₇ calculation on **S** both give **10010101**. The centralizer has dimension 32.

## Two root lengths

For G₂ and F₄ the script reads the diagonal triples given in Section 7 from the data in `check_two_lengths`. It counts the roots of degree zero and one by length, checks the three sets of F₄ counts in equation (12), and uses the short roots to recover the three numerical columns of equation (13). These are finite root calculations. The construction of the local systems and the determination of geometric monodromy are proved in the paper.

## Further checks with SymPy

The following two programs were run with Python 3.12.3 and SymPy 1.14.0.

```sh
python3 -B orbits.py
python3 -B lengths.py
```

[orbits.py](orbits.py) uses [roots.py](roots.py) to recover **I** from the grading, then searches for a standard Levi representative of the given Bala–Carter class without reading the **S** column. The [output](orbits.log) records rank, slope, **I**, **J**, derived type, orbit, diagram, computed and predicted dimensions, and the Levi found by the search.

[lengths.py](lengths.py) compares the ambient gradings and root lengths. Its [output](lengths.log) includes both possible G₂ root classes at slope 2/3. The short-root class has centralizer dimension 6 and a defect of 2. The long-root class in Table 1 has centralizer dimension 8 and defect zero. The construction in Section 7.1 uses the long-root subgroup of type A₂.
