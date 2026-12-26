# Erdős–Hajnal–Tuza local transversal problem

**Partial result on [Erdős 616](https://www.erdosproblems.com/616).**
Let every edge have $r\ge3$ vertices. Suppose any nonempty collection
of edges spanning at most $3r-3$ vertices has a common vertex. A
transversal is a set of vertices meeting every edge. The
[linear error proof](LINEAR-ERRORS.md) gives the following upper bound for the minimum
size of a transversal.
```math
 \tau\le\left\lceil\frac{r+2}{5+10^{-8}}\right\rceil .
```

For the leading coefficient this is a small explicit improvement on
the upper bound $1/5$ of [Erdős, Hajnal and Tuza](https://doi.org/10.1016/0097-3165%2891%2990074-Q).
Their lower construction has coefficient $3/16$. The optimum is open.

The proof finds three sets of vertices that are nearly contained in
many edges. Two tests with representative edges keep the error linear
when comparing these sets. A [symmetry of the possible splits](SPLIT-SYMMETRY.md)
then gives four edges with empty intersection and too small a union.

The [first explicit bound](PROOF.md) used $`10^{-28}`$ and a
[different finite lemma](FINITE-ROWS.md). Its [source audit](AUDIT.md)
and [numerical checks](check.py) remain available.

**Lean status:** none. The [author checks](LINEAR-AUDIT.md) include
[finite diagnostics](check_linear_errors.py). Neither written proof
has had independent mathematical review.
[Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1019)

If you use this work, please cite [the project](https://itsdavis.com/)
and [the proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-616-local-transversals/LINEAR-ERRORS.md)
and credit the original authors for their results. For author context,
see Cinna Davis on [GitHub](https://github.com/1337isnot1337)
and [X](https://x.com/1337isnot1337).
