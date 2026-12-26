# Erdős–Sárközy squarefree sumsets

**Partial theorem for [Erdős #1109](https://www.erdosproblems.com/1109).** If every pair sum of an integer set $A\subseteq[1,N]$ is squarefree, including the doubles, put $m=|A|$ and let $E(A)$ count ordered equalities of pair sums. For sufficiently large $N$ and some absolute constants $c,c'>0$,

```math
 E(A)\le m^{3-c/\log\log N},\qquad
 m\le N^{11/15-c'/\log\log N}.
```

The energy estimate uses a prime chosen afresh at each step of an induction over subsets. The size estimate combines this saving with [Yi Yu's count of quadruples of fractions, Lemma 4](https://doi.org/10.5281/zenodo.25101048). It improves the secondary factor beyond any fixed power of a logarithm, retaining the leading exponent $11/15$. The [original subpower question after Theorem 2](https://static.renyi.hu/~p_erdos/1987-13.pdf) and the stronger suggestion of a polylogarithmic bound remain open.

**Lean status:** none. Written proof with finite cross-checks. No independent review. The December 12 revision of Yu's work was restricted at the time of writing and could not be compared.

[Proof](slicing.md) · [Scope, dependencies and checks](slicing-audit.md) · [Finite replay](check_slicing.py) · [Issue #1226](https://github.com/1337isnot1337/solved-conjectures/issues/1226)
