# Corrections to the finite-group and bounded-difference results

17 December 2026 · [Long paper](NEON4_ERDOS142_WHITE_PAPER.pdf) · [Short paper](NEON4_ERDOS142_WHITE_PAPER_AMS.pdf) · [Claim register](../CLAIMS.md)

## Which part of the Heisenberg maximum is formal?

In the group over the field of five elements with product
$(x,y,z)(u,v,w)=(x+u,y+v,z+w+xv)$, the powers of $(1,1,0)$ begin

$$
(0,0,0),\quad(1,1,0),\quad(2,2,1),\quad(3,3,3).
$$

These points are not collinear. The first two lie in the plane $z=0$ and their line stays there. Thus the identity coordinates in the earlier account fail. The map $T(x,y,z)=(x,y,z+2xy)$ sends these four powers to $(j,j,2j)$ for $0\le j\le3$. In general, along $gh^j$ the third coordinate before applying $T$ is $z+j(w+xv)+\binom{j}{2}uv$. The second difference after applying $T$ is $(1+4)uv=0$ in the field. The other coordinates already have constant increments. The inverse subtracts $2xy$.

The [Lean source](../lean/Neon4Erdos142/HeisenbergH5.lean) proves the cap equivalence, a 42-point example, and a statement about **every** 43-point set. For plane occupancies $X$, counting points and ordered pairs gives

$$
\sum X=43\cdot31,\qquad \sum X(X-1)=43\cdot42\cdot6,\qquad
\sum (X-7)(X-9)=10836-19995+9765=606.
$$

If every plane held at most nine points, the other four in its parallel class could hold at most 36. Each plane would therefore hold at least seven. All summands in the last sum would be nonpositive, a contradiction.

Two additional exclusions for a hypothetical 43-point cap enter `h5_exact_42` as **arguments**.

| Argument | What must be ruled out |
|---|---|
| `no_43_ge11` | A cap with an affine plane containing at least 11 points |
| `no_43_eq10` | A cap with a plane containing 10 points when every plane contains at most 10 |

The [Atlas search code and records](https://github.com/0thernes/erdos-142-atlas/tree/1ad15c8c1a61ce244ce6d821c134d91691e7317a/lab/heisenberg_h5) support these two cases outside Lean. The upper bound of 42 is computer-assisted. A clean axiom report for an implication does not prove its premises. The [coordinate test](../scripts/check_statement_scope.py) also leaves these searches separate.

The [classification theorem](../lab/h5_shears/README.md) also proves a converse. Among vertical shears the only maps sending every such progression to collinear points are given by $f(x,y)=2xy+ax+by+c$. This gives 125 choices even if the images need only be collinear in some order.

## Two labels for one multiplication law

The identifier `G16_SG16_3` is retained so downstream Lean references still work. That law and `G16_D8cpZ4` give isomorphic groups. Both describe (16,13), whose four-term maximum is 10. For the intended group (16,3) it is 12. The [correction and proof](../lab/order16_correction/README.md) exhibit the permutations, distinguish the centres and certify the two maxima. The comparison with the abelian group of maximum 12 still holds for (16,13).

## Attribution and review

[Raff and Zeilberger, page 2](https://arxiv.org/pdf/0907.2831#page=2) printed the value $22/30=11/15$ for six terms at cutoff 5. For lengths 3, 4, 5 and 6 their last printed cutoffs are 17, 8, 5 and 5, respectively. New certificates for an old number do not establish priority for the number. Neither the historical literature log nor internal cross-checking documents independent specialist review. That review remains pending.

The [period-89 certificate](../lab/dflow17/README.md) closes the old six-term interval at cutoff 11. The ranges of consecutive exact values are now 1–84, 1–34, 1–24 and 1–11, respectively. Subtracting the four printed ranges gives $67+26+19+6=118$. This counts values beyond that table. It gives no guarantee that each was first found here.

For a separate issue with proposed meanings of an asymptotic formula, see the [periodic selector proof](../lab/periodic_selector/README.md). These corrections and finite results leave the interval asymptotic open.
