# How red lines constrain the crossing count

**Claim.** With the notation of [the degree-sensitive argument](PROOF.md), a putative Conway graph satisfies

```math
12n\ge369g-21285.
```

Together with $`n\ge2079-9g`$ this gives $`n\ge1209`$, with equality possible by these inequalities only at $`g=97`$. We give the equality data explicitly.

Call a triangle red when it belongs to six grids, following [Davis’s grid argument](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/grids-and-triangles/grid_intersections.md). In the seven-axis graph $`D_p`$, write $`z_p,l_p,r_p`$ for the counts of degrees zero, one and six. With $`m_p,s_p`$ defined as before, put

```math
P_p=\sum_{R\text{ red through }p}
        \sum_{U\ne R\text{ through }p}(7-e_p+d_U)_+,
\qquad
u_p=2z_p(z_p-1)-P_p+
l_p\begin{cases}\min(4,e_p-5)&r_p>0,\\-2&r_p=0.\end{cases}
```

Here $`x_+=\max(0,x)`$. Write $`N_i=\sum_{T:d_T=i}n_T`$ and $`M=\sum_p m_p`$. The earlier counting proof gives

```math
4(n-M)\ge 2N_0+N_1\ge2\sum_p s_p. \tag{1}
```

We show the further inequality

```math
2N_0+N_1\ge\sum_p u_p. \tag{2}
```

For the degree-zero contribution, every pair of degree-zero axes is a nonedge and their two missing-link counts add to at least two. Thus $`N_0\ge\sum_p z_p(z_p-1)`$.

## Charging incidences to triangles of degree one

In each grid $G$, consider each red line $R$ in turn as a row. Label its points $`q_1,q_2,q_3`$ and the three transverse lines $`U_1,U_2,U_3`$ accordingly. Mark column $`U_i`$ when $`d_{U_i}=1`$ and at least two of the three parallel rows are red. Let $`x_i`$ be the mark indicator. At $`q_j`$ there are exactly

```math
k_j=e_{q_j}+1-6-d_{U_j}
```

grids meeting $G$ only at that point. Indeed, take the edges of $`D_{q_j}`$ disjoint from $`RU_j`$. Thus $`0\le k_j\le\binom52=10`$.

Each such other grid matches the far square of $G$ to its own far square as in [the crossing proof](PROOF.md). Matched edges occur in opposite pairs, since a bijection carrying an edge to an edge also carries the complementary two vertices to the complementary edge. No such edge can belong to a red line. Every graph edge belongs to twelve induced squares, by choosing one neighbor of an endpoint outside its triangle and completing the resulting two-edge path using the common-neighbor rule. The six grids through a red edge provide twelve distinct such squares, two apiece. A crossing square lies in no grid, since the two opposite tips on the internal sides are nonadjacent.

If any column is marked, at least one of the two rows off $`q_j`$ is red. Hence the matched opposite pair must consist of the two column edges off $`q_j`$. Every marked $`U_i`$ with $`i\ne j`$ therefore contributes one incidence to $`N_1`$ for each of these $`k_j`$ grids.

These incidences are counted without repetition. An incidence specifies the degree-one triangle $`U_i`$ and its opposite triangle in the crossing. There is at most one center by the degree bound on centers in [the first argument](PROOF.md). The degree-one triangle fixes $G$, the center fixes the row in $G$ perpendicular to that triangle, and the center and opposite triangle fix the other grid. If both triangles have degree one, their two incidences are distinct by definition of $`N_1`$.

Consequently each choice of $`(G,R)`$ contributes the following lower bound, additive over all choices, to $`N_1`$.

```math
\sum_i x_i\sum_{j\ne i} k_j
\ge
\sum_i x_i\min(4,1+k_i)-\sum_i(2-k_i)_+. \tag{3}
```

For one mark, adding the penalties on the other two positions to the left gives at least four. For two marks the two marked positions contribute at least $`k_i`$ each, while the remaining position contributes $`2k_j+(2-k_j)_+\ge2`$, supplying the extra one for each mark. For three marks use $`2k_i+(2-k_i)_+\ge1+k_i`$ at every position. For no marks the bound is immediate and strict whenever one of the $`k_j`$ vanishes.

Every pair of axes $`R,U`$ at $p$ with $R$ red belongs to a unique grid, since the degree of $R$ is six. Thus the sum of the penalties over all these rows is exactly $`\sum_p P_p`$.

At a point $p$ on a degree-one triangle $U$ there can be at most one red axis, since $U$ has just one neighbor in $`D_p`$. Any red axis at $p$ must be the transverse line in the unique grid through $U$. When $U$ meets two or three red transverse lines, each such incidence is marked and credited $`\min(4,e_p-5)`$ in (3). When it meets only one, the lost credit of at most four at that point is covered by charging $-2$ at each of its two points with no red axis. If it meets none, all three proposed charges are negative. This proves (2).

## The exceptional degree list

The list $`(0,0,4,4,4,4,4)`$ cannot occur. We give the relevant case of [Davis’s incidence argument](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/grids-and-triangles/grid_intersections.md). For each pair of axes $`i,j`$ take the indicator $`h_{ij}`$ of the nine points consisting of the root $p$, its four neighbors on these axes and the four far corners. Put $`W=3I-A+J/9`$ and $`v_{ij}=Wh_{ij}`$. A grid gives zero by its internal degree and perfect domination. Conversely, if $`v_{ij}=0`$, every patch vertex has four neighbors inside and each exterior vertex has exactly one there. A far corner must have two neighbors among the other corners, so those four vertices induce a cycle. The far corners on an axis pair have near labels $`(a_i,b_j)`$. For each of its opposite near labels, a corner has at most one neighbor carrying that label. The two opposite labels are $`a_{1-i}, b_{1-j}`$. The corner already shares one common neighbor with each opposite label on the corresponding near triangle. A diagonal consumes both slots and leaves no possible second corner neighbor. Thus internal degree two forces the ordinary four sign changes.

At each axis $i$ with triangle $`T_i`$, summing $`h_{ij}`$ over the six other axes gives $`(A+4I)1_{T_i}`$ by evaluating at the root, near neighbors and far corners. Since $`W(A+4I)=0`$, the incident $`v_{ij}`$ sum to zero. For the exceptional list, the five degree-four axes induce a clique, so all vectors on pairs among those five vanish. Add the incident equations at the two isolated axes and subtract those at the other five. Only twice the vector on the pair of isolated axes survives. Its vanishing contradicts their isolation.

## Exact finite inequality and conclusion

[The checker](refinement.py) tries every seven-term nondecreasing list with entries in $`\{0,1,2,3,4,6\}`$. It tests graphicality by deleting a maximum-degree vertex and trying every possible neighborhood. As in the first proof, deleting pairs of ones gives the largest possible number of isolated edges, hence the minimum $s$. This gives 181 graphical lists. Except for the impossible list just excluded, they all satisfy

```math
12m_p+4s_p+u_p\ge41e_p-215.
```

The complete equality table follows. Its $s$ column uses the minimum for each degree list, as equality requires.

| $e$ | Degrees | $m$ | $s$ | $u$ | $`u-2s`$ |
| --- | --- | --- | --- | --- | --- |
| 7 | 1111226 | 4 | 6 | 0 | $-12$ |
| 8 | 1112236 | 8 | 3 | 5 | $-1$ |
| 9 | 1122246 | 12 | 1 | 6 | 4 |
| 11 | 2222266 | 20 | 0 | $-4$ | $-4$ |

Adding twice (1) and once the bound $`4(n-M)\ge\sum_p u_p`$ yields

```math
12n\ge\sum_p(12m_p+4s_p+u_p)\ge369g-21285.
```

If $`g\le96`$ the first missing-link bound gives $`n\ge1215`$. If $`g\ge97`$ the last display gives $`n\ge1209`$. Equality at 1209 would force $`g=97`$, every local profile in the table, equality in every use of (3), and $`\sum_p(u_p-2s_p)=0`$.

## Replay

Run `python3 -I -B docs/conway-99-crossings/refinement.py`. The same output holds under `-I -O -B` and `-I -B -W error`.

```text
red row cases 10648
degree lists without 5 181 excluded profile slack -3
e, degrees, m, s, u, u-2s
7 (1, 1, 1, 1, 2, 2, 6) 4 6 0 -12
8 (1, 1, 1, 2, 2, 3, 6) 8 3 5 -1
9 (1, 1, 2, 2, 2, 4, 6) 12 1 6 4
11 (2, 2, 2, 2, 2, 6, 6) 20 0 -4 -4
before equality exclusion 1209 minimizing grid counts [97]
after equality exclusion 1212 hexagons >= 210498 prisms <= 982
```

The final calculation uses [the exclusion of equality](ENDPOINT.md).
