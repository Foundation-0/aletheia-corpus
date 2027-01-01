# Discovery map (Wave-6D)

Certificate SHA-256: `7ceaa2f3fffc9cfc2b53e9960edf41ccc916ff5aa95bb49081e0adce0a959071`.

Stdout SHA-256: `5e17b9417ec08e9e7cd919033521bb6f428e0fb19e58f3e7b23bfa5e7a8d075c`.

The map records what the guillotine reduced, and the single shape that would reopen the N2 slot. Ranges and the R4 transcript are in `GUILLOTINE_VERDICTS_WAVE6D.md`.

## Graded

| Object | Reduction | Grade |
| --- | --- | --- |
| Unit-slope shear on \(\mathbb{Z}/n\mathbb{Z}\) | Cycle steps \(e_y-e_{y+1}=V\), chord length \(\gcd(\beta+\delta-1,n)\) | `KILLED_N0_CLASSICAL` |
| Same shear on \(\mathbb{F}_p\), coupled line \(\delta=1-\beta\) | The case \(t=p\) of that cokernel: \(\mathbb{Z}\oplus\mathbb{Z}/p\mathbb{Z}\) | `KILLED_N0_CLASSICAL` |
| Slope \(\beta=0\) | Components of \(x\mapsto\delta x\) | `KILLED_N0_CLASSICAL` |
| Involution criterion \(\beta=0,\delta=1\) | Coefficient match of \(r\circ r\) | `KILLED_N0_CLASSICAL` |
| Degree \(\le 3\) polynomial shear over \(\mathbb{Z}\) | Leading terms \(\gamma^3 x^4\) and \(\varepsilon^4 x^9\) | `KILLED_N0_CLASSICAL` |
| \(\mathbb{Z}/4\mathbb{Z}\), \(\beta=2\), \(\delta=3\) | Non-unit coupled case, free rank \(2\), torsion \(2\) | confirms the formula |
| Fieldwise constant twist of a unit slope | Coordinate translation \(x\mapsto x+t\) | content unchanged |
| \(\mathbb{Z}/8\mathbb{Z}\), \((2,1,7,7)\) | Inhomogeneous braid, \(C\cong\mathbb{Z}\oplus\mathbb{Z}/8\mathbb{Z}\) | same lattice family |
| Bilinear monoid twist \(\kappa\neq 0\), \(\beta=1\), \(\delta=0\) | \(1+\kappa L(x,y)=(1+\kappa x)(1+\kappa y)\), content \(\mathbb{Z}\) | torsion drops, still classical |
| \(r(x,y)=(y+e,x+f)\) | Lyubashenko, commuting translations | `KILLED_N0_CLASSICAL` |
| Conjugation on \(S_3\) | Group rack, content \(\mathbb{Z}^3\) | `KILLED_N0_CLASSICAL` |
| \((x,y)\mapsto(y,-x+y^2)\) | McMillan map, reversor \((x,y)\mapsto(y,x)\), cube roots for 2-cycles | `KILLED_N0_CLASSICAL` |

## Empty

No statement in the handed candidate, and no statement recomputed from the on-disk lab, survived as `N1` or `N2`.

The square-rule dimension wall (claimed in the lab to be positive exactly when \(4\mid N\)) and the product-rule counts at \(N=4\) and \(N=6\) were not posted and were not re-derived by this certificate. They are absent from the grade column.

## What would be N2

A finite non-involutive, nondegenerate solution \((X,r)\) with \(|X|\in\{6,8,9,12\}\), built from a skew brace on \(S_3\), \(D_4\), \(Q_8\), or \(A_4\), such that:

1. \(r\) is not Lyubashenko, and no bijection of \(X\) carries it onto a shear \(r_{\beta,\delta}\) or a translate of one.
2. The abelianized structure group, presented by \(e_x+e_y-e_{L(x,y)}-e_{R(x,y)}\), has an invariant factor \(d_i>1\) different from the cyclic gcd of the shear formula.
3. The involutive retraction of the same brace has torsion-free abelianization, or torsion of a strictly smaller order.

That triple is the escalation. The cyclic \(p\)-torsion does not meet it: the factor is \(\gcd(\beta+\delta-1,n)\), and it is predicted before any brace is built.

## [done]

Shear content, Lyubashenko translations, the \(S_3\) rack, and the McMillan map \(y^2\) are classical. N2 is empty and named.
