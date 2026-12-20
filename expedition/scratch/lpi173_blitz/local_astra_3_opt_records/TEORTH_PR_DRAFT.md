# 89d · Raise the lower bound for the Ramsey multiplicity of $K_7$ to $1.0336\times10^{-8}$*

Review draft, 19 December 2026. The comparison uses [the current row at the pinned revision](https://github.com/teorth/optimizationproblems/blob/4d32733ba08a705586ffdb36f1e308fc08c9a052/constants/89d.md). The public pull-request search for 89d returned no open entry at the time of the comparison. This draft requires human review and a public link to the proof and verification files before submission.

## Proposed text for the pull request

I obtain $C_{89d}\ge323/31250000000$, a 32.93% increase over Gupta's listed bound. I use Eriksson's $R_5+B_7\ge14554831/10^{12}$ and Pinho's $R_6+B_6\ge8280981029/250000000000000$.

For a probability weighting let $t$ be the red degree, $D=\mathbb E(t-1/2)^2$, $d=10304/100000$ and $T=10336/10^{12}$. The ordinary neighbourhood recursion gives $R_6+B_7\ge33828353/10^{14}$ by taking the tangent of $Ax^7+B(1-x)^7$ at $534210334/10^9$, with $A,B$ the two input bounds in order. Applying the recursion again gives $M=R_7+B_7\ge (33828353/10^{14})\,\mathbb E[t^7+(1-t)^7]$. The bracket is convex and increasing in $(t-1/2)^2$, which proves the claim when $D\ge d^2$.

For $D\le d^2$, take two independent vertices $x,y$ and restrict to their red and blue common neighbourhood with weight $w(z)c(x,z)(1-c(y,z))$. Its expected mass is $1/4-D$. Applying the six-clique inequality and averaging gives a contribution at least $L=B(1/4-d^2)^6$. Red six-cliques extend through $x$ and blue ones through $y$. Keeping just one opposite-colour incidence leaves a weight of $1-t$ or $t$ on a marked clique vertex. Thus for the rooted monochromatic seven-clique density $H$ and $f=1/2+d/2+(t-1/2)^2/(2d)$ we have $\mathbb E[fH]\ge L$, $\mathbb E f\le1/2+d$ and $0\le f\le2$.

Replace each weight by $w(1-\varepsilon f)$ with $\varepsilon=10^{-9}$. The unnormalised seven-clique sum decreases by at least $7\varepsilon(1-2\varepsilon)^6 L$, by telescoping over its positions. A universal lower bound $z\le T$ on probability weights therefore implies the bound $\min(T,z+10^{-23})$, since $7\varepsilon((1-2\varepsilon)^6L-(1/2+d)T)>10^{-23}$. Iterate from zero. For uniform weights on $N$ vertices the cost of deleting repeated labels is at most $21/N$.

Lean 4.36.0 verifies the reduction and finite error from the two stated inputs. An independent integer recount checks both input certificates on all ambient graph classes. The conditional-square argument and the limiting step are in the accompanying proof. I used AI assistance in research, implementation and writing. This is an unrefereed candidate.

## Proposed catalogue edits

Append the following row to the lower bounds in `constants/89d.md` once the proof link is available.

| Bound | Reference | Comments |
|---|---|---|
| $323/31250000000 = 1.0336 \times 10^{-8}$\* | [Arifuddin2026], [Eri89d2026], [Pin89c] | Mixed common neighbourhoods give a degree-weighted seven-clique bound. Reweight by $1-10^{-9}f$, where $f=1/2+d/2+(t-1/2)^2/(2d)$, $t$ is red degree and $d=10304/100000$. The two inputs are $R\_5+B\_7\ge14554831/10^{12}$ and $R\_6+B\_6\ge8280981029/250000000000000$. Exact finite reduction and independent integer recounts. Marked pending third-party replay. |

Use the reference “A. Arifuddin, A lower bound for the Ramsey multiplicity of $K_7$, 19 December 2026” with the reviewed proof link. Retain the prior rows and include the AI disclosure in the acknowledgements.

In the index retain $1/\binom{539}{6}$ and replace the parenthetical lower bound by $1.0336\times10^{-8}$\*. Keep the upper bound unchanged.

For the top of `progress.md` use the following entry.

- [89d](https://teorth.github.io/optimizationproblems/constants/89d.html) **Improved lower bound (unverified)** from $7.7755207\times10^{-9}$\* to $1.0336\times10^{-8}$\* by A. Arifuddin, 19 December 2026, using mixed common neighbourhoods and a change of vertex weights.
