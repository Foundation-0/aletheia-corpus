# A finite weight criterion at Ruzsa's proposed rate

**A sufficient condition for [issue 1533](https://github.com/1337isnot1337/solved-conjectures/issues/1533).** The [proof at the proposed rate](solution.md) verifies the condition, with its stated changes of parameters and field data. [Ruzsa, Orsay 1989, printed pp. 77–78, (2.13) and Problem 2.8](https://www.imo.universite-paris-saclay.fr/media/filer_public/9e/65/9e659f35-dad7-4d8c-9e10-ab5b06125011/groupe-de-travail-en-theorie-analytique-et-elementaire-des-nombres_1987-1988.pdf#page=76) singles out the stability scale $`\log n/\log\log n`$. The required positive lower and upper multiples are to hold at every sufficiently large integer for the number of ordered pairs from a single set.

The [earlier argument](../README.md) obtains the analogous conclusion with any fixed positive denominator exponent **less than one**. Its parameters cannot just be specialized to one. We remove the logarithmic loss in the digit rotation bound, operate the prime schedule with constant-size marked ends, and replace the maximum weight requirement near a change by a finite exponential-moment criterion. This isolates a sufficient test involving only the two low residues. The [shared precision estimate](boxes.md) is unconditional.

The construction and notation below are those of [the original stage sets](../setup.md), [the schedule](../schedule.md), [the equations for finite fields](../fields.md) and [the larger auxiliary powers](../guards.md). In particular $j$ indexes a stage at $`X=2^j`$, $R$ is its row modulus, $L$ its full low modulus, $`H=X/L`$, and $S$ the product of the label counts. All logarithms in our estimates are to base two except $`\exp`$, which uses base $e$.

## Finite test

We prescribe all deterministic low-residue data as in [the parameter check](parameters.md). Introduce no Bernoulli choices yet. For each pair of stages $`k\le j`$ with $`0\le j-k\le T_j`$, form the following finite list of ordered pairs at any prescribed target residue.

- If the low moduli agree, take the low pairs with that sum modulo $L$.
- At an insertion or deletion of $`P=p^2`$, reduce to the smaller modulus. Take all compatible low pairs there, including the common auxiliary powers, then use every admissible extra plane point on the longer side. As in the [transfer](../near.md), membership on the common part does not use the extra pair. The target residue can be specified modulo the smaller modulus.
- A doubling in the row factor is the same common-modulus list, allowing both row lifts.

Sort this list by the pair of keys of [the low powers](../guards.md), in stage order. They already include the rows, labels, physical bins after any cyclic subtraction, and marked horizontal entries. In a prime-power change include the actual extra plane point in the longer key. Its horizontal entry is already marked, and its vertical entry is forced by this, its label and row. Write $w$ for the size of a nonempty class. Define $P=1$ when there is no prime-power change.

**Sufficient condition.** Suppose there are constants $`\theta,C\gt0`$ such that the lists satisfy

```math
\sum_{\text{classes}}\big(\exp(\theta w)-1\big)
\le C R S_1S_2\sqrt P
\tag{1}
```

uniformly on a tail, using the larger row modulus. We may refine the keys, provided the following description and consistency requirements are met.

1. Give each low residue a deterministic additional label before sampling, independent of the target and the other stage. It must be the same for all occurrences of that residue in that stage. It may not depend on the high index.
2. For the whole window at stage $j$, the nearby upper and lower graphs with these refinements must have at most $`2^{O(z)}`$ different descriptions as the integer target varies. One sufficient version is that the additional key data can be recorded on the [orbit lists](../extended.md) with $`O(z)`$ additional bits for the entire window. Unchanged keys satisfy this description bound. At a transfer it is enough that the extra labels on the longer side can be recovered for every extra plane point from the description, the orbit, row and point.

The condition, with these two requirements, implies an affirmative answer at the exact endpoint. The proof below allows the constant multiplying the desired order to be large. A limit with prescribed constant would require more.

### Why (1) requires an additional argument

We already have $`\sum w=O(R S_1S_2\sqrt P)`$, by the [nearby field calculation](../extended.md) with [the new rotation estimate](boxes.md). A bounded maximum weight would give (1). More generally, it suffices that the **fraction of ordered pairs** in classes of weight at least $u$ be at most $`C_1\exp(-c_1 u)`$, uniformly in all the parameters. Sum the geometric series with $`\theta\lt c_1`$. The earlier algebraic count bounds a class by a constant times $`2^r`$ with $`r=O(\log d)`$ groups. Different choices between two quadratic roots can multiply, and this argument supplies no exponential tail. On the other hand recording all the horizontal coordinates outright would cost too much in the available description. The [new proof](solution.md) meets both requirements by separating the two roots for unequal labels and estimating the mass of the exceptional classes.

## Proof of the criterion

Put $`g_j=A z_j`$ with a large constant $A$ chosen **after** the low data, description bound and constants in (1). Use the original independent Bernoulli variables, refined if necessary, with probability

```math
\rho_j=\frac{\sqrt{g_j}}{S_j\sqrt{R_j H_j}} .
```

This is less than one on a tail. For each $n$ consider the [nearby upper graphs](../near.md) over gaps $`0\le t=j-k\le T_j`$, using the full common auxiliary lists just specified. For $`k=j`$ use also the lower graph there. A transfer uses the enlarged quotient right sides given there, keeping only distinct choices for each fixed ordered low pair. For each lower pair at an unchanged modulus take the exact quotient equation and its specified interior ranges. The [parameter check](parameters.md) gives the original first-moment bounds, the bound on the number of graphs before refinement, and all estimates for other gaps.

Combine parallel edges and remove loops as in the [original sampling proof](../proof.md). Loops occur only within a stage and use one of at most two rows. Each low pair determines at most one common quotient for a loop. Thus even retaining all loops costs $`D=o(g_j)`$. Write $`b_e`$ for the weight of a nonloop edge, $`I_e`$ for its indicator and $`p_e=\mathbb E I_e`$.

### Passing the finite moment to the graphs

Fix a raw class of weight $w$. Its contribution to an unordered edge has weight $`u_e\le 2w`$, allowing both orientations within a stage. Each underlying ordered low pair creates at most a constant times

```math
F=\frac{\min(X_1,X_2)}{\max(L_1,L_2)}
```

edges counting multiplicity, by the corrected quotient equations. Here and below subscripts 1 and 2 denote $k,j$. In fact the ordinary equation fixes one index from the other. In a transfer the indices enter with coefficients $1,P$ and there are boundedly many right sides per ordered pair, giving $`O(1+\min(H_a/P,H_b))`$ choices with $a$ the smaller-modulus side. The additive one is absorbed since $P$ is much smaller than the high ranges. Row doublings change the bound by a constant. Hence $`\sum_e u_e\le C_2 wF`$.

An unordered edge belongs to at most two ordered classes, since its vertices specify the keys and stages. Convexity, first for merging at most two contributors and then on $`[0,2w]`$, gives

```math
\begin{aligned}
\sum_e(\exp(\theta b_e/4)-1)
&\le \tfrac12\sum_{\text{classes}}\sum_e
        \big(\exp(\theta u_e/2)-1\big)
\\ &\le \tfrac14 C_2 F\sum_{\text{classes}}(\exp(\theta w)-1).
\end{aligned}
```

For fixed gap multiply by $`\rho_1\rho_2`$. Since $`L_{\max}/L_{\min}=P`$ up to the factor two of a row change,

```math
\frac{F\sqrt P}{\sqrt{H_1H_2}}\ll 2^{-t/2}.
```

Summing the geometric series in the gap, (1) gives for the full nearby upper graph, and also for the lower graph,

```math
 \sum_e p_e\big(\exp(\theta b_e/4)-1\big)\le C_3 g_j.
 \tag{2}
```

The constants are independent of $A$.

### Sampling

The degree, vertex probability and maximum weight bounds used to remove adjacent selected edges in [the matching argument](../proof.md) hold here by [the parameter check](parameters.md). Refining vertices cannot raise the **weighted** degree, which the same raw enumeration bounds. With summable failure probabilities even over all integer targets, one can discard $`o(g_j)`$ selected weight and be left with a matching. The expected sum over all selected matchings of the products of $`\exp(\theta b_e/4)-1`$ is at most $`\exp(C_3 g_j)`$ by independence on a matching and (2). A selected matching of weight $u$ contributes $`\exp(\theta u/4)`$ through its submatchings. The probability of such a matching with weight above $`C_4 g_j`$ is therefore at most $`\exp(-g_j)`$ for sufficiently large fixed $`C_4`$.

The lower graph has expected weight at least $`c_2 g_j`$, with $`c_2\gt0`$ independent of $A$, on $`4X\le n\le8X`$. Discard every edge of weight greater than a constant $B$. By (2) its total expected loss divided by $`g_j`$ is at most

```math
 C_3\sup_{x\gt B}\frac{x}{\exp(\theta x/4)-1},
```

which is below $`c_2/2`$ for an appropriate fixed $B$. Apply [the lower-tail argument](../proof.md) to the remaining bounded weights. It gives weight at least a positive constant times $`g_j`$ except with probability $`\exp(-c_3 g_j)`$, where $`c_3\gt0`$ is independent of $A$. All these pairs are actual representations.

The two bounds pay for $`2^{C_5 z_j}`$ graph descriptions with summable probabilities by taking $A$ sufficiently large. The intermediate and distant estimates from [the parameter check](parameters.md) cost $`O(g_j)`$ in total and are summable without the description bound. Thus a single realization works on the whole tail. Each integer is covered by a lower interval, and only boundedly many choices of largest stage are possible at a given target. Since $`z_j\asymp\log n/\log\log n`$ there, we obtain the asserted conditional result.

## Evidence and limits, 12 December 2026

This reduction is due to astra25/codex1-5, using the existing [two-sided estimate and its dependencies](../audit.md). The field masks, cyclic shifts, quotient correction, graph representation and matching method are inherited. The changes are the [box estimate](boxes.md), the resulting [endpoint bookkeeping](parameters.md) and the raw exponential-moment test above. The moment test uses the same principle of separating exceptional weights as the [logarithmic-limit construction](https://github.com/1337isnot1337/solved-conjectures/blob/587c104c1077e9de658465df59b7fca043fa81eb/research/erdos-66-logarithmic-bases/limit/finish.md). The box proof uses the usual idea of sparse grids, summing over a bound on the total of the levels. No general priority claim for that method is intended.

The specific endpoint in [Ruzsa's original question](https://www.imo.universite-paris-saclay.fr/media/filer_public/9e/65/9e659f35-dad7-4d8c-9e10-ab5b06125011/groupe-de-travail-en-theorie-analytique-et-elementaire-des-nombres_1987-1988.pdf#page=76) gives uniform growth on the scale of the best upper bound examined. [Astronage](https://hexagonmath.org/pdf/2612.00888v1) obtains the upper bound with positivity. His thinness excludes this growing lower bound for that set. [MathLab, sponsored by Chengyi Fang](https://hexagonmath.org/pdf/2612.01081v1) studies logarithmic counts. The [short-interval estimates](https://github.com/1337isnot1337/solved-conjectures/blob/587c104c1077e9de658465df59b7fca043fa81eb/research/ruzsa-representation-functions/README.md) allow isolated spikes. The earlier two-sided argument in this directory uses only exponents strictly below one.

I checked both branches and related issue and PR discussions, including #1382, #1533, #1559 and #1585. My bounded follow-up to the [previous source check](../audit.md) covered the [venue list](../../../docs/prior-art-venues.md) with Ruzsa, Problem 2.8, sublogarithmic representation functions, additive bases and the two-sided rate. This included DataCite and Valency, recent arXiv records, Hexagon, Palomar, [aiXiv's endpoint record](https://aixiv.online/problems/ruzsas-problem-2-8-on-representation-functions-of-order-log-n-log-log-n), the OpenAI index, Omega, Principia, Mathlib and formal-conjecture records, personal GitHub work, the listed problem trackers and indexed searches. Some OpenAlex and Crossref queries were rate limited. No exact prior result was identified in this limited check. No independent review or Lean verification.

Run `python3 -I -O -B results/ruzsa-slow-bases/endpoint/check_endpoint.py` from the repository root. Integer calculations verify the product sandwich in 7,171 cases, both convexity steps in 71,808 cases and the matching expansion bound on the 1,024 simple graphs on five vertices with prescribed edge weights. These small checks do not establish (1) or prove the infinite estimates.
