# Murph alone versus the team

$$
\boxed{\mathsf{M}\mathrel{\overset{?}{\equiv}_{\mathrm{poly}}}\mathsf{MTC}}
$$

**Can Murph always prove the same result as the team with at most a polynomial increase in proof length?**

The team can use any proof Murph writes. The question is whether Murph can always keep up in the other direction. She may use a completely different argument and take as long as she likes to find it.

## One saving or a gap that keeps growing?

In the [watch example](roadmap.md), the shortest submissions take seven ticks for Murph and three for the team. But Murph can replace each shortcut by three public equations. This gives a factor-of-three upper bound for **every** accepted submission in that format. The [expansion proof](../examples/Deadline.lean) checks this directly.

For the mathematical question, fix the paper's presentation and one sound public checker $Q$. Each group of letters below names one theory. All the theories share the foundation $Y$.

| Label | Theory | Participants |
| --- | --- | --- |
| $\mathsf M$ | $Y+\rho_1$ | Murph |
| $\mathsf{MT}$ | $V_3$ | Murph and TARS |
| $\mathsf{MC}$ | $V_2$ | Murph and Cooper |
| $\mathsf{TC}$ | $V_1$ | TARS and Cooper |
| $\mathsf{MTC}$ | $U$ | All three |

For any such group $X$ and a Boolean tautology $A$, use the paper's ordinary direct proof format. Let

$$
\ell_X(A)=\min_{p:\,P_X(A,p)=1}\bigl(|A|+|p|\bigr).
$$

This is the fewest bits needed to write the statement and a valid proof of its tautologicity in $X$. The minimum is finite because every group can check all truth assignments. Dependence on $Q$ is implicit throughout.

One saving would mean $\exists A\in\mathrm{TAUT},\ \ell_{\mathsf M}(A)>\ell_{\mathsf{MTC}}(A)$. The stronger question asks about **all** polynomial bounds.

## What would count as an answer?

Write $f\preceq_{\mathrm{poly}}g$ if there is one positive integer $k$ such that $f(A)\le(g(A)+2)^k$ for every tautology $A$. The shift by two lets a larger exponent absorb fixed constants. The symbol $\equiv_{\mathrm{poly}}$ asks for this bound in both directions for the groups' direct proof lengths. Reusing Murph's proofs in the team theory gives one direction automatically.

**Yes** means that one exponent works for every goal.

$$
\exists k\ge1\ \forall A\in\mathrm{TAUT}\qquad
\ell_{\mathsf M}(A)\le\bigl(\ell_{\mathsf{MTC}}(A)+2\bigr)^k.
$$

**No** means that every proposed exponent fails somewhere. This is the prediction of the full conjecture.

$$
\boxed{\forall k\ge1\ \exists A\in\mathrm{TAUT}\qquad
\ell_{\mathsf M}(A)>\bigl(\ell_{\mathsf{MTC}}(A)+2\bigr)^k.}
$$

For example, if $k=2$ and the shortest team proof including the goal takes 100 bits, a witness would require **every** solo proof including the goal to take more than 10,404 bits. These numbers illustrate the test. A larger exponent may require a different statement. No single statement with a finite solo proof can beat all exponents.

## The deadline version

At one bit per tick, a team proof can arrive by tick $b$ while every solo proof misses that deadline exactly when

$$
\ell_{\mathsf{MTC}}(A)\le b<\ell_{\mathsf M}(A).
$$

Allow Murph a polynomially later deadline. The **no** answer is equivalent to

$$
\forall k\ge1\ \exists A\in\mathrm{TAUT},\,N,\,b\qquad
\ell_{\mathsf{MTC}}(A)\le N,\quad (N+2)^k<\ell_{\mathsf M}(A)\le b.
$$

For the forward direction, take $N$ and $b$ to be the two shortest lengths. For the converse, a shorter team proof can only decrease the polynomial deadline. The later finite budget $b$ matters. It leaves room for Murph to give an independent proof afterwards. [Lean checks this equivalence](../Formality/Budget.lean) assuming that every tautology has a solo proof.

This measures how much a ready proof costs to submit. Whether the team’s actual method is [visible when the proof arrives](at-arrival.md) is a separate property of the record.

## The Big-O version

Let $N$ be a budget in bits for the team. Among all results the team can prove within that budget, how many bits does Murph need for the most demanding one?

$$
F_Q(N)=\max\Bigl(\{0\}\cup
\{\ell_{\mathsf M}(A):A\in\mathrm{TAUT},\ \ell_{\mathsf{MTC}}(A)\le N\}\Bigr).
$$

The maximum exists because the goal counts toward the budget, so only finitely many formulas qualify. Zero covers an empty set of goals. The predicted separation is equivalently

$$
\forall k\ge1\qquad F_Q(N)\notin O(N^k).
$$

For every positive integer $k$, every constant $c>0$ and every threshold $N_0$, some $N\ge N_0$ satisfies $F_Q(N)>cN^k$. This allows budgets where Murph does just as well as the team.

To see the equivalence, a uniform bound $(\ell_{\mathsf{MTC}}(A)+2)^k$ gives $F_Q(N)\le 3^kN^k$ for $N\ge1$. Conversely, given an eventual bound $cN^k$, apply it at $N=\max\{\ell_{\mathsf{MTC}}(A),N_0\}$. A single larger exponent absorbs $c$ and $N_0$ for all $A$. The definition uses a common goal throughout, avoiding comparisons of two unrelated worst cases.

## Why Conjecture 6.2 goes further

The [paper](../paper/murph-conjecture.pdf) measures the best **pair** against a **joint certificate**. In the notation above,

$$
\begin{aligned}
L_2(A)&=\min\{\ell_{\mathsf{MT}}(A),\ell_{\mathsf{MC}}(A),\ell_{\mathsf{TC}}(A)\},\\
L_3(A)&=\min_{w:\,J_{B,Q}(A,w)=1}(|A|+|w|).
\end{aligned}
$$

A pair containing Murph can reuse her proof. By Theorem 5.3 the full team can turn a joint certificate into a direct proof with polynomial overhead. Consequently,

$$
L_2\preceq_{\mathrm{poly}}\ell_{\mathsf M}
\qquad\text{and}\qquad
\ell_{\mathsf{MTC}}\preceq_{\mathrm{poly}}L_3.
$$

If Murph could match the team polynomially, chaining these bounds would give $L_2\preceq_{\mathrm{poly}}L_3$. That would contradict the proposed length gap. Thus the length clause alone implies a **no** answer to the headline question for each sound $Q$.

A solo separation leaves open whether a pair could do better and whether short direct team proofs have comparably short joint certificates. The [full conjecture](statement.md) additionally requires the appropriate joint theory to prove the gap for all exponents at once for each sound $Q$.

## Verification

[Formality/Murph.lean](../Formality/Murph.lean) proves the shortest-length characterization, the polynomial equivalence test and the conditional implication from the paper's gap under explicit hypotheses. [Formality/Budget.lean](../Formality/Budget.lean) proves the Big-O characterization using the bound $F_Q(N)\le L$ directly. The [verification guide](verification.md) specifies the hypotheses. The solo separation and Conjecture 6.2 remain open here.
