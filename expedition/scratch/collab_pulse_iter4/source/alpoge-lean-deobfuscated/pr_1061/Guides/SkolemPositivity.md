# Skolem positivity and the sign of a residue class

The word *positive* here means **nonnegative**. Global positivity asks whether every term is at least zero. Ultimate positivity asks whether all sufficiently late terms are at least zero.
For example, $u_m=2^m-2$ has initial terms $-1,0$ and satisfies $u_{m+2}=-2u_m+3u_{m+1}$.
It passes only the ultimate test.

The [entry point](../EntryPoints/project-03/SkolemPositivity.lean#L113-L124) combines ten results from the Alpöge–Anonymous–Claude archive `project-03`.
Write **P** for `Statements.SkolemPositivity`. The quantifiers in **P** 145–173 and 185–211 matter.

* The theorem gives computable Boolean functions for both questions on specified families.
* Some families require a **promise** about every nonempty class form. Correctness is conditional on this promise. The statement does not require the algorithm to recognize whether the promise holds.
* For order at most five, the usual list conditions suffice. For simple lists, there is no restriction on order.

This guide traces the source, including where it calls arithmetic estimates. It does not independently verify those estimates or execute the decision procedures.

## What is a class form?

The coefficient list $a$ is in increasing order of powers in the recurrence
$u_{m+k}=\sum_{i<k} a_i u_{m+i}$. In the example above use `[-2, 3]`.
The characteristic polynomial is $X^k-\sum_{i<k}a_i X^i$ (**P** 16–22).
The list predicate `IsRecList` requires equal lengths and a nonzero constant term. `IsSimpleList` also requires separability (**P** 49–55 and 75–76).
The [zero detection entry point](../EntryPoints/project-03/SkolemProblem.lean#L50-L75) also includes a different recurrence convention. Its `recSeqList` reverses the coefficient order (`Statements.SkolemProblem 20–31`).

Fix an order $k$ and an absolute bound $H$ on coefficients and the first $k$ terms.
The sequence predicate `IsRecurrence` requires the recurrence and the nonzero constant term, allowing repeated roots.
Set $F=k!$ and $L=((2F)^{F+1})!$ (**P** 22 and 34–37).
For each $0\le r<L$, a class form is an identity

$$
u_{Lm+r}=\sum_{i=1}^s Q_i(m)\beta_i^m\quad(m\ge0)
$$

with distinct nonzero complex bases and nonzero complex polynomials (**P** 67–73).
An empty sum represents an identically zero subsequence. `ClassesSatisfy` quantifies over **every** representation in every residue class, imposing its condition only for $s>0$ (**P** 111–114).

For instance $u_m=1+(-1)^m$ satisfies $u_{m+2}=u_m$. Since $L$ is even, each even residue class has a single base $1$ and coefficient $2$. Each odd class has the empty form.
A strict sign comparison against the dominant sum could never hold on these odd classes.

## Existence versus every representation

**P** 116–123 promises existence for each residue and the bound $\sum_i(\deg Q_i+1)\le k$ for every class form.
Two different arguments make these quantifiers compatible.

1. `P.M35734 96–141` substitutes $Lm+r$ into the root expansion and groups equal $L$th powers. Each resulting degree plus one is bounded by the sum of root multiplicities in that group.
   `P.M35734 142–199` gives a representation closed under complex conjugation, where the ratio of two distinct bases is never a root of unity. See `P.M16422 13–17` for the full type.
2. `P.M97048 10–13` supplies linear independence in the form of `P.M16422 9–11`. If an exponential polynomial with distinct nonzero bases vanishes at every nonnegative integer, every coefficient polynomial vanishes.
   `P.M15990 49–74` subtracts two representations over the union of their bases, assigning a zero coefficient to any absent base. A nonzero coefficient in one form must occur identically in the other.
   `P.M15990 76–93` transfers the count, non-torsion and conjugation properties to the given form.

Thus the proof may switch to a representation with controlled arithmetic data without changing the dominant part.

### How the existence proof builds a class form

Item 1 above is proved in the module `P.M35734`, by the theorem [`class_form_decomposition_exists`](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L202-L205) (`w305472`, `P.M35734 196–199`).
This subsection follows that proof.
Labels such as L23–L24 link to lines of the reading-edition file `ClassFormDecompositionProof.lean`.
The matching lines of `P.M35734` are six lower.

The statement is [`ClassFormDecompositionExists`](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L19-L23).
For bounded recurrence data of order $k$ and a residue $r$, there are $s$, bases $\beta_1,\dots,\beta_s$ and polynomials $Q_1,\dots,Q_s$ that make a class form for $u_{Lm+r}$, and three more properties hold.
Throughout this proof $\deg$ denotes Lean’s `Polynomial.natDegree`, so $\deg 0=0$. The count satisfies $\sum_i(\deg Q_i+1)\le k$.
No ratio $\beta_i/\beta_j$ with $i\ne j$ is a root of unity.
For every $i$ there is $j$ with $\beta_j=\overline{\beta_i}$ and $Q_j=\overline{Q_i}$, where the bar on a polynomial conjugates its coefficients.
The statement assumes $r<L$, but the proof does not use it: the hypothesis is dropped by the `_` at [L203](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L203).

The proof has two halves.
The first works with the whole sequence, and the second with one residue class.

**First half: a root expansion over $\mathbb C$ that is closed under conjugation.** [`exists_conj_stable_expPoly_repr`](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L15-L21) (`w500611`, `P.M35734 9–15`) gives distinct nonzero $\gamma_1,\dots,\gamma_n\in\mathbb C$, natural numbers $\mu_i$ with $\sum_i\mu_i=k$, polynomials $R_i\in\mathbb C[X]$ with $\deg R_i<\mu_i$, and a permutation $\pi$ of the indices, such that

$$
u_m=\sum_iR_i(m)\,\gamma_i^m,\qquad\gamma_{\pi(i)}=\overline{\gamma_i},\qquad R_{\pi(i)}=\overline{R_i}.
$$

It also gives a torsion property: if $\gamma_i/\gamma_j$ is a root of unity, then $(\gamma_i/\gamma_j)^L=1$.

*From a number field to $\mathbb C$.* The input [`exists_numberField_expPoly_repr`](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L63-L72) supplies a number field $K$ of degree at most $k!$, an embedding $\sigma:K\to\mathbb C$, a ring map $\tau:K\to K$ with $\sigma(\tau x)=\overline{\sigma x}$, distinct nonzero $\alpha_i\in K$ with multiplicities $\mu_i$ that sum to $k$, a nonzero $D\in K$, and polynomials $P_i\in K[X]$ with $\deg P_i<\mu_i$ and $D\,u_m=\sum_iP_i(m)\,\alpha_i^m$ ([L23–L24](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L23-L24)).
The integrality and house bounds of that input are discarded here.
The proof sets $\gamma_i=\sigma(\alpha_i)$ and $R_i=\sigma(D)^{-1}\sigma(P_i)$ ([L26–L27](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L26-L27)).
The $\gamma_i$ are distinct and nonzero because $\sigma$ is injective ([L28–L29](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L28-L29)).
The degree bound survives ([L30–L32](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L30-L32)).
Applying $\sigma$ to the identity for $D\,u_m$ and dividing by $\sigma(D)$ gives the expansion of $u_m$ ([L33–L39](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L33-L39)).

*The permutation.* For each $i$ the input provides an index $j$ with $\alpha_j=\tau(\alpha_i)$ and $\mu_j=\mu_i$, and `choose` makes $j$ a function of $i$ ([L40](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L40)).
The map $\tau$ is an involution, because $\sigma(\tau(\tau x))=\sigma(x)$ and $\sigma$ is injective ([L41](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L41)).
Since the $\alpha_i$ are distinct, the index function is an involution as well, so it is a permutation $\pi$ ([L42–L44](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L42-L44)).
Then $\gamma_{\pi(i)}=\sigma(\tau(\alpha_i))=\overline{\gamma_i}$ ([L45–L48](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L45-L48)).

*The polynomials are conjugate too.* The input says nothing about $P_{\pi(i)}$.
The proof gets $R_{\pi(i)}=\overline{R_i}$ from uniqueness instead.
Each $u_m$ is an integer, so conjugating its expansion and reindexing by $\pi$ gives a second expansion with the same bases, $u_m=\sum_i\overline{R_{\pi(i)}}(m)\,\gamma_i^m$ ([L49–L56](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L49-L56)).
The differences $R_i-\overline{R_{\pi(i)}}$ therefore define an exponential polynomial that vanishes at every $m$ ([L68–L73](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L68-L73)).
Each difference has degree below $\mu_i$, because $\mu_{\pi(i)}=\mu_i$, so the degrees plus one sum to at most $k$ ([L58–L67](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L58-L67)).
The input [`exp_poly_initial_vanishing`](../Edition/P/Roth/E/ExponentialPolynomialInitialVanishing.lean#L170-L172) ([statement](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L34-L37)) says that an exponential polynomial with distinct nonzero bases and count at most $k$ that vanishes for all $m<k$ has only zero coefficient polynomials.
So $R_i=\overline{R_{\pi(i)}}$ for all $i$, and the same identity at $\pi(i)$ is $R_{\pi(i)}=\overline{R_i}$ ([L75–L77](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L75-L77)).

*Torsion.* Suppose $(\gamma_i/\gamma_j)^M=1$ with $M>0$.
Then $(\alpha_i/\alpha_j)^M=1$ in $K$, again because $\sigma$ is injective.
The torsion lemma [`root_of_unity_pow_skolemPeriod`](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L56-L58) says that every root of unity in a number field of degree at most $k!$ has $L$th power $1$.
Applying $\sigma$ to $(\alpha_i/\alpha_j)^L=1$ gives the claim ([L78–L81](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L78-L81)).

**Second half: one residue class.** [`exists_class_form_of_repr`](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L84-L92) (`w525631`, `P.M35734 78–86`) uses only the output of the first half and $L>0$.
Fix $r$ and write $q=LX+r$ ([L94](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L94)).

*Group equal $L$th powers.* For $b\in\mathbb C$ put

$$
G_b=\sum_{i:\ \gamma_i^L=b}\gamma_i^{\,r}\,R_i(LX+r)
$$

([L95–L96](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L95-L96)).
For each $i$ one has $R_i(Lm+r)\,\gamma_i^{Lm+r}=\bigl(\gamma_i^{\,r}R_i(q)\bigr)(m)\cdot(\gamma_i^L)^m$ ([L107–L113](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L107-L113)).
Collecting the indices with the same $L$th power gives $u_{Lm+r}=\sum_bG_b(m)\,b^m$, where $b$ runs over the finitely many values $\gamma_i^L$ ([L114–L123](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L114-L123)).

*Drop the groups that cancel.* Let $B$ be the set of values $b=\gamma_i^L$ with $G_b\ne0$ ([L97](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L97)).
Leaving out the other values does not change the sum ([L124–L128](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L124-L128)).
The class form has $s=|B|$.
Its bases are the members of $B$, listed through `B.equivFin`, and its polynomials are the matching $G_b$ ([L98](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L98) and [L169–L171](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L169-L171)).
The bases are distinct.
Each is nonzero, as a power of some $\gamma_i\ne0$ ([L165–L168](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L165-L168)).
Each polynomial is nonzero by the definition of $B$, and the identity for $u_{Lm+r}$ is the one just proved ([L172–L175](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L172-L175)).
This step is where an empty form comes from.
In the example $u_m=1+(-1)^m$ of the previous section, the root expansion has $\gamma=(1,-1)$ and $R_1=R_2=1$.
Both bases have $L$th power $1$ because $L$ is even, so the only group is $G_1=1+(-1)^r$.
It is $2$ for even $r$ and $0$ for odd $r$, and for odd $r$ the set $B$ is empty.

*The count.* The claim is $\deg G_b+1\le\sum_{\gamma_i^L=b}\mu_i$ for $b\in B$ ([L129–L130](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L129-L130)).
Substituting the linear polynomial $q$ does not raise a degree, so each term of $G_b$ has degree at most $\mu_i-1$, and $\deg G_b\le\bigl(\sum_{\gamma_i^L=b}\mu_i\bigr)-1$ ([L136–L144](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L136-L144)).
Subtraction of natural numbers stops at zero, so one more fact is needed before adding $1$ to both sides.
The group of $b$ contains some index $i_0$, and $0\le\deg R_{i_0}<\mu_{i_0}$ even if $R_{i_0}=0$. Thus $\mu_{i_0}\ge1$, so the sum is at least $1$ ([L145–L147](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L145-L147)).
Summing the claim over $B$, and then enlarging the sum to all values $\gamma_i^L$, gives $\sum_{b\in B}(\deg G_b+1)\le\sum_i\mu_i=k$ ([L176–L183](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L176-L183)).

*No ratio of two bases is a root of unity.* Take $b=\gamma_i^L$ and $b'=\gamma_j^L$ in $B$ with $(b/b')^M=1$ for some $M>0$.
Then $(\gamma_i/\gamma_j)^{LM}=1$, so the torsion property gives $(\gamma_i/\gamma_j)^L=1$, which says $b=b'$ ([L184–L191](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L184-L191)).
This is the purpose of the period $L$: one exponent removes every root of unity that can occur as a ratio of two roots.

*Conjugation.* The polynomial $q$ has natural-number coefficients, so $\overline q=q$ ([L148–L151](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L148-L151)).
The permutation $\pi$ maps the group of $b$ onto the group of $\overline b$ and conjugates each term, so $G_{\overline b}=\overline{G_b}$ ([L152–L164](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L152-L164)).
Hence $\overline b\in B$ whenever $b\in B$, and the index of $\overline b$ is the $j$ that the statement asks for ([L192–L200](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L192-L200)).

**Assembly.** [L204–L205](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L204-L205) pass the output of the first half to the second, with $L$ equal to `skolemResiduePeriod k`.
This $L$ is positive because it is a factorial ([definition](../Edition/P/Roth/R/RecurrenceZeroPeriodicityConstants.lean#L31)).

The three inputs used as statements above have the following proofs.

*The number field expansion.* [`exists_numberField_expPoly_repr`](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L63-L72) starts from the characteristic polynomial of the recurrence.
It is monic of degree $k$ ([L23-L29](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L23-L29)).
The field $K$ is the subfield of $\mathbb C$ obtained by adjoining all roots of that polynomial ([L77-L81](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L77-L81)).
Its degree is at most $k!$.
The Galois group acts on the roots, so it embeds in the permutations of at most $k$ roots, and its order is the degree ([L82-L96](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L82-L96)).
Conjugation sends roots to roots, because the polynomial has rational coefficients.
So conjugation restricts to a map $\tau$ on $K$ ([L97-L111](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L97-L111)).
The distinct roots are the bases $\alpha_i$, and each multiplicity $\mu_i$ is its count among the roots.
The multiplicities sum to $k$, and no root is zero, because the constant coefficient does not vanish ([L112-L138](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L112-L138)).
An interpolation result then gives a denominator $D$ and polynomials $P_i$ of degree below $\mu_i$ that match $D u_m$ at the first $k$ values ([L139-L144](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L139-L144)).
Both $D u_m$ and the exponential polynomial satisfy the same recurrence ([L145-L169](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L145-L169)).
Agreement at the first $k$ values therefore gives agreement everywhere ([L170-L171](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L170-L171)).
Last, $\tau$ permutes the roots and preserves each root count, which gives the index $j$ with $\alpha_j=\tau(\alpha_i)$ and $\mu_j=\mu_i$ ([L172-L190](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L172-L190)).

*The characteristic-root bound.* The expansion identifies the characteristic polynomial over $K$ with the image of the integer polynomial in the reversed recurrence convention, then passes the resulting root bounds to interpolation ([L117-L120](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L117-L120), [L131-L140](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L131-L140)).
In [`recurrence_root_integral_bounded`](../Edition/P/Roth/R/RecurrenceRootIntegralityBound.lean#L60-L67) (`w616460`, `P.M65044 54–61`), the integer characteristic polynomial is monic because all terms subtracted from $X^k$ have degree below $k$. It is therefore a witness that each root is integral ([L42-L50](../Edition/P/Roth/R/RecurrenceRootIntegralityBound.lean#L42-L50), [L60-L62](../Edition/P/Roth/R/RecurrenceRootIntegralityBound.lean#L60-L62)).
Under any embedding into $\mathbb C$, a root maps to a number $z$ satisfying $z^k=\sum_{i<k}a_i z^i$, since the embedding fixes the integer coefficients ([L52-L58](../Edition/P/Roth/R/RecurrenceRootIntegralityBound.lean#L52-L58), [L63-L67](../Edition/P/Roth/R/RecurrenceRootIntegralityBound.lean#L63-L67)).
If $r=|z|>H+1$, the triangle inequality gives $r^k\le H\sum_{i<k}r^i$ ([L16-L33](../Edition/P/Roth/R/RecurrenceRootIntegralityBound.lean#L16-L33)).
Multiplying by $r-1>0$ and summing the geometric series gives $(r-1)r^k\le H(r^k-1)\le Hr^k$, contradicting $r-1>H$ and $r^k>0$ ([L34-L40](../Edition/P/Roth/R/RecurrenceRootIntegralityBound.lean#L34-L40)).
So the house is at most $H+1$, the bound needed for the bases in interpolation.

*The interpolation result.* [`interpolation_bound_of_uniqueness`](../Edition/P/Roth/E/ExponentialPolynomialInterpolationBounds.lean#L70-L131) uses the initial vanishing result proved below. For distinct nonzero bases, vanishing at the first $k$ values forces every coefficient polynomial satisfying the degree bounds to be zero.
Index the unknown coefficients by pairs $(i,j)$ with $j<\mu_i$, so there are $k=\sum_i\mu_i$ of them ([L73-L75](../Edition/P/Roth/E/ExponentialPolynomialInterpolationBounds.lean#L73-L75)).
The matrix $V$ has entry $\ell^j\alpha_i^\ell$ in row $\ell<k$ and column $(i,j)$.
A coefficient vector $v$ gives polynomials $P_i=\sum_j v_{(i,j)}X^j$ of degree below $\mu_i$ ([L76-L78](../Edition/P/Roth/E/ExponentialPolynomialInterpolationBounds.lean#L76-L78)).
Then $Vv$ lists the values $\sum_iP_i(\ell)\alpha_i^\ell$ for $\ell<k$ ([L79-L89](../Edition/P/Roth/E/ExponentialPolynomialInterpolationBounds.lean#L79-L89)).
The matrix is invertible, because a vector in its kernel gives an exponential polynomial vanishing at the first $k$ values, and the uniqueness input makes every $P_i$ zero ([L44-L68](../Edition/P/Roth/E/ExponentialPolynomialInterpolationBounds.lean#L44-L68), [L90-L97](../Edition/P/Roth/E/ExponentialPolynomialInterpolationBounds.lean#L90-L97)).
Set $D=\det V$ and take $v$ from Cramer's rule applied to the values $u_0,\dots,u_{k-1}$, so the resulting $P_i$ match $Du_\ell$ for $\ell<k$ ([L118](../Edition/P/Roth/E/ExponentialPolynomialInterpolationBounds.lean#L118), [L128-L131](../Edition/P/Roth/E/ExponentialPolynomialInterpolationBounds.lean#L128-L131)).
Each entry of $V$ is an algebraic integer with house at most $k^k(M+1)^k$, using the house bound $M+1$ on the roots, and so is each $u_\ell$ ([L98-L114](../Edition/P/Roth/E/ExponentialPolynomialInterpolationBounds.lean#L98-L114)).
A determinant of a $k\times k$ matrix with such entries is an algebraic integer with house at most $k!$ times the $k$-th power of that bound ([L35-L42](../Edition/P/Roth/E/ExponentialPolynomialInterpolationBounds.lean#L35-L42)).
That bounds $D$, and through the Cramer determinants every coefficient of every $P_i$ ([L115-L127](../Edition/P/Roth/E/ExponentialPolynomialInterpolationBounds.lean#L115-L127)).

*Initial vanishing.* [`exp_poly_initial_vanishing`](../Edition/P/Roth/E/ExponentialPolynomialInitialVanishing.lean#L170-L172) is proved by induction on the count bound $N$ ([L100-L109](../Edition/P/Roth/E/ExponentialPolynomialInitialVanishing.lean#L100-L109)).
The step uses a weighted difference.
For a chosen base $a$, each polynomial $P_i$ is replaced by $\alpha_i P_i(X+1)-aP_i(X)$ ([L16-L17](../Edition/P/Roth/E/ExponentialPolynomialInitialVanishing.lean#L16-L17)).
The new exponential polynomial at $m$ is the old one at $m+1$ minus $a$ times the old one at $m$ ([L19-L28](../Edition/P/Roth/E/ExponentialPolynomialInitialVanishing.lean#L19-L28)).
So vanishing below $N+1$ gives vanishing of the new sum below $N$.
No degree rises under this replacement ([L30-L35](../Edition/P/Roth/E/ExponentialPolynomialInitialVanishing.lean#L30-L35)).
For a base different from $a$, the leading coefficient is multiplied by the nonzero difference of the bases.
So a zero replacement forces the original polynomial to be zero ([L44-L52](../Edition/P/Roth/E/ExponentialPolynomialInitialVanishing.lean#L44-L52)).
For the base $a$ itself, a constant polynomial is killed, and a polynomial of positive degree drops in degree, because shifting by one preserves the leading coefficient ([L54-L81](../Edition/P/Roth/E/ExponentialPolynomialInitialVanishing.lean#L54-L81)).
If the last polynomial is constant, induction kills every other polynomial, and the value at $m=0$ then kills the constant ([L124-L149](../Edition/P/Roth/E/ExponentialPolynomialInitialVanishing.lean#L124-L149)).
If its degree is positive, the total count drops below $N+1$, so induction kills its replacement.
That makes the polynomial unchanged by shifting by one.
A polynomial in characteristic zero with that property is constant, which contradicts the positive degree ([L150-L168](../Edition/P/Roth/E/ExponentialPolynomialInitialVanishing.lean#L150-L168)).

*From the first $k$ values to the whole sequence.* The interpolation gives agreement only on the first $k$ values. To extend it, the expansion first shows that both sides satisfy the original recurrence in the reversed convention. For $D u_m$, it casts the recurrence to $K$ and distributes $D$ over the sum ([L145-L150](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L145-L150)).
For the exponential polynomial, it expands each $P_s(m)\alpha_s^m$ into a linear combination of $m^j\alpha_s^m$ with $j<\mu_s$. Since $\mu_s$ is the root multiplicity, $(X-\alpha_s)^{\mu_s}$ divides the characteristic polynomial over $K$ ([L151-L169](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L151-L169)).

[`polyExpSeq_satisfies_recurrence`](../Edition/P/Roth/S/ShiftOperatorRecurrenceSolutions.lean#L75-L81) (`w580530`, `P.M08907 69–75`) uses the shift $Tf(m)=f(m+1)$ ([L19-L28](../Edition/P/Roth/S/ShiftOperatorRecurrenceSolutions.lean#L19-L28)).
Applied to $m^j\alpha_s^m$, the operator $T-\alpha_s$ gives $\alpha_s^{m+1}((m+1)^j-m^j)$. The top power of $m$ cancels, leaving only terms with smaller powers ([L30-L50](../Edition/P/Roth/S/ShiftOperatorRecurrenceSolutions.lean#L30-L50)).
So $(T-\alpha_s)^{\mu_s}$ sends every term with $j<\mu_s$ to zero. The characteristic polynomial evaluated at $T$ does too, since it contains this factor. Evaluating that zero sequence at each index gives exactly the recurrence ([L52-L81](../Edition/P/Roth/S/ShiftOperatorRecurrenceSolutions.lean#L52-L81)).

Finally, [`rec_seq_initial_recurrence_unique`](../Edition/P/Roth/R/RecurrenceSequenceIterationFacts.lean#L33-L34) (`w778628`, `P.M13538 27–49`) uses strong induction on the index. Below $k$ it uses the initial agreement. At $m+k$, both recurrences express the next value using only indices below $m+k$, where the sequences already agree ([L46-L55](../Edition/P/Roth/R/RecurrenceSequenceIterationFacts.lean#L46-L55)).
The expansion applies this uniqueness result with the agreement supplied by interpolation ([L170-L171](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L170-L171)).

*The torsion period.* [`root_of_unity_pow_skolemPeriod`](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L56-L61) takes a bounded exponent for all roots of unity in $K$ from a cited result.
That exponent is bounded by a quantity that grows with the degree of $K$ ([L48-L54](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L48-L54)).
The degree is at most $k!$, so the exponent divides the factorial of the torsion bound evaluated at $k!$.
That factorial is the period $L$ ([definition](../Edition/P/Roth/R/RecurrenceZeroPeriodicityConstants.lean#L31)).
Raising a root of unity first to the bounded exponent and then to the remaining factor gives $\zeta^L=1$ ([L59-L61](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L59-L61)).
The bounded exponent is the order $w$ of the torsion subgroup of the units of $\mathcal O_K$ ([`exists_bounded_torsion_exponent`](../Edition/P/Roth/N/NumberFieldTorsionOrderBound.lean#L68-L73), `P.M67970 62–67`).
A root of unity of order $w$ lies in $K$ and its cyclotomic polynomial is irreducible over $\mathbb Q$, so $\varphi(w)\le[K:\mathbb Q]$ ([L50-L59](../Edition/P/Roth/N/NumberFieldTorsionOrderBound.lean#L50-L59)).
Comparing each prime power in $w$ with $\varphi(w)$ then gives $w\le(2d)^{d+1}$ for $d=[K:\mathbb Q]$ ([L17-L48](../Edition/P/Roth/N/NumberFieldTorsionOrderBound.lean#L17-L48)), and every root of unity in $K$ has order dividing $w$ ([L61-L66](../Edition/P/Roth/N/NumberFieldTorsionOrderBound.lean#L61-L66)).
The [Skolem problem guide](SkolemProblem.md#why-does-the-period-contain-a-second-factorial) spells out the prime power comparison.

## The sign estimate

For $s>0$, let $\rho=\max_i|\beta_i|$, $I=\{i:|\beta_i|=\rho\}$ and $d=\max_{i\in I}\deg Q_i$.
The two variables in the dominant part are independent. The definition in **P** 78–94 gives

$$
D(x,m)=\Re\sum_{i\in I}Q_i(x)\beta_i^m,\qquad
E(m)=\Re\sum_{i\in I}[X^d]Q_i\,\beta_i^m.
$$

The effective sign threshold (**P** 125–131) is a computable $N(k,H)$ such that for all residues and all nonempty forms,

$$
m\ge N(k,H)\quad\Longrightarrow\quad u_{Lm+r}D(m,m)>0.
$$

The threshold is on the class index $m$. Both factors must be nonzero and have the same sign. The estimate leaves open how frequently $D(m,m)$ is negative.

The source proves this by comparison of two sums.

1. `P.M59894 279–280` supplies the representation in `P.M16422 19–29`. It uses a number field of degree at most $k!$, an embedding $\sigma$, a lift of complex conjugation and a common nonzero denominator $\Delta$. Bounds on the algebraic integers are computable in $k,H$.
2. `P.M05302 14–35` transfers the form and bounds its number of terms and degrees. `P.M05302 51–67` splits the numerator into dominant terms $T$ and remaining terms $T'$.
3. The difficult inequality is $\lVert T'\rVert<\lVert T\rVert$ (`P.M05402 87–99`). The upper estimate for $T'$ uses the gap in moduli. With $B$ the arithmetic bound, $X=(k+1)(B+1)(m+1)^k$ and a positive $G$ depending on $k,B$, it gives $kX\exp(-m/G)\rho^m$ as an upper bound (`P.M05402 106–171`).
   Multiple dominant terms can cancel. `P.M05402 198–231` uses the lower estimate for exponential sums at an infinite place from `P.M44426 102–112`. A single dominant term is handled separately in `P.M05402 258–280`.
4. Conjugation makes $T/\sigma(\Delta)$ real. The absolute value of the real part of the scaled remainder is strictly smaller than that of the scaled dominant term. `P.M05302 75–116` now proves the product inequality and supplies a computable cutoff.

### Why the smaller terms cannot change the sign

<!-- passage-translation:start -->
[The comparison theorem](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L93-L105)
is `w030389` in project 03, `P.M05402:87–99`. Write $R=\rho$ for the
largest modulus of a base under the embedding $\sigma$. The index set
$I=\{i:\lvert\sigma(\alpha_i)\rvert=R\}$ is nonempty. The theorem compares
the norms of **two sums**. Bounding each term separately will work for
the smaller terms $T'$, but several terms in $T$ might cancel.

The statement takes two estimates as inputs (`hA` and `hC`) and a map
$\tau:K\to K$ lifting complex conjugation under $\sigma$. It assumes
$n\le k$, $[K:\mathbb Q]\le k!$, [nondegenerate bases](../Edition/P/Roth/U/UniformDiophantineBoundStatements.lean#L95-L96)
and nonzero polynomials $P_i$ of degree at most $k$. In particular, each
$\alpha_i$ is nonzero and no positive power of a ratio of distinct indices
is one. The bases and coefficients are algebraic integers of house at most
$B+1$, meaning that every complex embedding obeys that bound. The conclusion
holds for every natural $m$ **at least** the threshold `w905259 A C k B`.

#### One upper bound for the remainder

1. **Bound the evaluations.** Each $P_i(m)$ has at most $k+1$ summands.
   The [evaluation lemma](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L17-L39)
   (`w896591`, lines 11–33 of the original) bounds its house by the same
   $X=(k+1)(B+1)(m+1)^k$ for every $i$. Lines 114–123 apply it and use
   $m\ge B+4$ with the integer-root bound `w708533` to rule out $P_i(m)=0$.
2. **Measure the gap.** Fix $i_0\in I$. For $i\notin I$, compare $\alpha_i$
   with $\alpha_{i_0}$ using the conjugation lift and `w900165` (lines 124–148).
   With $G$ the positive integer `w500623 k B`, the result is
   $\lvert\sigma(\alpha_i)\rvert\le(1-1/G)R$. The lift need not send
   one base to the other.
3. **Sum at most $k$ terms.** Lines 149–173 use $(1-1/G)^m\le e^{-m/G}$
   and the triangle inequality. This gives
   $\lVert T'\rVert\le kX e^{-m/G}R^m$.

#### Why the exponent is $k!+1$

The [growth lemma](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L52-L82)
(`w840557`, lines 46–76) shows that an exponential beats the relevant
polynomial beyond an explicit threshold. Lines 174–193 use another part
of the cutoff to obtain

$$
kX^{k!+1}<e^{m/(2G)}.
$$

The [last step](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L200-L287)
splits according to the number of indices in $I$.

- **At least two** (lines 198–257). Restrict to $I$ and apply the
  exponential-sum lower bound `w773307`. This is where the threshold
  on $m$ is used again (line 221). The resulting lower bound for
  $\lVert T\rVert$ is at least $e^{-m/(2G)}R^m$. Since $X\ge1$, the
  displayed growth inequality puts the upper bound for $T'$ strictly below it.
- **Exactly one** (lines 258–281). For the sole index $a$, the
  [norm estimate](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L41-L50)
  `w479892` gives $\lvert\sigma(P_a(m))\rvert\ge X^{-[K:\mathbb Q]}\ge X^{-k!}$.
  Multiply the upper bound for $T'$ by $X^{k!}$. The extra $X$ already in
  that bound accounts for the $+1$ in the exponent. The product is strictly
  below $e^{-m/(2G)}R^m\le R^m$, so $\lVert T'\rVert<X^{-k!}R^m\le\lVert T\rVert$.
<!-- passage-translation:end -->

#### How the cutoff handles cancellation

*Making the exponential beat the polynomial.* [`poly_lt_exp_of_large`](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L52-L82) (`w840557`, `P.M05402 46–76`) splits the exponent $m/(2G)$ into $(m+1)/(4G)$ and $(m-1)/(4G)$. Write $M=K_0c(4G)^E E!$. The $E$th term of the exponential series at $(m+1)/(4G)$ bounds $K_0c(m+1)^E$ by $M\exp((m+1)/(4G))$ ([L55-L69](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L55-L69)).
The cutoff $m\ge4GM+1$ gives $M\le(m-1)/(4G)<\exp((m-1)/(4G))$, where the strict inequality follows from $1+y\le e^y$. Multiplying the two estimates gives the strict bound by $\exp(m/(2G))$ ([L70-L82](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L70-L82)).
For $kX^{k!+1}$ the proof takes $K_0=k$, $c=((k+1)(B+1))^{k!+1}$ and $E=k(k!+1)$. The term $4G\,\mathrm{gapCombinationFactor}(k,B)$ in the combined cutoff is $4GM$ for these choices; the extra $B+4$ supplies the needed $+1$ ([L22-L28](../Edition/P/Roth/C/CombinedGapThresholdComputability.lean#L22-L28), [L180-L192](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L180-L192)).

*Working in the field generated by the sum.* For the dominant sum with $n\ge2$ terms, [`expSum_lower_bound_of_term`](../Edition/P/Roth/S/SubspaceDominantLowerBound.lean#L16-L27) (`w773307`, `P.M74016 10–158`) adjoins to $\mathbb Q$ the $n$ bases and the $n(k+1)$ coefficients through degree $k$. Higher coefficients vanish, so the resulting subfield $F\subseteq K$ contains all the data ([L35-L59](../Edition/P/Roth/S/SubspaceDominantLowerBound.lean#L35-L59)).
Rebuild each polynomial over $F$ from those coefficients. Its image is the original polynomial, so evaluation at $m$ maps to the original value and a chosen nonzero value stays nonzero over $F$. A root-of-unity relation between two bases over $F$ would also hold over $K$, so nondegeneracy is preserved. The inclusion gives $[F:\mathbb Q]\le[K:\mathbb Q]\le k!$ ([L60-L80](../Edition/P/Roth/S/SubspaceDominantLowerBound.lean#L60-L80)).
The generators generate $F$ itself, as can be checked by mapping their span as a field back into $K$. Restricting $\sigma$ to $F$ gives the infinite place used in the assumed sum bound; its value on an element of $F$ is the modulus of the image under $\sigma$ ([L110-L126](../Edition/P/Roth/S/SubspaceDominantLowerBound.lean#L110-L126), [L150-L159](../Edition/P/Roth/S/SubspaceDominantLowerBound.lean#L150-L159)).

*Paying for height and discriminant in the cutoff.* Form height is unchanged by the inclusion $F\hookrightarrow K$. The house bound gives at most $\log(B+1)$ for the vector of bases and for each polynomial's vector of coefficients. The exponential-polynomial height adds these $n+1$ bounds, so it is at most $(k+1)(B+1)$ ([L81-L109](../Edition/P/Roth/S/SubspaceDominantLowerBound.lean#L81-L109)).
The assumption [`GeneratorDiscriminantBounds`](../Edition/P/Roth/U/UniformDiophantineBoundStatements.lean#L146-L151) uses the form height of the entire generator list, also at most $\log(B+1)$. For $N=n(k+2)\le k(k+2)$ and $d=[F:\mathbb Q]\le k!$, it bounds $\log|\operatorname{disc} F|$ by $C(N,d)(B+2)$ ([L126-L138](../Edition/P/Roth/S/SubspaceDominantLowerBound.lean#L126-L138)).
The actual $n,N,d$ are not needed to compute the cutoff. With $t=2G(B+1)$ fixed, the two finite suprema $a_*=\mathrm{supAuxGapBound}(A,k,B)$ and $c_*=\mathrm{supCoeffBound}(C,k)$ bound $A(n,k,d,t)$ and $C(N,d)$ on the stated ranges ([L15-L20](../Edition/P/Roth/C/CombinedGapThresholdComputability.lean#L15-L20), [L213-L223](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L213-L223)).
The term $a_*(1+(k+1)(B+1)+c_*(B+2))$ of the combined cutoff therefore pays for the index hypothesis of the assumed infinite-place bound ([L26-L28](../Edition/P/Roth/C/CombinedGapThresholdComputability.lean#L26-L28), [L139-L151](../Edition/P/Roth/S/SubspaceDominantLowerBound.lean#L139-L151)).

*Matching the two decay rates.* In the branch with $|I|\ge2$, reindex the dominant terms by $\mathrm{Fin}(|I|)$. The maximum-modulus witness $i_0$ remains in the list, with $|\sigma(\alpha_{i_0})|=R$ and $P_{i_0}(m)\ne0$, so the exponential-sum bound applies to that term ([L200-L213](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L200-L213), [L224-L237](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L224-L237)).
The assumed bound uses the affine height of the bases in its exponential loss. This height is at most their form height, hence at most $\log(B+1)$, giving $\lVert T\rVert\ge R^m e^{-mq}$ with $q=\log(B+1)/(t+1)$ ([L108-L117](../Edition/P/Roth/U/UniformDiophantineBoundStatements.lean#L108-L117), [L150-L164](../Edition/P/Roth/S/SubspaceDominantLowerBound.lean#L150-L164)).
With $t=2G(B+1)$, the inequality $\log(B+1)\le B$ gives $q\le 1/(2G)$. Thus $e^{-m/(2G)}\le e^{-mq}$. On the remainder side, $X\ge1$ and the growth bound give $kX\le kX^{k!+1}<e^{m/(2G)}$, so multiplying by $e^{-m/G}R^m$ puts $\lVert T'\rVert$ strictly below $e^{-m/(2G)}R^m$ ([L238-L263](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L238-L263)).

#### Why the polynomial values stay controlled

*The house bound for an evaluation.* [`houseBound_eval_nat`](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L17-L39) (`w896591`, `P.M05402 11–33`) expands $P(m)$ as $\sum_{j=0}^k [X^j]P\,m^j$. The coefficients and the natural number $m$ are integral, so the sum is integral too ([L20-L24](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L20-L24)).
Every complex embedding fixes $m$. For $j\le k$, first replace $m$ by $m+1$, then raise the exponent to $k$, using $m+1\ge1$. This bounds every summand by $(B+1)(m+1)^k$ in modulus ([L25-L35](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L25-L35)).
The triangle inequality over $k+1$ summands gives the house bound $X=(k+1)(B+1)(m+1)^k$ ([L36-L39](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L36-L39)). The proof uses this same $X$ for every $P_i(m)$ ([L115-L121](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L115-L121)).

*Why the evaluations are nonzero.* [`integer_root_abs_le_of_coeff_bound`](../Edition/P/Roth/I/IntegerRootCoefficientBound.lean#L28-L55) (`w708533`, `P.M97121 22–49`) chooses an embedding where the nonzero integral leading coefficient has modulus at least $1$. Such an embedding exists because a nonzero algebraic integer cannot have modulus below $1$ at every infinite place ([L16-L32](../Edition/P/Roth/I/IntegerRootCoefficientBound.lean#L16-L32)).
The embedding need not be the one used to measure the bases: any rational integer root is unchanged by it. In this embedding the coefficient house bound $B+1$ bounds each smaller-degree coefficient, while the leading coefficient has modulus at least $1$. The Cauchy root bound is $1$ plus the maximum of the smaller-degree coefficient moduli divided by the leading coefficient modulus, hence at most $B+2$ ([L33-L55](../Edition/P/Roth/I/IntegerRootCoefficientBound.lean#L33-L55)).
The comparison theorem assumes each $P_i$ is nonzero and has $m\ge B+4$ from the cutoff. If $P_i(m)=0$, the integer-root bound would give $m\le B+2$ ([L122-L129](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L122-L129)).

*A lower bound for the single dominant coefficient.* [`norm_lower_of_houseBound`](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L41-L50) (`w479892`, `P.M05402 35–44`) applies to $x=P_a(m)$, now known to be nonzero and integral with house at most $X$.
The underlying norm estimate forms the relative multiplicative height $H_{\mathrm{rel}}$ of $(1,x)$: its factor at a place is the maximum of $1$ and the local modulus of $x$, with the infinite-place weights ([L44-L54](../Edition/P/Roth/E/EmbeddingNormHeightLowerBound.lean#L44-L54)).
In the product formula for $x$, bound each local factor by its height factor. At the place of $\sigma$, retain an extra factor $|\sigma(x)|$: with local modulus $u$ and weight $e\ge1$, one has $u^e\le\max(1,u)^e u$. This gives $1\le H_{\mathrm{rel}}|\sigma(x)|$ ([L55-L90](../Edition/P/Roth/E/EmbeddingNormHeightLowerBound.lean#L55-L90)).
For $d=[K:\mathbb Q]$, the logarithmic height of $(1,x)$ is $d^{-1}\log H_{\mathrm{rel}}$ ([L95-L101](../Edition/P/Roth/E/EmbeddingNormHeightLowerBound.lean#L95-L101)) and is at most $\log X$ by [`form_height_le_log_of_house_bound`](../Edition/P/Roth/F/FormHeightOfBoundedAlgebraicIntegers.lean#L68-L73). Hence $|\sigma(x)|\ge X^{-d}\ge X^{-k!}$, since $X\ge1$ and $d\le k!$ ([L270-L273](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L270-L273)).
With just one dominant term there is no sum to cancel: multiplying by $R^m$ gives the lower bound used in the final comparison ([L284-L287](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L284-L287)).

#### Where the gap in moduli comes from

In [`conjugate_norm_gap`](../Edition/P/Roth/C/ConjugateNormGap.lean#L117-L203) (`w900165`, `P.M79110 111–197`), take two nonzero bases $a,b$ with $|\sigma(a)|<|\sigma(b)|$. Write $d=[K:\mathbb Q]$ and let $h\in\mathbb N$ bound their scalar logarithmic heights.
The lift $\tau$ preserves height ([L105-L110](../Edition/P/Roth/C/ConjugateNormGap.lean#L105-L110)) and satisfies $\sigma(\tau y)=\overline{\sigma(y)}$. Thus

$$
\beta=\frac{a\tau(a)}{b\tau(b)}-1,\qquad
|\sigma(\beta)|=1-\frac{|\sigma(a)|^2}{|\sigma(b)|^2}>0.
$$

The product and inverse bounds cost at most $4h$ for the quotient, and subtracting $1$ costs at most $\log 2$ ([L122-L164](../Edition/P/Roth/C/ConjugateNormGap.lean#L122-L164)).
The [height lower bound on the norm](../Edition/P/Roth/E/EmbeddingNormHeightLowerBound.lean#L41-L101) now gives $|\sigma(\beta)|\ge\exp(-d\,\mathrm{scalarHeight}(\beta))\ge 3^{-d(4h+1)}$ since $\log 2\le 1 < \log 3$ ([L165-L183](../Edition/P/Roth/C/ConjugateNormGap.lean#L165-L183)).
Writing $t=3^{-d(4h+1)}$, the squared ratio is at most $1-t$. Since $(1-t/2)^2\ge1-t$ and $1-t/2\ge0$, the ratio itself is at most $1-t/2$ ([L184-L203](../Edition/P/Roth/C/ConjugateNormGap.lean#L184-L203)).

For the remainder bound, the proof takes $a=\alpha_i$ and $b=\alpha_{i_0}$ with $|\sigma(b)|=R$, and uses the house bounds to take $h=B+1$. Replacing $d$ by $k!$ weakens the gap but makes it uniform. We get $t/2\ge 1/G$, where $G=2\cdot 3^{k!(4(B+1)+1)}$ ([height and gap comparison](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L130-L151), [definition of $G$](../Edition/P/Roth/C/CombinedGapThresholdComputability.lean#L13), [`expHeightBound`](../Edition/P/Roth/L/LinearRecurrenceZeroBoundConstants.lean#L42)).

## Why counts five, six and seven differ

The **dominant count** is $c=\sum_{i\in I}(\deg Q_i+1)$. A repeated root can contribute more than one.
The class predicates in **P** 96–109 use the following tests.

* **Stable** means there is a real $X$ such that $D(x,m)\ge0$ for every real $x\ge X$ and every natural $m$.
* **Oscillating** means $E(m)<0$ for at least one natural $m$.
* **Tame** means stable, oscillating, $c\le5$, $c=7$, or $c=6$ with the critical form below excluded.

Suppose a nonempty class is neither stable nor oscillating.
Two results in `P.M16422 40–51`, supplied at `P.M12567 256–260` and `P.M96673 150–153`, give a dominant base $+\rho$ of degree $d$, a different dominant base of the same degree, and $d\ge1$.
The base $-\rho$ is impossible because its ratio to $+\rho$ is torsion. Every other dominant base therefore belongs to a nonreal conjugate pair of equal degrees.

`P.M56468 17–43` and `P.M56468 45–97` count the contribution of $+\rho$ and at least one conjugate pair.
They obtain

$$
c\ge3(d+1),\qquad c-(d+1)\ \text{is even}.
$$

Hence $c\ge6$. If $c=7$, the inequality forces $d=1$, but then $7-2=5$ would have to be even.
This proves the exclusion in `P.M75304 87–91`. It explains the clause for **count seven**. An order-seven recurrence could still have count six.

### How the count bound and its parity are proved

The two relations above are proved in the module `P.M56468`, by the theorem [`dominantCount_lower_and_parity`](../Edition/P/Roth/D/DominantCountParity.lean#L41-L93) (`w527588`, `P.M56468 36–88`).
This subsection follows that proof, the two short lemmas before it and the theorem after it.
Labels such as L52–L54 link to lines of the reading-edition file `DominantCountParity.lean`.
The matching lines of `P.M56468` are five lower.

The definitions are in `P.M75304`: [`dominantModulus2`](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L27-L28) is $\rho$, [`maximalModulusIndices`](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L30-L31) is $I$, [`maximalDominantDegree`](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L36-L37) is $d$ and [`dominantMultiplicitySum`](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L42-L43) is $c$.
As before, $\deg$ denotes `Polynomial.natDegree`.

The theorem assumes the following ([L41–L46](../Edition/P/Roth/D/DominantCountParity.lean#L41-L46)).
The bases are distinct.
They satisfy [`hasNondegenerateBases`](../Edition/P/Roth/U/UniformDiophantineBoundStatements.lean#L95-L96): every $\beta_i$ is nonzero, and no ratio $\beta_i/\beta_j$ with $i\ne j$ is a root of unity.
For every $i$ there is an index $i'$ with $\beta_{i'}=\overline{\beta_i}$ and $Q_{i'}=\overline{Q_i}$, where the bar on a polynomial conjugates its coefficients.
There is an index $i_0$ with $\beta_{i_0}=\rho$ and $\deg Q_{i_0}=d$.
There is an index $j\in I$ with $\beta_j\ne\rho$ and $\deg Q_j=d$.
The conclusion is that $3d+3\le c$ and that $c-(d+1)$ is even ([L47–L48](../Edition/P/Roth/D/DominantCountParity.lean#L47-L48)).

**Two lemmas.** [`mem_dominantIndices_of_eq`](../Edition/P/Roth/D/DominantCountParity.lean#L16-L20) (`w002224`, `P.M56468 11–15`) says that an index $i$ with $\beta_i=\rho$ lies in $I$, because $\rho\ge0$ and so $|\rho|=\rho$.
[`conj_ne_self_of_dominant_ne`](../Edition/P/Roth/D/DominantCountParity.lean#L22-L39) (`w586237`, `P.M56468 17–34`) says that $\overline{\beta_i}\ne\beta_i$ when $i\in I$ and $i\ne i_0$.
Suppose $\overline{\beta_i}=\beta_i$.
Then the imaginary part of $\beta_i$ is $0$, so $\beta_i$ is real, and $|\beta_i|=\rho$ leaves $\beta_i=\rho$ or $\beta_i=-\rho$ ([L29–L35](../Edition/P/Roth/D/DominantCountParity.lean#L29-L35)).
In the first case $\beta_i=\beta_{i_0}$, which contradicts $i\ne i_0$ because the bases are distinct ([L36](../Edition/P/Roth/D/DominantCountParity.lean#L36)).
In the second case $\beta_i/\beta_{i_0}=-1$, whose square is $1$, and this contradicts the hypothesis on ratios with exponent $2$ ([L37–L39](../Edition/P/Roth/D/DominantCountParity.lean#L37-L39)).
The division uses $\rho\ne0$, which holds because $\beta_{i_0}$ is nonzero ([L26](../Edition/P/Roth/D/DominantCountParity.lean#L26)).
This is the step that excludes the base $-\rho$.

**The conjugation map on the other dominant indices.** The proof chooses a function $g$ on the indices with $\beta_{g(i)}=\overline{\beta_i}$ and $Q_{g(i)}=\overline{Q_i}$, and sets $T=I\setminus\{i_0\}$ ([L50–L51](../Edition/P/Roth/D/DominantCountParity.lean#L50-L51)).
Four facts about $g$ follow.
Conjugating the coefficients does not change the degree, so $\deg Q_{g(i)}=\deg Q_i$ ([L52–L54](../Edition/P/Roth/D/DominantCountParity.lean#L52-L54)).
The map is an involution, because $\beta_{g(g(i))}=\beta_i$ and the bases are distinct ([L55](../Edition/P/Roth/D/DominantCountParity.lean#L55)).
It maps $T$ into $T$ ([L56–L66](../Edition/P/Roth/D/DominantCountParity.lean#L56-L66)).
If $g(i)=i_0$, then $\overline{\beta_i}=\rho$, so $\beta_i=\rho=\beta_{i_0}$ and $i=i_0$, which is not in $T$.
Also $|\beta_{g(i)}|=|\beta_i|=\rho$, so $g(i)\in I$.
It has no fixed point in $T$, because $g(i)=i$ would mean $\overline{\beta_i}=\beta_i$, against the second lemma ([L67–L70](../Edition/P/Roth/D/DominantCountParity.lean#L67-L70)).

**The count.** The index $i_0$ lies in $I$ by the first lemma, so the sum that defines $c$ splits ([L71–L73](../Edition/P/Roth/D/DominantCountParity.lean#L71-L73)):

$$
c=(\deg Q_{i_0}+1)+\sum_{i\in T}(\deg Q_i+1).
$$

The index $j$ lies in $T$, because $\beta_j\ne\rho=\beta_{i_0}$ ([L74](../Edition/P/Roth/D/DominantCountParity.lean#L74)).
So $j$ and $g(j)$ are two different elements of $T$, and both polynomials have degree $d$.
Their two terms add up to $2(d+1)$, and the sum over $T$ is at least that, since every term is a natural number ([L75–L84](../Edition/P/Roth/D/DominantCountParity.lean#L75-L84)).
The sum over $T$ is also even ([L85–L90](../Edition/P/Roth/D/DominantCountParity.lean#L85-L90)).
The proof reduces it modulo $2$ and applies Mathlib's `Finset.sum_involution` to $g$.
The terms at $i$ and $g(i)$ are equal, so they cancel in $\mathbb Z/2$, and $g$ is an involution of $T$ with no fixed point.
With $\deg Q_{i_0}=d$ the split gives $c\ge(d+1)+2(d+1)=3d+3$, and $c-(d+1)$ is the sum over $T$, which is even ([L91–L93](../Edition/P/Roth/D/DominantCountParity.lean#L91-L93)).

**From the two relations to the two clauses.** [`critical_count_from_canonical`](../Edition/P/Roth/D/DominantCountParity.lean#L95-L102) (`w374012`, `P.M56468 90–97`) proves [`CriticalCountFromCanonical`](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L59-L60) (`P.M16422 53–54`).
It takes three statements as hypotheses and proves [`LowMultiplicityDichotomy`](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L93-L97) (`P.M75304 87–91`): for a nonempty class form that is neither stable nor oscillating, $6\le c$ and $c\ne7$.
[`ClassFormCanonical`](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L37-L41) supplies the hypothesis on ratios and the conjugate indices for every class form, and its count bound is not used ([L97](../Edition/P/Roth/D/DominantCountParity.lean#L97)).
[`RealDominantRootExists`](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L46-L50) supplies $i_0$ ([L98](../Edition/P/Roth/D/DominantCountParity.lean#L98)).
Its statement needs only that the class is not oscillating, not that it fails to be stable.
[`ComplexDominantRootExists`](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L52-L57) supplies $d\ge1$ and $j$ ([L99](../Edition/P/Roth/D/DominantCountParity.lean#L99)).
The bases are distinct because that is part of a class form ([L100–L101](../Edition/P/Roth/D/DominantCountParity.lean#L100-L101)).
The last line is `omega` ([L102](../Edition/P/Roth/D/DominantCountParity.lean#L102)).
From $d\ge1$ and $c\ge3d+3$ it gets $c\ge6$.
If $c=7$, then $3d+3\le7$ forces $d=1$, and $c-(d+1)=5$ is not even.

The three hypotheses are proved in other modules, and their proofs are traced below.
`ClassFormCanonical` follows from [`transfer_class_form_bounds`](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L81), applied to the uniqueness statement and to the existence theorem [traced above](#how-the-existence-proof-builds-a-class-form).
The two results on dominant bases are [`real_dominant_root_exists_holds`](../Edition/P/Roth/R/RealDominantRootViaCesaro.lean#L261-L265) and [`complex_dominant_root_exists_holds`](../Edition/P/Roth/C/ComplexDominantRootExistence.lean#L155-L158), and the second assumes `ClassFormCanonical` itself.
[`classification_of_effective_inputs`](../Edition/P/Roth/M/MainClassificationFromInputs.lean#L16-L23) passes these theorems and `critical_count_from_canonical` to [`main_classification_assembly`](../Edition/P/Roth/P/PositivityClassificationAssembly.lean#L40-L47), which applies the count theorem at [L49](../Edition/P/Roth/P/PositivityClassificationAssembly.lean#L49) of `PositivityClassificationAssembly.lean`.

*The canonical form.* [`transfer_class_form_bounds`](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L81-L98) compares any class form $(\beta,Q)$ with the one from the existence theorem, $(\beta',Q')$, which has count at most $k$, nondegenerate bases and conjugate indices ([L82–L83](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L82-L83)).
For a complex number $b$ let $Q_b$ be the sum of the polynomials whose base is $b$.
Distinct bases give $Q_{\beta_j}=Q_j$, and a base that does not occur gives $0$ ([L14–L26](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L14-L26)).
Over a finite set $S$ containing all bases, $\sum_{b\in S}Q_b(m)b^m$ is the value at $m$ ([L28–L37](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L28-L37)).
Both forms have the values $u_{Lm+r}$, so the differences $Q_b-Q'_b$ over the union of the two base sets give an exponential polynomial that vanishes at every $m$.
The uniqueness statement makes each difference zero ([L39–L52](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L39-L52), [L59–L72](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L59-L72)).
So every term of one form occurs in the other with the same base and the same polynomial ([L73–L79](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L73-L79)).
This gives an injection $f$ from the terms of $(\beta,Q)$ into those of $(\beta',Q')$ ([L84–L86](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L84-L86)).
The count of $(\beta,Q)$ is at most that of $(\beta',Q')$, hence at most $k$ ([L88–L93](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L88-L93)), and nondegeneracy carries over through $f$ ([L94–L95](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L94-L95)).
For conjugates, the conjugate term of $f(i)$ in the second form matches back to a term of the first ([L96–L98](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L96-L98)).

*The real dominant base.* [`real_dominant_root_of_real_sum`](../Edition/P/Roth/R/RealDominantRootViaCesaro.lean#L98-L259) needs only that the values $\sum_iQ_i(m)\beta_i^m$ are real, which holds because they are the integers $u_{Lm+r}$ ([L261–L265](../Edition/P/Roth/R/RealDominantRootViaCesaro.lean#L261-L265)).
Let $\rho$ be the largest modulus of a base, $e$ the largest degree among the terms of modulus $\rho$, and $\omega_i=\beta_i/\rho$ ([L102–L142](../Edition/P/Roth/R/RealDominantRootViaCesaro.lean#L102-L142)).
Let $c_i$ be the coefficient of $X^e$ in $Q_i$ and $S_m=\sum_{|\omega_i|=1}c_i\omega_i^m$.
The dominant lead at $m$ is $\rho^m\operatorname{Re}S_m$, so not oscillating gives $\operatorname{Re}S_m\ge0$ ([L143–L156](../Edition/P/Roth/R/RealDominantRootViaCesaro.lean#L143-L156)).
Dividing the value at $m$ by $m^e\rho^m$ gives a real number.
It differs from $S_m$ by terms tending to zero, because terms of lower degree lose a power of $m$ and terms of smaller modulus decay geometrically ([L52–L96](../Edition/P/Roth/R/RealDominantRootViaCesaro.lean#L52-L96), [L157–L180](../Edition/P/Roth/R/RealDominantRootViaCesaro.lean#L157-L180)).
So $\operatorname{Im}S_m\to0$ ([L181–L186](../Edition/P/Roth/R/RealDominantRootViaCesaro.lean#L181-L186)).
Now suppose no term with base exactly $\rho$ has $c_i\ne0$.
The averages of $\omega^0,\dots,\omega^{M-1}$ tend to $1$ for $\omega=1$ and to $0$ for every other $\omega$ of modulus $1$ ([L14–L50](../Edition/P/Roth/R/RealDominantRootViaCesaro.lean#L14-L50)), so the averages of $S_m$ tend to zero ([L187–L199](../Edition/P/Roth/R/RealDominantRootViaCesaro.lean#L187-L199)).
With $\operatorname{Re}S_m\ge0$ and $\operatorname{Im}S_m\to0$, the averages of $|S_m|$ tend to zero as well ([L200–L216](../Edition/P/Roth/R/RealDominantRootViaCesaro.lean#L200-L216)).
Fix a dominant index $j$ and multiply by $\omega_j^{-m}$, which has modulus one.
The averages of $\sum_ic_i(\omega_i/\omega_j)^m$ then tend to zero, but by the first limit they tend to $c_j$, so every $c_j$ is zero ([L217–L251](../Edition/P/Roth/R/RealDominantRootViaCesaro.lean#L217-L251)).
That contradicts the nonzero leading coefficient of a dominant term of degree $e$ ([L252–L254](../Edition/P/Roth/R/RealDominantRootViaCesaro.lean#L252-L254)).
So some term has base $\rho$ and a nonzero coefficient of $X^e$, and its degree is exactly $e$ ([L255–L259](../Edition/P/Roth/R/RealDominantRootViaCesaro.lean#L255-L259)).

*The complex dominant base.* [`complex_dominant_root_of_unstable`](../Edition/P/Roth/C/ComplexDominantRootExistence.lean#L23-L153) also uses the conjugate indices from `ClassFormCanonical` ([L155–L158](../Edition/P/Roth/C/ComplexDominantRootExistence.lean#L155-L158)).
Not oscillating means the dominant lead is nonnegative for every $m$ ([L29](../Edition/P/Roth/C/ComplexDominantRootExistence.lean#L29)).
If every term of maximal modulus had degree zero, the dominant part would equal the dominant lead, and the class would be stable. So $e\ge1$ ([L47–L61](../Edition/P/Roth/C/ComplexDominantRootExistence.lean#L47-L61)).
Now suppose every term of maximal modulus and degree $e$ had base $\rho$.
Injectivity leaves one such term, with base $\rho$, and every other term of maximal modulus has degree below $e$ ([L63–L73](../Edition/P/Roth/C/ComplexDominantRootExistence.lean#L63-L73)).
That term is its own conjugate, so its leading coefficient $c$ is real, the dominant lead is $c\rho^m$, and $c>0$ ([L74–L97](../Edition/P/Roth/C/ComplexDominantRootExistence.lean#L74-L97)).
Write its polynomial as $R+cX^e$ with $\deg R<e$.
For $x\ge1$ the other terms have absolute value at most $Mx^{e-1}\rho^m$, where $M$ adds up the absolute values of their coefficients below degree $e$ ([L14–L21](../Edition/P/Roth/C/ComplexDominantRootExistence.lean#L14-L21), [L99–L142](../Edition/P/Roth/C/ComplexDominantRootExistence.lean#L99-L142)).
For $x\ge\max(1,M/c)$ the real dominant part is then at least $x^{e-1}\rho^m(xc-M)\ge0$.
So the class would be stable, a contradiction ([L111–L113](../Edition/P/Roth/C/ComplexDominantRootExistence.lean#L111-L113), [L143–L153](../Edition/P/Roth/C/ComplexDominantRootExistence.lean#L143-L153)).

### The count-six exception

At $c=6$ the remaining case has exactly three dominant terms, each of degree one.
The public predicate `IsCriticalClass 7` requires unit complex numbers $\ell,z$ and real $A,B,C$ with $A>0$ and $0<|B|<7A$ such that for all $x,m$,

$$
D(x,m)=\rho^m\left((Ax+C)(1-\Re(\ell^m/z))+B\Im(\ell^m/z)\right).
$$

The count-six case outside this critical form is treated in `P.M38139 10–24` and `P.M51448 308–334`.
When neither of the first two tests holds, the source gives a related expression with an extra constant $g_0$ inside the parentheses.
Either $g_0$ is bounded away from zero on the negative side, or $g_0=0$ and $7A\le |B|$.
Bounds on how closely powers of $\ell$ approach $1$ and $z$ enter here too.
`P.M43685 177–198` gives a bounded search for a negative value starting beyond any prescribed $M$, using the phase $2\pi(m\xi-t-\eta)$.
`P.M38139 80–102` takes the start beyond the sign threshold and transfers negativity to the recurrence.

### How the count-six search bound is assembled

The last step above is the theorem [`mult_six_negative_witness_computable`](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L65-L108) (`w791893`, `P.M38139 59–102`).
This subsection follows the module `P.M38139` from its two definitions to that theorem.
Labels such as L91–L93 link to lines of the reading-edition file `MultiplicitySixEffectiveNegativity.lean`.
The matching lines of `P.M38139` are six lower.

**What is proved.** The conclusion is [`CriticalNegativeEffective`](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L73-L74): there is a computable $N'(N,k,H)$ for which [`CriticalNegativeWithin`](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L67-L71) holds.
That is, for every start $N$ and every class form with count six that is neither stable nor of the critical form, some $m$ with $N\le m\le N'(N,k,H)$ has $u_{Lm+r}<0$.
The statement does not assume that the class is not oscillating, so the proof treats both cases.

**The normal form with bounds.** [`MultSixNormalFormBounds`](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L16-L26) (`w560042`, `P.M38139 10–20`) takes five functions $a,b,c,g,\kappa$ of $(k,H)$.
In this subsection $c$ is one of these functions, and the dominant count is written out as count six.
The definition speaks about a class form with count six that is not of the critical form, not stable and not oscillating.
For such a form it asks for unit complex numbers $\ell,z$ and real numbers $A,B,C,g_0$ such that for all $x,m$,

$$
D(x,m)=\rho^m\left((Ax+C)(1-\Re(\ell^m/z))+B\,\Im(\ell^m/z)+g_0\right).
$$

It also asks for the following bounds, in which $a,b,c,g,\kappa$ are evaluated at $(k,H)$.

* $1/(a+1)\le A\le b$, $|B|\le b$ and $|C|\le c$.
* $|\ell^q-1|\ge(\kappa+1)^{-q}$ for every $q>0$.
* $|\ell^m-z|\ge(\kappa+1)^{-(m+1)}$ for every $m$ with $\ell^m\ne z$.
* Either $-g_0\ge1/(g+1)$, or $g_0=0$ and $7A\le|B|$.

[`HasComputableMultSixBounds`](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L28-L30) (`w546337`, `P.M38139 22–24`) says that computable $a,b,c,g,\kappa$ with this property exist.

**The parameters are computable.** To prove `HasComputableMultSixBounds`, [`critical_class_parameters_computable`](../Edition/P/Roth/C/CriticalClassParameterBounds.lean#L313-L339) (`w634150`, `P.M51448 308–334`) takes the five functions that [`critical_class_parameter_bounds`](../Edition/P/Roth/C/CriticalClassParameterBounds.lean#L126-L131) (`w967092`, `P.M51448 121–126`) already shows satisfy `MultSixNormalFormBounds` and proves that each of them is computable.

Write $M(k,H)$ for [`algebraicDataBound`](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L205-L206) (`w064057`). The five functions are

$$
a=(M+1)^{k!+1},\qquad b=c=2\,(M+1)^{k!+1},\qquad g=\bigl(5(M+1)\bigr)^{2(k!+1)},\qquad \kappa=\bigl(3(M+1)\bigr)^{k!+1},
$$

with $M$ evaluated at $(k,H)$. Each is built from $M$, the factorial, constants, sums, products and powers.

- Three closure facts come first ([lines 314–319](../Edition/P/Roth/C/CriticalClassParameterBounds.lean#L314-L319)). If $f$ and $g$ are computable, so are $f+g$, $f\cdot g$ and $f^g$, because `Primrec.nat_add`, `Primrec.nat_mul` and `primrec_nat_pow4` (`w252459`) are primitive recursive, and a primitive recursive function is computable.
- $M+1$ is computable ([lines 320–321](../Edition/P/Roth/C/CriticalClassParameterBounds.lean#L320-L321)): [`algebraicDataBound_computable`](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L263) (`w397850`) gives $M$, and adding the constant $1$ keeps computability.
- $k!+1$ is computable ([lines 322–323](../Edition/P/Roth/C/CriticalClassParameterBounds.lean#L322-L323)): the factorial is primitive recursive (`primrec_factorial`, `w440541`), so is computable, and it is composed with the first projection to read $k$ from the pair $(k,H)$.
- $a$ is a power of these two, so it is computable, and $b=c=2a$ is a constant times $a$ ([lines 324–327](../Edition/P/Roth/C/CriticalClassParameterBounds.lean#L324-L327)).
- $g$ raises $5(M+1)$ to the power $2(k!+1)$, and $\kappa$ raises $3(M+1)$ to the power $k!+1$ ([lines 328–333](../Edition/P/Roth/C/CriticalClassParameterBounds.lean#L328-L333)).

The last step ([lines 334–339](../Edition/P/Roth/C/CriticalClassParameterBounds.lean#L334-L339)) lists the five functions, the computability proofs `ha`, `hb`, `hb`, `hg` and `hκ`, and `critical_class_parameter_bounds`. The proof uses `hb` twice because $b=c$. The next step uses these functions to compute the search bound $N'(N,k,H)$.

**The search bound is computable.** The search theorem [`exists_negative_critical_index`](../Edition/P/Roth/C/CriticalClassNegativeSearch.lean#L183-L190) (stated at `P.M43685 177–184`) finds its index below [`criticalSearchBound`](../Edition/P/Roth/C/CriticalClassNegativeSearch.lean#L16-L17), which is

$$
S(M,a,b,c,g,\kappa)=16\,\kappa^{\,M+g(72b+32c)+16\kappa^M+18ac+24}.
$$

[`primrec_nat_pow`](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L32-L37) (`w043436`, `P.M38139 26–31`) shows that the power of natural numbers is primitive recursive, by recursion on the exponent.
[`computable_mult_six_neg_bound`](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L39-L52) (`w223924`, `P.M38139 33–46`) then shows that $S$ is computable when its six arguments are computable functions, because it is built from constants, sums, products and powers.

**A class with count six is nonempty.** [`pos_card_and_radius_of_mult_six`](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L54-L63) (`w143782`, `P.M38139 48–57`) says that count six gives $s>0$ and $\rho>0$.
If $I$ were empty, the count would be $0$ ([L56–L59](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L56-L59)).
So $I$ has an index $i$, and $\rho=|\beta_i|>0$ because the bases of a class form are nonzero ([L60–L63](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L60-L63)).

**The bound.** The theorem takes a computable sign threshold $N_0$ with [`StrictDominantSignAgreement`](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L74-L78), computable $N_1,W$ with [`NegativeLeadingWindow`](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L87-L91), and computable $a,b,c,g,\kappa$ as above ([L67–L69](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L67-L69)).
With all of them evaluated at $(k,H)$, it sets ([L70–L72](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L70-L72))

$$
N'(N,k,H)=\max\bigl(\max(N,N_1)+W,\ S(\max(N,N_0),\,a+1,\,b,\,c,\,g+1,\,\kappa+1)\bigr).
$$

This function is computable by the previous step, and because maxima and sums of computable functions are computable ([L73–L85](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L73-L85)).

**The oscillating case.** If the class is oscillating, the window hypothesis is applied with the start $M=\max(N,N_1)$ ([L87–L90](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L87-L90)).
It gives $m$ with $M\le m<M+W$ and $u_{Lm+r}<0$.
Then $N\le m$, and $m\le M+W\le N'(N,k,H)$.

**The other case.** If the class is not oscillating, the lemma gives $s>0$ and $\rho>0$, and the normal form applies ([L91–L93](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L91-L93)).
The search theorem is used with $a+1,b,c,g+1,\kappa+1$ and the start $M=\max(N,N_0)$ ([L94–L98](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L94-L98)).
Its hypotheses are written with $1/a$, $1/g$ and powers of $\kappa$, and they ask for $a>0$, $g>0$ in the first alternative, and $\kappa\ge1$.
The shift by one in the normal form supplies these.
The search returns $m$ with $M\le m\le S$ and

$$
(Am+C)(1-\Re(\ell^m/z))+B\,\Im(\ell^m/z)+g_0<0.
$$

So $N\le m\le N'(N,k,H)$ ([L99](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L99)).
By the identity at $x=m$, and because $\rho^m>0$, this gives $D(m,m)<0$ ([L100–L102](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L100-L102)).
Since $m\ge N_0$ and $s>0$, the sign threshold gives $u_{Lm+r}\,D(m,m)>0$ ([L103](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L103)).
A nonnegative $u_{Lm+r}$ would make that product at most $0$, so $u_{Lm+r}<0$ ([L104–L108](../Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean#L104-L108)).

[`class_forms_and_positivity`](../Edition/P/Roth/R/RecurrencePositivityResults.lean#L17-L23) applies the theorem to the sign threshold, the oscillating window and `critical_class_parameters_computable` at [L23](../Edition/P/Roth/R/RecurrencePositivityResults.lean#L23) of `RecurrencePositivityResults.lean`.

### A count-six example where the two indices matter

Can the leading term be nonnegative at every index and the class still
fail the stability test? Take $a=3+4i$ and the integer sequence

$$
u_n=n(5^n-\Re(a^n))+\Im(a^n).
$$

It satisfies the order-six recurrence with characteristic polynomial
$(X-5)^2(X^2-6X+25)^2$. Indeed, each of $5,a,\bar a$ occurs with a
linear polynomial coefficient, so applying the shift minus that base
twice kills its term. In the [source's list order](../Edition/Statements/SkolemPositivity.lean#L16-L20)
the coefficients are `[-15625, 13750, -5775, 1460, -231, 22]` and the
initial terms are `[0, 6, 88, 770, 4272, 13694]`. Thus $H=15625$ suffices.

Use residue zero and take $L$ to be [`skolemPeriod 6`](../Edition/Statements/SkolemPositivity.lean#L34-L37).
Put $\rho=5^L$ and $\ell=(a/5)^L$. The number $a/5$ has infinite order
since its sum with its inverse is $6/5$, which is not an algebraic integer.
Thus the three bases $\rho,\rho\ell,\rho\bar\ell$ remain distinct.
All have modulus $\rho$ and all three coefficients still have degree one,
giving [dominant count](../Edition/Statements/SkolemPositivity.lean#L84-L94) six.
The coefficient polynomials in that order are $Lx$, $(-Lx-i)/2$ and
$(-Lx+i)/2$. Evaluating them at $x$ while retaining the powers at $m$ gives

$$
D(x,m)=\rho^m\big(Lx(1-\Re(\ell^m))+\Im(\ell^m)\big).
$$

* The [oscillation test](../Edition/Statements/SkolemPositivity.lean#L99-L100)
  fails because $E(m)=\rho^m L(1-\Re(\ell^m))\ge0$.
* The [stability test](../Edition/Statements/SkolemPositivity.lean#L96-L97)
  fails too. Fix any large $x$. The powers of $\ell$ are dense on the
  unit circle, so we can find $\ell^m=e^{-i\theta}$ with $0<\theta<\pi$
  as small as needed. Then $D(x,m)<0$ exactly when
  $Lx<\sin\theta/(1-\cos\theta)=\cot(\theta/2)$.
* The [critical form](../Edition/Statements/SkolemPositivity.lean#L102-L114)
  holds with $z=1$, $A=L$, $B=1$, $C=0$. In particular $0<1<7L$.
  This one class therefore violates the tame promise.

The distinction is that the actual term is $u_{Lm}=D(m,m)$. For a
negative term the angle must now satisfy $\cot(\theta/2)>Lm$ at the
very index that produces it. Density alone gives no such rate.
In the source, [`tame_dichotomy_assembly_holds`](../Edition/P/Roth/D/DecisionFromClassDichotomy.lean#L33-L46)
uses the exclusion of the critical form. The proof passes `hD.2` to both
searches for a negative term (`P.M48845 27–40`).

## The actual finite tests

For a qualifying nonempty class, **P** 133–143 gives computable $K=K(k,H)$ and $K'=K'(k,H)$ with one of two outcomes.

* Every class term from $K$ onward is nonnegative.
* There is a negative class term with $K\le m\le K'$, and there are negative class terms arbitrarily far out.

`P.M75304 76–85` specifies a cutoff for stable classes and a stronger bounded waiting time for oscillating classes, supplied in `P.M74638 115–134` and `P.M53760 290–306`.
`P.M48845 8–40` combines these with the count-six argument. `P.M48845 42–60` handles the empty form directly.
The negative witness in the bounded interval makes a finite decision possible. The arbitrarily late witnesses justify rejecting ultimate positivity.

Set $H$ to the maximum absolute value in both input lists, defaulting to zero (`P.M43655 14`).
The code checks nonnegativity on these **inclusive intervals of original indices**.

| Question | First index | Last index |
| --- | --- | --- |
| Global positivity | $0$ | $L\max(K,K'+1)$ |
| Ultimate positivity | $LK$ | $L(K'+1)$ |

`P.M34347 138–156` formalizes the inclusive test and its computability.
`P.M48845 62–114` uses division with remainder for the global test.
Every class witness in $[K,K']$ lands between $LK$ and $L(K'+1)-1$.
The ultimate test covers these witnesses, and the global test also includes the whole prefix before $LK$.
`P.M48845 115–147` proves that passing the ultimate test gives nonnegativity from $LK$ and that any eventual lower bound rules out the arbitrarily late negative witnesses.

### How the cutoff for stable classes is proved

The cutoff for stable classes is supplied by [`stable_threshold_effective`](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L134-L139) (`w117112`, `P.M74638 129–134`).
Its work is done by [`stable_threshold_with_bounds`](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L21-L132) (`w450960`, `P.M74638 16–127`), which this subsection follows.
Labels such as L94–L96 link to lines of the reading-edition file `EffectiveStableThreshold.lean`.
The matching lines of `P.M74638` are five lower.

**What is proved.** [`NonnegCaseThreshold`](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L82-L85) for a function $N_{\mathrm{st}}(k,H)$ says that every stable class form has $u_{Lm+r}\ge0$ for all $m\ge N_{\mathrm{st}}(k,H)$.
The theorem takes a bound $B$ with [`AlgebraicDataBoundWith`](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L25-L33) and a sign threshold $N$ with [`StrictDominantSignAgreement`](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L74-L78).
It also takes the two statements [`ExpPolyVanishingUnique`](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L15-L17) and [`ClassFormCanonical`](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L37-L41).
It proves the property for [`effectiveCutoffBound`](../Edition/P/Roth/E/EffectiveCutoffComputability.lean#L21-L22), which is

$$
N_{\mathrm{st}}(k,H)=\max\bigl(N(k,H),\ U(k,B(k,H))+1\bigr).
$$

Here $U(k,b)$ is [`uniformCutoffBound`](../Edition/P/Roth/E/EffectiveCutoffComputability.lean#L15-L19), a maximum of elimination bounds that is described below.
In the rest of this subsection $B$ stands for the value $B(k,H)$.

**The empty form.** If $s=0$, the class form is an empty sum, so $u_{Lm+r}=0$ ([L26–L31](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L26-L31)).
From here on $s>0$.

**An algebraic form with the same terms.** The bound gives a number field $K$ of degree at most $k!$, an embedding $\sigma:K\to\mathbb C$ and a ring map $\tau:K\to K$ with $\sigma(\tau(x))=\overline{\sigma(x)}$ ([L32](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L32)).
For the class $r$ it gives bases $\alpha'_j\in K$, polynomials $P'_j\in K[X]$ and a nonzero $\Delta\in K$ such that the bases $\sigma(\alpha'_j)$ and the polynomials $\sigma(\Delta)^{-1}\sigma(P'_j)$ are a class form of the same class ([L33](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L33)).
Each of $\Delta$, the $\alpha'_j$ and the coefficients of the $P'_j$ is an algebraic integer whose image under every embedding of $K$ has absolute value at most $B$.
Both forms represent $u_{Lm+r}$, so by [`expPoly_terms_match_of_eq`](../Edition/P/Roth/O/OscillatingNegativityWindows.lean#L22-L26) every term of the given form is a term of the algebraic one ([L35–L37](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L35-L37)).
This gives a map $f$ with $\sigma(\alpha'_{f(i)})=\beta_i$ and $\sigma(\Delta)^{-1}\sigma(P'_{f(i)})=Q_i$ ([L38](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L38)).
Set $\alpha_i=\alpha'_{f(i)}$ and $P_i=\Delta^{-1}P'_{f(i)}$.
Then $\sigma(\alpha_i)=\beta_i$ and $\sigma(P_i)=Q_i$ ([L55–L62](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L55-L62)), and $\alpha_i\ne0$ because $\beta_i\ne0$ ([L63–L65](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L63-L65)).

**Heights.** An algebraic integer of $K$ whose image under every embedding has absolute value at most $B$ has height at most $\log(B+1)\le B$ ([L39–L49](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L39-L49)).
The height of a product is at most the sum of the two heights, and an inverse has the same height ([L50–L53](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L50-L53)).
So each $\alpha_i$ has height at most $B\le2B$ ([L66–L68](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L66-L68)).
Each coefficient of $P_i$ has height at most $2B$, one $B$ for $\Delta^{-1}$ and one for the coefficient of $P'_{f(i)}$ ([L69–L78](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L69-L78)).

**Counts and degrees.** The canonical statement gives $\sum_i(\deg Q_i+1)\le k$ ([L34](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L34)).
So $s\le k$ ([L79–L83](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L79-L83)) and $\deg Q_i\le k$ for each $i$ ([L84–L88](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L84-L88)).
Because $\sigma$ is injective, $\deg P_i=\deg Q_i$, so every $\deg P_i$ is at most $k$ ([L89–L93](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L89-L93)).

**The torus form.** [`exists_torus_form_of_expPoly`](../Edition/P/Roth/C/ConjugateTorusParametrization.lean#L304-L325) (stated at `P.M34456 298–319`) is applied to $K,\sigma,\tau$, the bases $\alpha_i$, the polynomials $P_i$ and the height bound $2B$ ([L94–L96](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L94-L96)).
It gives a period $p>0$ and exponent vectors $e_1,\dots,e_{2s}\in\mathbb Z^s$.
For each $r'$ and each $\varepsilon$ it gives polynomials $c_1,\dots,c_{2s}\in K[X]$, which depend on $(r',\varepsilon)$.
The unit torus is the set of $z\in\mathbb C^s$ with $|z_j|=1$ for every $j$.
For a real $x$ and a point $z$ of the unit torus write

$$
\Lambda_{r',\varepsilon}(x,z)=\sum_{i=1}^{2s}\sigma(c_i)(x)\prod_{j=1}^{s}z_j^{e_{ij}}.
$$

Let $d=[K:\mathbb Q]$ and $t_d=\mathrm{torsionBound2}(d)$, and set ([L97–L99](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L97-L99))

$$
D_0=\mathrm{factorialPowBound}\bigl(s,\ \mathrm{boxSizeBound}(s,d,4B\,t_d)\bigr),\qquad h_c=4B+4B\,t_d+2.
$$

Besides $p>0$, the proof uses six of the properties that the theorem lists.

* Each entry $e_{ij}$ has absolute value at most $D_0$.
* For $r'<p$ and $\varepsilon<2$, each coefficient of each $c_i$ has height at most $h_c$.
* Each $c_i$ has degree at most $\max_i\deg P_i$, which is at most $k$.
* $\Lambda_{r',\varepsilon}(x,z)$ has imaginary part $0$ for every real $x$ and every $z$ on the unit torus.
* If $\Re\Lambda_{r',\varepsilon}(x,z)\ge0$ for every $z$ on the unit torus, then $D(x,2(pq+r')+\varepsilon)\ge0$ for every $q$.
* If the class is stable, then for all large real $x$, $\Re\Lambda_{r',\varepsilon}(x,z)\ge0$ for every $z$ on the unit torus.

**No sign change beyond the elimination bound.** Set $X_0=\mathrm{eliminationRootBound}(d,s,2s,D_0,k,h_c)$, with [`eliminationRootBound`](../Edition/P/Roth/T/TorusEliminationNonvanishing.lean#L24-L25) ([L100](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L100)).
[`torusElimination_eval_ne_zero`](../Edition/P/Roth/T/TorusEliminationNonvanishing.lean#L27-L32) (stated at `P.M42140 21–26`) is about [`torusEliminationPolynomial`](../Edition/P/Roth/T/TorusMinimumEliminationPolynomial.lean#L170-L172), a polynomial in one variable over $K$ built from $D_0$, the $c_i$ and the $e_i$.
From the first three properties it gives that the image of this polynomial under $\sigma$ is nonzero at every real $x>X_0$.
[`torus_nonneg_of_eliminant_ne_zero`](../Edition/P/Roth/T/TorusMinimumEliminationPolynomial.lean#L198-L207) (stated at `P.M15772 193–202`) takes the first and fourth properties, that fact and the conclusion of the sixth.
It gives $\Re\Lambda_{r',\varepsilon}(x,z)\ge0$ for every $r'<p$, every $\varepsilon<2$, every real $x>X_0$ and every $z$ on the unit torus ([L101–L106](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L101-L106)).
The assumption that the class is stable is used only here, to get the conclusion of the sixth property ([L106](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L106)).

**The cutoff exceeds the elimination bound.** $U(k,b)$ is the maximum over $n\le k$ and $d'\le k!$ of the same expression as $X_0$, with $n$ in place of $s$, $d'$ in place of $d$ and $b$ in place of $B$.
Since $s\le k$ and $d\le k!$, this gives $X_0\le U(k,B)$ ([L108–L117](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L108-L117)).
So $m\ge U(k,B)+1$ gives $X_0<m$ ([L118–L119](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L118-L119)).

**From the torus to the sequence.** Write $m=2(pq+r')+\varepsilon$ with $\varepsilon=m\bmod2$, $r'=\lfloor m/2\rfloor\bmod p$ and $q=\lfloor\lfloor m/2\rfloor/p\rfloor$ ([L121–L122](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L121-L122)).
Then $r'<p$ and $\varepsilon<2$, so the previous two steps and the fifth property with $x=m$ give $D(m,m)\ge0$ ([L123–L125](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L123-L125)).
Since $m\ge N(k,H)$ and $s>0$, the sign threshold gives $u_{Lm+r}\,D(m,m)>0$ ([L126–L127](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L126-L127)).
A negative $u_{Lm+r}$ would make this product at most $0$, so $u_{Lm+r}\ge0$ ([L128–L132](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L128-L132)).

**The final theorem.** `stable_threshold_effective` proves [`StableThresholdEffective`](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L62), which says that a computable function with this property exists.
It gets `ClassFormCanonical` from [`transfer_class_form_bounds`](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L81), a computable $B$ from [`algebraic_data_bound_effective`](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L285-L286) and a computable $N$ from [`sign_threshold_effective`](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L115-L116) ([L135–L137](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L135-L137)).
The cutoff is then computable by [`computable_effective_cutoff_bound`](../Edition/P/Roth/E/EffectiveCutoffComputability.lean#L205-L208) ([L138–L139](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L138-L139)).

## Removing the class promise

For $k\le5$, the dominant count is at most the full count, hence at most five. `P.M44675 55–66` applies the tame procedures directly.
When $d=0$, $D(x,m)=E(m)$ independently of $x$. Either a negative value exists or the class is stable with $X=0$ (`P.M44675 13–32`).

For simple lists the root expansion has constant coefficients. After taking $L$th powers, distinct roots may merge, but a sum of constants is still constant.
`P.M30657 13–64` uses uniqueness to show that **every** polynomial in any class form has degree zero.
`P.M30657 66–92` applies both dominant-degree-zero decision procedures.
`Statements.SkolemPositivityProved 55–76` also identifies the simple global result with the proposition used in the companion Skolem theorem. This identification concerns the correctness specification, without asserting that the Boolean functions coincide.

To trace the assembly start at `P.M40932 11–31` and `P.M19548 11–18`.
To inspect the finite tests, use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics) with the indicated archive present.

## Three proof chains in detail

The sections above summarise the sign estimate, the finite tests and the removal of the tame promise. This
section unpacks three of those chains step by step. Throughout, **proved** means proved in the cited file
from its stated hypotheses; **imported** means taken as a hypothesis of the cited theorem (its own proof
lies in another module, not traced here).

### 1. Algebraic bounds become a computable sign threshold (`P.M05302`)

The target is `StrictDominantSignAgreement`
([definition](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L74-L80)): a computable $N(k,H)$ such
that $m\ge N(k,H)$ implies $u_{Lm+r}D(m,m)>0$ for every nonempty class form. The transfer theorem
[`sign_threshold_with_bounds`](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L16-L24) proves this for the
explicit threshold $N(k,H)=\mathtt{combinedGapThreshold}\ A\ C\ k\ (B\,k\,H)$,
where $C$ denotes `auxBound3`. It uses four imported inputs.

* `hA : InfinitePlaceExponentialSumBounds A` and `hC : GeneratorDiscriminantBounds auxBound3` — the
  exponential-sum and discriminant estimates, used only through the comparison $\lVert T'\rVert<\lVert
  T\rVert$ unpacked above;
* `hLift66 : AlgebraicDataBoundWith B`, which says
  ([definition](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L25-L33)) that every bounded
  recurrence has a number field $K$ of degree $\le k!$, an embedding $\sigma:K\to\mathbb C$, a conjugation
  lift $\tau$ with $\sigma(\tau x)=\overline{\sigma x}$, and, in every residue class, data $\alpha_i,P_i,D$
  with $D\ne0$ representing $u_{Lm+r}$ after applying $\sigma$ and scaling by $(\sigma D)^{-1}$, all
  integral of house at most $B(k,H)$;
* `hIndepAux11 : ClassFormCanonical`, which says
  ([definition](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L37-L41)) that **every** class
  form has $\sum_i(\deg Q_i+1)\le k$, nondegenerate bases, and conjugation symmetry.

Fix $k,H,a,u$ bounded data, a residue $r<L$, a nonempty form $\beta,Q$ and $m\ge N(k,H)$. The proof at
[L16–L24](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L16-L24) obtains $(K,\sigma,\tau)$ and the
algebraic form $(\alpha,P,D)$ from `hLift66`, applies canonicity to that algebraic form to get the degree
count, nondegeneracy and conjugation data, and rewrites $D(m,m)$ using representation invariance: two forms
of the same residue have the same dominant part
([proof](../Edition/P/Roth/D/DominantPartRepresentationInvariance.lean#L24-L40), by matching terms via
coefficient uniqueness). Hence it suffices to prove the product inequality for the algebraic form, whose
arithmetic data are controlled.

The bookkeeping that feeds the comparison lemma is
[L26–L50](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L26-L50):

1. **The algebraic form is nonempty.** If $s'=0$ there would be no index matching index $0$ of the original
   nonempty form; matching via uniqueness gives $s'>0$ (L26–L28).
2. **Degrees are preserved and bounded.** Scaling by the nonzero constant $(\sigma D)^{-1}$ preserves
   `natDegree` (L29–L30), so the canonical count $\sum_i(\deg P_i+1)\le k$ transfers (L31); each degree is
   $\le k$ by a single-term estimate (L32–L35); and $s'\le k$ since each summand is at least $1$ (L36–L40).
   Each $P_i\ne0$ (L41).
3. **Nondegeneracy transfers to $K$.** If a ratio $(\alpha_i/\alpha_j)^p=1$ in $K$, applying $\sigma$ gives
   the same relation for $\sigma\alpha_i/\sigma\alpha_j$, contradicting canonicity (L42–L46).
4. **Houses gain one unit of slack.** The bound $B(k,H)$ in $K$ is weakened to $B(k,H)+1$ by monotonicity
   (`linarith`) (L47–L50) — exactly the $B+1$ hypothesis of the comparison lemma.

Now split the $\sigma$-image sum at the maximal modulus
([L51–L64](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L51-L64)). A maximal index exists since $s'>0$
(L55–L58). Let $T$ be the sum over dominant indices of $\sigma(P_i(m))\,\sigma(\alpha_i)^m$ and $T'$ the
rest (L59–L62). Every hypothesis of `dominant_sum_beats_rest` has now been verified — $s'\le k$, $[K:\mathbb
Q]\le k!$, nondegenerate bases, $P_i\ne0$, $\deg P_i\le k$, houses $\le B+1$, a maximal-modulus index, and
all norms $\le\rho$ — so the imported comparison estimate (whose proof is the passage-translated passage
above) yields $\lVert T'\rVert<\lVert T\rVert$ (L63–L64). This is the **only** place in this chain where the
deep exponential-sum lower bound enters.

It remains to convert $\lVert T'\rVert<\lVert T\rVert$ into a statement about real parts. Reconstructing
$u_{Lm+r}$ from the algebraic form gives $u_{Lm+r}=(\sigma D)^{-1}(T+T')$ in $\mathbb C$
([L65–L73](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L65-L73)), and the dominant part of the algebraic
form is exactly $(\sigma D)^{-1}T$ (L74–L80). Conjugation symmetry of the algebraic form implies this
dominant sum is real: pairing each index $i$ with its conjugate partner $c(i)$ is an involution preserving
the maximal modulus set, and evaluations conjugate accordingly
([proof](../Edition/P/Roth/D/DominantPartRepresentationInvariance.lean#L42-L57)); applied here it gives
$\Im((\sigma D)^{-1}T)=0$ ([L81–L84](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L81-L84)).

Therefore, with $R$ the real dominant part, $R=\Re((\sigma D)^{-1}T)$ and $u_{Lm+r}=R+\Re((\sigma
D)^{-1}T')$ ([L85–L93](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L85-L93)). Multiply the norm
inequality by $\lVert(\sigma D)^{-1}\rVert>0$: the rest's real part is at most its norm, while the dominant
part's norm equals the absolute value of its real part because its imaginary part vanishes (L94–L104). Hence
$|\Re((\sigma D)^{-1}T')|<|\Re((\sigma D)^{-1}T)|$. Trichotomy on the dominant real part finishes
([L105–L113](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L105-L113)): if it is negative, the sum
$R+\Re((\sigma D)^{-1}T')$ is still negative; if positive, still positive; zero is impossible since it would
force $|\Re((\sigma D)^{-1}T')|<0$. In both surviving cases the product $u_{Lm+r}D(m,m)$ is positive —
indeed both factors are nonzero with the same sign.

Computability is assembled separately
([L115–L122](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L115-L122)): computable witnesses $A$,
`auxBound3` and $B$ are obtained from `simple_data_computable`, `cube_bound_computable_exists` and
`AlgebraicDataBoundEffective`, and `computable_combined_gap_threshold` (whose threshold is an explicit finite supremum expression plus $4\cdot\mathrm{factorialGapBound}\,k\,B\cdot\mathrm{gapCombinationFactor}\,k\,B$ plus $B+4$,
[definition](../Edition/P/Roth/C/CombinedGapThresholdComputability.lean#L26-L28),
[computability](../Edition/P/Roth/C/CombinedGapThresholdComputability.lean#L87-L90)) shows $N(k,H)$
computable. The bound $B$ itself is effective: its specification
([`algebraicDataBound_spec`](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L208-L245)) starts from a
splitting-field representation of degree $\le k!$ with conjugation lift and root multiplicities summing to
$k$ ([statement](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L63-L72), [degree
bound](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L82-L96)), proves coefficient bounds by an
imported interpolation bound ([L139–L144](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L139-L144)),
groups $L$th powers using that $L$ kills torsion in degree $\le k!$ ([torsion
lemma](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L56-L61)) via an imported progression bound
(L220–L222 of the same file), and raises all houses to the single computable bound `algebraicDataBound`
(L205–L206, L223–L234), summarised as
[`algebraic_data_bound_effective`](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L285-L286). The full
wiring — canonical bounds, then the sign threshold — is
[`class_forms_and_positivity`](../Edition/P/Roth/R/RecurrencePositivityResults.lean#L17-L23).

### 2. A class dichotomy becomes two finite interval tests (`P.M48845`, `P.M34347`)

Suppose a predicate $P$ admits a computable dichotomy: computable $N,N'$ such that every nonempty $P$-class
either is nonnegative from $N(k,H)$ onward, or has a negative term in $[N,N']$ and negative terms
arbitrarily far out ([definition](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L106-L116)). This
chain gives computable Boolean tests for global and ultimate positivity on valid
list inputs whose nonempty class forms all satisfy $P$
([specifications](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L118-L126)). No further analysis
of $P$ enters; the searches for stable, oscillating and critical witnesses are entirely inside the
dichotomy's proof.

First, the dichotomy is restated for list recurrences
([`list_recurrence_sign_dichotomy`](../Edition/P/Roth/D/DecisionFromClassDichotomy.lean#L48-L66)). Given a
valid list input and residue $r$, height bounds make it a `BoundedRecurrenceData` (L57, imported), and the
decomposition theorem ([traced above](#how-the-existence-proof-builds-a-class-form)) supplies one class form
$\beta,Q$ for this residue (L58). If $s=0$ the form
is empty, so $u_{Lq+r}=0$ for every $q$ (L60–L65) and the left, eventually-nonnegative outcome holds
trivially. If $s>0$, the assumed dichotomy applies directly, using the promise that **every** nonempty form
satisfies $P$ (L66). This is where the proof uses `AllNonemptyClassesSatisfy`.

Second, the finite check itself is proved correct and primitive recursive
([`checkNonnegativeInterval`](../Edition/P/Roth/P/PrimitiveRecursiveListRecurrences.lean#L143-L158)): it
folds `decide (m < lo) || decide (0 ≤ u m)` over `List.range (hi+1)`, i.e. it tests exactly the indices in
$[lo,hi]$ (scanning from $0$ but skipping $m<lo$). Primitive recursiveness uses that iterating the
recurrence step is primitive recursive
([L129–L134](../Edition/P/Roth/P/PrimitiveRecursiveListRecurrences.lean#L129-L134)) together with fold/range/lt primrec lemmas. Correctness is an
induction on the folded list: the `and`/`or` fold is true iff every listed index $\ge lo$ passes
([`check_nonnegative_interval_iff`](../Edition/P/Roth/P/PrimitiveRecursiveListRecurrences.lean#L160-L182)).

Third, computability plumbing ([L68–L91](../Edition/P/Roth/D/DecisionFromClassDichotomy.lean#L68-L91))
expresses $k=\mathtt{length}$, $H$, $L$, $K=N\,k\,H$, $K'+1$, $LK$, $L(K'+1)$ and $L\max(K,K'+1)$ as
computable compositions (`Primrec` multiplication/maximum and length/height lemmas). The $+1$ in $K'+1$ is
built in here (L79–L80) so that the inclusive upper endpoint below covers the class witness at index $K'$.

**Global test.** The Boolean function checks $[0,\,L\max(K,K'+1)]$
([L92–L99](../Edition/P/Roth/D/DecisionFromClassDichotomy.lean#L92-L99)). Correctness rewrites the goal by
the interval iff and proves the contrapositive form (L96–L97): if the check passes but some $u_m<0$ (L108),
write $m=Lq+r$ with $q=m/L$, $r=m\%L<L$ (L104–L105) and apply the list dichotomy at $r$ (L98–L99). Three
cases ([L109–L120](../Edition/P/Roth/D/DecisionFromClassDichotomy.lean#L109-L120)):

* left outcome and $q\ge K$: the class term $u_m$ is nonnegative — contradiction (L110–L113);
* left outcome and $q<K$: then $q+1\le K$, so $m<L(q+1)\le LK\le hi$, and the passing check already gives
  $u_m\ge0$ — contradiction (L114–L117). This is why the global test must include the whole prefix before
  $LK$;
* right outcome: the bounded witness $q_0\in[K,K']$ with $u_{Lq_0+r}<0$ satisfies $Lq_0+r\le hi$ since
  $L(q_0+1)\le L(K'+1)\le hi$, again contradicting the passing check (L118–L120).

The converse is trivial: global nonnegativity restricts to the interval (L97).

**Ultimate test.** The Boolean function checks $[LK,\,L(K'+1)]$
([L121–L130](../Edition/P/Roth/D/DecisionFromClassDichotomy.lean#L121-L130)). Forward: a passing check
yields eventual nonnegativity with the explicit bound $LK$ (L132–L133). For $m\ge LK$ write again $m=Lq+r$;
then $q\ge K$ by division monotonicity (L134–L136). The left outcome gives $u_m\ge0$ (L137–L139). In the
right outcome the witness index $Lq_0+r$ lies in the checked interval: $LK\le Lq_0$ by monotonicity (L141)
and $Lq_0+r<L(q_0+1)\le L(K'+1)$ (L140–L142), so the check gives $u_{Lq_0+r}\ge0$, contradicting its
negativity (L143). Backward: from eventual nonnegativity $\langle M_0,\cdot\rangle$, every checked $m\ge LK$
has $q=m/L\ge K$ (L144–L147); the left outcome applies as before, and in the right outcome the arbitrarily
late negative term at some $q_0\ge M_0$ contradicts eventuality because $Lq_0+r\ge q_0\ge M_0$ (using
$q_0\le Lq_0$, L151–L153). Note the upper endpoint is discarded here (`_` at L144): dichotomy plus
eventuality already forces all terms with $q\ge K$ nonnegative, whereas the forward direction needs the
upper endpoint to catch the bounded witness.

### 3. Discharging the promise: order at most five, and simple lists

The deciders above assume `AllNonemptyClassesSatisfy P`. Two mechanisms
remove that condition. The first is
predicate strengthening: if $P'\Rightarrow P$ pointwise and $P$ has an effective dichotomy, the **same**
$N,N'$ give a dichotomy for the stronger predicate $P'$
([`dichotomy_of_imp`](../Edition/P/Roth/P/PositivityClassificationAssembly.lean#L13-L17)). The second is
proving the promise outright for special inputs.

**Degree zero implies stable or oscillating.** If `maximalDominantDegree = 0` then the class is stable or
oscillating
([`stable_or_oscillating_of_degree_zero`](../Edition/P/Roth/P/PositivityClassificationAssembly.lean#L19-L38)).
Either some $E(m)<0$ (oscillating, L21–L22) or $E(m)\ge0$ for all $m$ after `push_neg` (L24). In the latter
case every dominant polynomial has degree $\le$ the maximum $=0$, hence degree $0$ (L25–L28); taking the
stability bound $X=0$ (L29), and since a degree-zero polynomial evaluates to its constant coefficient,
`realDominantPart` coincides with `dominantLead2` for every $x,m$ (L30–L36),
so stability follows from $E(m)\ge0$
(L37–L38). No threshold is needed: with $d=0$ the dominant part is independent of $x$. Strengthening
transfers the tame dichotomy first to `stable ∨ oscillating`, then (by this lemma) to `maximalDominantDegree
= 0`, yielding all three decision packages from one dichotomy
([assembly](../Edition/P/Roth/P/PositivityClassificationAssembly.lean#L48-L55)).

**Order at most five.** Reuse the tame deciders $f,g$ themselves
([L61–L63](../Edition/P/Roth/P/PositivityClassificationAssembly.lean#L61-L63)): what must be proved is that
every nonempty class of a list with $k\le5$ is tame, via its third disjunct
`dominantMultiplicitySum β Q ≤ 5` ([tame
definition](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L56-L58)). Canonicity bounds the
**full** count: $\sum_i(\deg Q_i+1)\le k$ (L67, with the list converted to bounded recurrence data by the
imported height lemma); the dominant count is a sub-sum over a filter, hence no larger (L68–L70:
`Finset.sum_le_sum_of_subset`). `omega` closes $c\le\sum_i(\deg Q_i+1)\le k\le5$ (L71), the tame promise
holds, and the tame specifications give both tests unconditionally (L72). The algorithm is unchanged; only
its correctness hypothesis is discharged by counting.

**Simple lists: every class polynomial is constant.** For a simple list the imported input is a root
expansion in a splitting field: $u_m=\sum_j\gamma_j z_j^{\,m}$ with distinct nonzero roots $z_j$
([specification](../Edition/P/Roth/S/SimpleRecurrencePositivitySpecs.lean#L21-L27), whose proof begins by
adjoining the separable characteristic polynomial's root set
([L150–L162](../Edition/P/Roth/R/RecurrenceRootAndDeterminantHeights.lean#L150-L162))). Two proved steps
convert this into "every $Q_i$ has degree zero"
([`simple_class_term_nat_degree_zero`](../Edition/P/Roth/S/SimpleRecurrenceNonnegativityDeciders.lean#L52-L70)):

1. *Grouped constants stay constant.* For `polynomialAtBase` — the sum of $Q_j$ over indices with
   $\beta_j=b$ ([definition](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L14-L16)) — if
   every $Q_j=C(c_j)$ is constant, the grouped polynomial is the single constant $C(\sum_{\beta_j=b}c_j)$,
   with `natDegree` zero even when the sum vanishes
   ([`nat_degree_grouped_constants`](../Edition/P/Roth/S/SimpleRecurrenceNonnegativityDeciders.lean#L19-L27)).
   Distinct roots may merge after raising to $L$th powers, but a sum of constants is still constant.
2. *Uniqueness identifies coefficients across representations.* For any two forms of the same subsequence,
   $Q_i$ equals the grouped polynomial of the other form at base $\beta_i$
   ([`polynomial_at_base_eq_class_term`](../Edition/P/Roth/S/SimpleRecurrenceNonnegativityDeciders.lean#L29-L50)):
   over the union $S$ of both base sets (L34–L38), with $0\notin S$ (L39–L42), the grouped difference sums
   to zero at every $m$ because both grouped sums reconstruct the same subsequence value ([grouped-sum
   lemma](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L28-L37)); coefficient uniqueness
   for vanishing exponential sums
   ([statement](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L39-L52)) then forces the
   difference to vanish at $\beta_i$ (L43–L48), and injectivity of $\beta$ identifies the grouped value with
   $Q_i$ (L49–L50).

Apply this to the simple expansion: applying $\sigma$ to $u_{Lm+r}=\sum_j\gamma_j z_j^{Lm+r}$ gives bases
$\sigma(z_j)^L$ with constant coefficients $C(\sigma\gamma_j\cdot\sigma(z_j)^r)$ (L56–L67,
`map_sum`/`map_pow` then `ring`). The powered bases are nonzero (L68),
even if some coefficients vanish. By step 2, $Q_i$ equals the grouped constant
at $\beta_i$, hence has `natDegree` zero by step 1 (L69–L70). A simple list input
([definition](../Edition/P/Roth/I/IntegerRecurrencePositivityDecision.lean#L22-L24)) drops separability to
become a valid input (L76), gains linearity and height bounds from the list lemma (L77), and assembles
`IsSimpleRecurrence2` (L78–L79; cf.
[definition](../Edition/P/Roth/L/LinearRecurrenceZeroBoundConstants.lean#L23-L25)); then
`maximalDominantDegree`, a supremum over dominant indices
([definition](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L36-L37)), is $\le0$ since every
degree is zero (L80–L84). Finally the degree-zero deciders — whose specifications are
`DominantDegreeZeroDecisions`
([definition](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L133-L135)), supplied by
[`simpleDominantPositivityProof`](../Edition/P/Roth/R/RecurrencePositivityResults.lean#L33-L33) — are
instantiated with this discharged promise for both the global
([L86–L91](../Edition/P/Roth/S/SimpleRecurrenceNonnegativityDeciders.lean#L86-L91)) and ultimate
([L93–L98](../Edition/P/Roth/S/SimpleRecurrenceNonnegativityDeciders.lean#L93-L98)) tests. No new search or
threshold appears: discharging the promise is the entire content of the simple case.

```sh
python3 scripts/inventory.py --copies project-03 P.M48845
python3 scripts/inventory.py --read . project-03 P.M48845 | cat -n | sed -n '62,147p'
```
