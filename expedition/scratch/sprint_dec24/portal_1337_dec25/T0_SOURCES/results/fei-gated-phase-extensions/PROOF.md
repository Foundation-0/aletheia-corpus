# Friedgut–Kalai Fourier entropy–influence conjecture: gated phase extensions

**Status:** Restricted closure and bounded-interface theorems, not a proof of the general conjecture. Direct written audit only, no independent mathematical review, formal verification, or priority claim.

All coordinates are independent fair bits. For a sign-valued function f, write H(f) for the Shannon entropy in bits of its squared Walsh coefficients and I(f) for the sum of its flip influences. Coordinates are labeled by their variable sets in the Walsh expansion. The full Friedgut–Kalai conjecture asks for an absolute bound on H(f)/I(f). Here the constant depends on a fixed Fourier-rank or coordinate-interface bound and a fixed influence-budget margin, not on the number of steps, the total number of variables, or the degrees of the monomials. A bounded-rank selector may reuse arbitrarily many old coordinates.

## Gated extension lemma

Start with an arbitrary Boolean sign g(y) on old variables. Select r of these variables and let B(y) be the indicator that those r bits are all 1; the empty conjunction is 1. On a disjoint block of new variables x, take an event A with probability α in (0,1/2], and let u=1−2A. Put β=2^(-r) and define
```math
f(x,y)=g(y)\bigl(1-2A(x)B(y)\bigr).
```
Let h be binary entropy and v=1−2B. Then
```math
H(f)-H(g)\le h(\alpha)+\alpha r+\beta H(u)+4\beta\alpha(r+\log_2 e),
```
and
```math
I(f)-I(g)\ge\beta\bigl(I(u)-2r\alpha\bigr).
```

**Old Fourier marginal.** Under the squared Walsh distribution of f, the marginal on old frequency coordinates is the average, over inputs x, of the squared Walsh distribution in the y variables. Indeed, for each fixed y-frequency, Parseval in x yields exactly the sum over x-frequencies. For A=0 this conditional Walsh distribution is that of g, and for A=1 it is that of gv. The entropy of the resulting mixture is at most h(α)+(1−α)H(g)+α H(gv). Multiplication by v leaves the marginal on frequencies outside the r selected bits intact, by conditioning on those r inputs and using the same Parseval argument (the multiplication is then a scalar sign). Since the entropy of the remaining r frequency bits conditional on that unchanged marginal is between 0 and r, H(gv)−H(g)≤r. This proves the old-marginal bound.

**New Fourier marginal.** Parseval in y shows that the new-frequency law is (1−β) times unit mass at the empty frequency plus β times the squared Walsh law of u; the factor g(y) is merely a sign when y is fixed. Let w be the nonempty frequency mass of u, so w=4α(1−α). Given a nonempty frequency, its distribution in the mixture is exactly that of u conditioned on nonemptiness. Hence the mixture's entropy is
```math
\beta H(u)+h(\beta w)-\beta h(w).
```
Use h(t)≤t log₂(e/t) and h(w)≥w log₂(1/w), with zero entropy at a zero probability by continuity. The excess is at most βw(r+log₂ e), at most 4βα(r+log₂ e). Subadditivity of joint entropy now gives the stated inequality. This does not assume that the two Fourier marginal laws are independent.

**Influences.** Each new coordinate has precisely β times its influence in u, because the old variables are unchanged while it is flipped. An old coordinate outside the interface retains its influence in g exactly. For an old coordinate inside the interface, its flip indicator can change only if A=1 and all the other r−1 interface bits equal 1, with probability 2βα. A union is not needed here: bound the possible loss for each coordinate separately and add. For r=0 there are no such coordinates, as the displayed formula already states.

## Bounded Fourier rank instead of bounded old coordinates

The old event B need not be a conjunction. Suppose it has positive probability β, and its sign v=1−2B has Walsh support in a linear frequency subspace L of dimension d. The old entropy estimate still holds with d in place of r: multiplication by v induces a unitary Fourier operator, and convolution by its coefficients leaves each coset of L invariant. Thus the squared Fourier norm in each coset is unchanged. Conditional entropy within one coset is between 0 and d, so H(gv)−H(g)≤d. Moreover the old event is invariant under translations in the annihilator of L by the Walsh expansion, hence β≥2^(-d). The new marginal remains the same mixture with weight β. Replacing r by log₂(1/β) in its bound therefore proves
```math
H(f)-H(g)\le h(\alpha)+\alpha d+\beta H(u)+4\beta\alpha(d+\log_2 e).
```
For old inputs, any coordinate's flip indicator changes only where the private event occurs and flipping that old coordinate changes v. Thus the total possible old loss is at most α I(v), without a restriction on how many old variables v reads. The private contribution remains exactly β I(u), so
```math
I(f)-I(g)\ge\beta I(u)-\alpha I(v).
```

In particular, if d≤D at all steps and α I(v)≤(1−ε)β I(u) for a fixed ε in (0,1], while all private gates satisfy H(u)≤C₀ I(u), the total entropy of the constructed phase is at most
```math
\frac{C_0+2(D+\log_2 e)+2^{D-1}(1+D+\log_2 e)}{\varepsilon}\,I(f).
```
Indeed, the identical edge-isoperimetric calculation below bounds each entropy increase by the bracket times β I(u), and the loss condition makes the influence increase at least εβ I(u). Add over the construction starting with a constant sign. For example v can be the parity sign on s old coordinates, which has Fourier rank one and β=1/2, but I(v)=s. A conjunction of k≥2s private variables meets the influence budget with ε=1/2. The conclusion is uniform even if these parity selectors reuse an unbounded number of old coordinates.

## Several shared private gates under one selector

A single attachment can also reuse the same private pool across several gates. Let a selector s(y) be constant on cosets of the annihilator of a frequency subspace L of dimension d. Let its nonempty cells have masses β_j, and on one fresh block x take private sign gates u_j=1−2A_j with event masses α_j≤1/2 (constant +1 is allowed). Put
```math
f(x,y)=g(y)u_{s(y)}(x),\qquad J=\sum_j\beta_j I(u_j).
```
Assume H(u_j)≤C₀ I(u_j) for every j. Write v_x(y)=u_(s(y))(x). Then the following influence budget suffices for closure:
```math
\mathbb E_x I(v_x)\le(1-\varepsilon)J .
```
For a concrete sufficient condition, let v_j be the sign of the indicator of cell j (minus on the cell). It suffices that α_j I(v_j)≤(1−ε)β_j I(u_j) for each j, since the indicator of a flip of v_x is at most the sum of the activated cells' flip indicators. Neither independence nor disjoint supports of the private gates within x is needed.

To prove the entropy bound, put δ equal to the probability that some A_j activates. Conditioned on x, the old Fourier law is that of gv_x. The Walsh support of v_x is in L, so its coset totals coincide with those of g, by the block-unitary argument. When nothing activates the old law is exactly that of g. Thus the old-marginal entropy increase is at most h(δ)+δd: first split by activation, and conditional on activation the averaged old law still has the same coset totals as g. Since h(δ)≤sum_j h(α_j) (the union bit is determined by all the gate activation bits) and δ≤sum_j α_j, edge-isoperimetry and β_j≥2^(-d) give
```math
h(\delta)+\delta d\le 2^{d-1}(1+d+\log_2 e)J .
```

The private marginal is the mixture of the squared Walsh laws of u_j with weights β_j, by Parseval in the old variables. Put w_j=4α_j(1−α_j) for the nonempty Walsh mass of u_j and w=sum_j β_j w_j. Reveal the mixture label only on nonempty frequency; there are at most 2^d labels because there are at most 2^d selector cosets. The entropy of the private marginal is therefore at most
```math
\sum_j\beta_j H(u_j)+h(w)-\sum_j\beta_j h(w_j)+wd .
```
When w=0 this gives zero. Otherwise h(w)≤w log₂(e/w) and h(w_j)≥w_j log₂(1/w_j) show that the binary entropy difference is at most the sum of β_j w_j log₂(e w_j/w) over w_j>0. Each logarithm is at most d+log₂ e because w≥β_jw_j. Also w≤4 sum_j β_j α_j≤2J. Hence the full entropy increment is at most
```math
J\left(C_0+2(2d+\log_2 e)+2^{d-1}(1+d+\log_2 e)\right).
```
For private coordinates the total influence is exactly J. For old coordinates the total possible influence loss is at most the expectation of the flip influence of v_x, because a flip status can differ from that of g only when the multiplier changes sign. Thus the stated budget gives total influence gain at least εJ. The two inequalities telescope at a fixed maximum d and fixed ε. This bank version allows arbitrary sharing of the private variables within an attachment, but they must all be fresh relative to earlier attachments.

## Iterative closure for gates with enough private influence

Suppose the private gates u in a sequence of such extensions all satisfy H(u)≤C₀ I(u). Suppose r≤R at every step for some fixed nonnegative integer R, and each gate satisfies I(u)≥2(r+1)α. Then starting with a constant sign, the resulting Boolean function satisfies H(f)≤C_R I(f), with for example
```math
C_R=(R+1)\left(C_0+2(R+\log_2 e)+2^{R-1}(1+R+\log_2 e)\right).
```
The same conclusion with the larger of C_R and the initial ratio holds when starting from a nonconstant function with a known entropy–influence bound.

For the proof, cube edge-isoperimetry gives I(u)≥2α log₂(1/α)≥2α. To recall the basic form, for an event of size n in the d-cube its undirected edge boundary is at least n log₂(2^d/n). Induct on d, splitting the event into halves of sizes a and b. The two induction bounds plus |a−b| cross edges prove the claim using h(a/(a+b))≥2 min(a,b)/(a+b), the chord bound for the concave binary entropy. Divide twice the undirected boundary by 2^d to convert to flip influence. This also verifies the factor two for our normalization.

It follows that h(α)+αr≤I(u)(1+r+log₂ e)/2 and 4βα(r+log₂ e)≤2β I(u)(r+log₂ e). Thus the entropy increment is at most
```math
\beta I(u)\left(C_0+2(r+\log_2 e)+2^{r-1}(1+r+\log_2 e)\right).
```
Meanwhile the influence increment is at least β I(u)/(r+1) by the assumed gate condition. The bracket is nondecreasing in r, so each entropy increment is at most C_R times the influence increment. Summing the inequalities telescopes even if some entropy increments are negative.

## Monomial phase consequences

For the phase of an AND of k≥1 private bits, α=2^(-k) and I(u)=2kα. The established single-monomial bound H(u)≤4 I(u) is due to Gangopadhyay–Stănică. It also follows immediately here: the nonempty squared Walsh coefficients all equal 4α², their total mass is 4α(1−α), and the empty atom contributes at most that mass times log₂ e to entropy. Thus the entropy is at most 4α(1−α)(2k−2+log₂ e)≤8kα. The endpoint k=1, where the empty atom vanishes, is included.

Let a Boolean phase have algebraic normal form an XOR of distinct monomials. If these monomials can be ordered so each meets the earlier union in at most R variables and has more fresh variables than reused ones, the closure theorem with C₀=4 applies. This condition allows unbounded monomial sizes and arbitrarily many steps. For example, to every edge of an arbitrary simple graph append three or more fresh variables specific to that edge and take the XOR of the resulting monomials. The original endpoints are the only potentially reused variables, so R=2, even for dense overlap cores and unbounded numbers of occurrences at an original graph vertex.

There is a second conclusion for **linear** monomial hypergraphs, meaning different monomials share at most one variable. Suppose there is an ordering with at most R reused variables and at least one fresh variable in each monomial. Ignore constants and unary monomials temporarily. At a reused coordinate i, the derivative of a phase exponent is the parity of the conjunction events on the sets e−{i}, where e ranges over monomials containing i. Those sets are pairwise disjoint, by linearity, and nonempty since unary monomials are absent. Their indicators are independent and each has probability at most 1/2. The parity probability is one half of one minus the product of (1−2 times each probability), so it is nondecreasing when adding another such event and never exceeds 1/2. Thus none of the old influences decreases during the ordered construction: the influence increment is at least β I(u), not merely the generic lower bound. Apply the previous entropy increment estimate without the factor R+1. The ignored unary monomials multiply the phase by one Walsh character, shifting all frequency indices by a fixed subset and leaving entropy unchanged. They flip each corresponding influence from a value at most 1/2 to its complement, so they do not decrease total influence. A global sign is harmless. This includes hypergraphs whose incidence structure is a forest (order each tree from a root), but linearity with the stated ordering also permits cycles.

## Prior work and scope

The source conjecture is [Friedgut and Kalai, 1996](https://doi.org/10.1090/S0002-9939-96-03732-X). [O’Donnell–Tan](https://arxiv.org/abs/1304.1347) prove a strengthened biased-measure composition theorem on disjoint blocks. [O’Donnell–Wright–Zhou](https://www.cs.cmu.edu/~odonnell/papers/fei.pdf) cover symmetric and read-once decision-tree classes. [Chakraborty et al.](https://doi.org/10.1016/j.tcs.2016.05.006) treat read-once formulas with AND, OR, XOR and NOT and give sensitivity bounds. [Gangopadhyay–Stănică](https://eprint.iacr.org/2014/054) treat a single unrestricted monomial and other specific classes. [Shmalo, arXiv:2610.16069](https://arxiv.org/abs/2610.16069), studies bounded overlaps and shared-data selectors; §8.4 also credits earlier rare-activation reductions. The present theorem is a local increment relative to a nonconstant old function, paired with an influence budget that can be spent over arbitrarily many attachments. The coset formulation bounds spectral overlap by Fourier rank even when the physical overlap is large. [González–MacManus–Pereyra](https://arxiv.org/abs/2606.00246) give different coordinate criteria, and [Mergen’s cubic preprint](https://www.gokhanmergen.com/agentic-information-theory/papers/cubic-fei-sharp.html) treats bounded algebraic degree, unlike the unbounded degree allowed here. Searches for monomial XOR, private padding, linear and acyclic interaction hypergraphs, shared selectors, bounded overlap, and phase attachment did not establish priority for these exact hypotheses. None of these results resolves the unrestricted conjecture.

The gate addition is a multiplication of signs, hence an XOR of the corresponding predicates; it is not an OR rule. The marginal identities come from separate Parseval applications and are not a factorization. The permitted rank or reuse bound and the influence condition (or the independence at a linear shared star) are used at every step, not imposed only at the final gate. An exact integer Walsh check corroborated both marginal identities on 10,240 five-bit gated examples (all old Boolean signs on three bits, all nonempty private events of probability at most one half on two bits, and four interface sizes). The proof does not rely on the computation.
