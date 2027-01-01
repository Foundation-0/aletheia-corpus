PROVED_SHARP_BOUNDARY_WITH_COUNTEREXAMPLE

# Miracle 1 · Exact periodic lock and its failure over the reals

Use cyclic indices starting at zero, $d\ge2$, $(R^s x)_i=x_{i-s}$ and $z_+=\max(z,0)$.
In `miracle_1.py`, $l-v+(v-l)_+=(l-v)_+$ and $s-(s-r)_+=\min(r,s)$. Thus
$$u_i=\min(x_i,x_{i+1}),\quad v_i=(x_i-x_{i+1})_+,\qquad T=R^{-1}u+Rv.$$
Since $u+v=x$, mass is conserved. Rotations, constant translations and nonnegative scaling commute with $T$.
Use $F=RT$ and $A=R^{-1}T$, so $F_i=x_i-v_i+v_{i-2}$ and $A_i=v_i+u_{i+2}$.
Lock means eventual periodicity. A return $T^p y=R^s y$ implies $T^{pd}y=y$, and $A,T$ have the same periodic points.

## 1. Independent-set Lyapunov functions

For $1\le j\le\lfloor d/2\rfloor$, let $L_j,U_j$ be the minimum and maximum of $x(S)=\sum_{i\in S}x_i$ over cyclic $j$-sets containing no two consecutive sites, including across the seam.
**Theorem.** $L_j(Tx)\ge L_j(x)$, with equality throughout every recurrent orbit.
For any such $S$, put $D=\{i\in S:i+2\notin S\}$. Cancellation gives
$$F(x)(S)=x(S)-\sum_{i\in D}v_i+\sum_{i\notin S,\ i+2\in S}v_i.$$
Move each $i\in D$ with $v_i>0$ to $i+1$. The next gap was at least three, so the new set is independent of size $j$.
Its cost is precisely the first two terms. The last sum is nonnegative. Minimize and use rotation invariance.
If $T^{n_k}x\to x$ with $n_k\to\infty$, continuity gives $L_j(T^{n_k}x)\to L_j(x)$, forcing equality at every step.

Constants give equality. If $d=2j$, the two parity sums swap under $T$, so both extrema are invariant.
For $d=3$, a minimum at $i$ gives $A_i=x_i$. Otherwise when $2j<d$, strict increase is possible.
For $d=4$ take $(0,3,2,1)$. For $d\ge5$ take $(0,0,1^{d-5},3,2,1)$ with superscripts denoting repetitions.
Then $\min F(x)=1$ while site 0 alone or $\{1,3,\ldots,2j-3,d-1\}$ for $j\ge2$ costs $j-1$.

**Maxima.** For every $2j<d$, $U_j$ moves both ways. Pad short words on the right with zeros and use $A$.
For $j=1$, $(0,1^{d-1})$ gives $1\to2$ and $(3,1)$ gives $3\to2$.
For $j\ge2$, $(1,1)$ gives $1\to2$ as its ones move to $1,d-2$, extendible by sites $3,5,\ldots,2j-3$.
For $j=2$, $(2,1,1)$ gives $3\to2$. For $j\ge3$, $(1,0,0,2,1)$ costs 3 on $\{0,3,5,\ldots,2j-1\}$,
but its image has unit entries only at $0,1,3,4$ and zeros elsewhere, so $U_j\le2$.

## 2. Exact seven-site counterexample

Let $h=\lambda=(\sqrt{17}-3)/2$, so $0<h<1$ and $h^2=2-3h$. Start at
$$x^{(0)}=(10,5+\sqrt{17},-4,17-\sqrt{17},16,16,20)/8=X_0(1/4).$$
Write $X_r(s)=b_r+s w_r$ for $0\le s\le1/4$. The last column gives signs of $x_i-x_{i+1}$ at positive $s$.

| $r$ | $b_r$ | $w_r$ | signs |
|---|---|---|---|
|0|$(1,1,0,2,2,2,2)$|$(1,h,-2,-1-h,0,0,2)$|`++--0-+`|
|1|$(0,3,2,2,1,1,1)$|$(-1-h,1,0,0,1,h,-1)$|`-+0++++`|
|2|$(2,2,1,2,0,0,3)$|$(0,2,h,-2,-2h,0,h)$|`-+-+--+`|

At $s=0$ the same signs hold weakly, and substitution at $1/4$ gives the displayed signs. Affinity of each difference certifies the whole segment.
Using $A_i=v_i+x_{i+2}-v_{i+2}$ on these branches gives $AX_0=X_1$, $AX_1=X_2$, $AX_2(s)=X_0(hs)$.
Thus $R^{-t}T^t x^{(0)}=b_r+h^n w_r/4$ for $t=3n+r$, $0\le r<3$.
Every residual is nonzero and contracts by $h$ per three steps. The limiting orbit $T^t b_0$ returns after 21 steps.
The minima at $3n$ are $-h^n/2$, infinitely many distinct values. No exact lock is possible.
The three-step return error in sup norm is $(1-h)h^n\|w_r\|_\infty/4$, eventually below every positive tolerance.
Specifically, $0<\|T^{129}x^{(0)}-R^3T^{126}x^{(0)}\|_\infty=(1-h)h^{42}/2<10^{-11}$, a false lock at the pilot threshold.
Binary64 inputs are dyadic and rounded iteration may further change branches. Tolerance hits cannot certify exact equality.

## 3. Arithmetic boundary and recurrent geometry

**Finite-state theorem.** Clear denominators and subtract the initial minimum to get nonnegative integers of sum $M$.
The floor never decreases by Theorem 1. At most $\binom{M+d-1}{d-1}$ weak compositions occur, so iteration to the first repeat always terminates.
This covers all rational and integer inputs and all real translates and positive rescalings thereof. It proves eventual periodicity.
On the resulting cycle of period $p$, test $T^{k\bmod p}y=R^s y$ for each proposed pair, including all shifts allowed by spatial symmetry.
Testing $\lceil d/3\rceil\le k\le\lfloor d/2\rfloor$, $s=k,-2k$ decides the pilot claim per input.
There is also a finite description for fixed $d,k,s$ over the reals. For each of the $2^{dk}$ choices of weak signs for
$x_i-x_{i+1}$ at the first $k$ times, start with $P_0=I$ and compose the corresponding linear branches $P_{t+1}=T_{\sigma_t}P_t$.
Impose those signs on $P_t y$ and $(P_k-R^s)y=0$. The union of these cones is exactly the return locus by induction, since branches agree at ties.
For minimal return up to rotation exclude all earlier positive times with any shift. Feasibility reduces to finitely many rational linear systems.
The universal band and convergence of every real trajectory to a periodic orbit remain unresolved here.
All real orbits are bounded by mass and floor, so every $L_j$ converges and is constant on the set of subsequential limits.

**Siphon.** Write $e=\epsilon$. Let $0<e\le a$, $b\ge a+2e$, $P\ge2b$, $Q\ge b$, $H\ge a+b$, and $X(P,Q)=(a,P,b,Q,e,0,H)$.
Substitution gives
$$AX=(b,P-b+e,0,Q-e,a+e,a,H-a+b),$$
$$A^2X=(0,P-b+a+2e,a,Q-2e,b+e,b,H-a),$$
$$A^3X=X(P+\delta,Q-\delta),\quad \delta=\min(3e,Q-b).$$
Indeed the deciding comparison is $Q-2e$ versus $b+e$. The inequalities persist, and $A^3$ fixes the state once $Q=b$.
Until then coordinate 1 increases after three steps in every phase. A periodic point eventually fixed by $A^3$ is already fixed by it.
Thus the exact transient is $3\lceil(Q-b)/(3e)\rceil$, of order $1/e$ for fixed positive gap, e.g. $(a,b,P,Q,H)=(1,2,4,3,5)$.

For the rescued dyadic numerators, nine $A$ steps and subtraction of the floor give $Q-b=31816844874962519$ and $e=17314041961077$ in numerator units.
The exact transient is $9+3\cdot613=1848$, independently confirmed by first repetition. This specific run genuinely locks.

**Mixed blocks.** Concatenate $k$ cyclic blocks $(a_r,H_r)$ or $(a_r,a_r,H_r)$, $0<a_r<1$, $H_r>3$.
Direct substitution gives $a'_r=a_{r+1}$ and $H'_r=H_r+\mathbf1_{\ell_{r+1}=2}(a_{r+2}-a_{r+1})$ for block lengths $\ell$.
In time the changes telescope, keeping highs above 2 and restoring them after $k$ steps. Thus $A^k x=x$ and $2k\le d\le3k$.
Start instead with highs above 4 and triples $(a_r,c_r,H_r)$, $0<a_r<c_r<1$. One step duplicates $a_{r+1}$ on triples
and changes highs by less than 1. Under $T$ this open set enters a rotated stratum with one independent equality per triple.
Nevertheless $A$ exchanges $(0,1,3,2,4)$ and $(2,2,1,0,5)$, so a recurrent phase can have all entries distinct and $U_1$ can vary on a cycle.
Even rings admit entirely tie-free orbits. For pairs $(M+c_r,c_r)$ with $M>\max c-\min c$, $v$ alternates $M,0$, hence $F x=x$.

## Prior art and Phase 2

N0 for finite-state counting. N1 for the functionals themselves, already integrals of tropical periodic Toda on even rings in [Takagi, Lemma 5](https://arxiv.org/pdf/1401.3395#page=7).
Here they can increase strictly. [Box-ball systems, tropical Yang–Baxter maps and Hirota–Miwa](https://arxiv.org/pdf/1109.5349)
use carriers, combinatorial R or tau functions. [Ultradiscrete KdV](https://www.jstage.jst.go.jp/article/jsiaml/16/0/16_93/_pdf/-char/en) uses accumulated transport.
[Max/min-plus particle flows](https://arxiv.org/abs/1303.4045) share local conservative operations.
[Comparator networks](https://arxiv.org/pdf/1701.00635) preserve multisets, whereas $T(1,0,1,1)=(0,2,1,0)$.
The open basin above gives a direct obstruction to invertible conjugacy with reversible dynamics when a triple occurs.
Indeed one can vary its second low and compensate the preceding high, leaving the image unchanged.
**Provisional N2** for this rule's Lyapunov inequality and exact contracting orbit together. No exact match surfaced in the targeted search.
This establishes neither priority nor exclusion of transformations. A standalone Foundation-0/math0 candidate merits review.
Lean 4 targets are the independent-set move, finite simplex argument, three affine branches over the reals using $h^2+3h=2$, and induction.
No Lean build or R4 acceptance is claimed.

## Exact verification

The standalone verifier uses integers, Fraction and ordered pairs for the quadratic field. It checks the segment endpoints exactly.
The grid and block checks are finite regressions. SHA-256 digests and complete standard output follow.

```text
34ee520c9ff4384b7bb32f7223cea16a135266d6584b0bf5ab4a292adf25c407  miracle_1.py
013165a73e24e6e09036f4f4eccd7a2dff63289eec26baf33a800b9ef049f7fc  verify_miracle1_theorem.py
$ python3 -I -B verify_miracle1_theorem.py
PASS Q(sqrt(17)) 6 branch endpoints and 300 steps
PASS strict L and two-way U witnesses where applicable d=3..14
PASS signed ternary grid d=2..8, 9837 states, Lyapunov and cycle band
PASS siphon and dyadic replay 9 + 3*613 = 1848
PASS 126 block patterns and tie-free recurrence
```
