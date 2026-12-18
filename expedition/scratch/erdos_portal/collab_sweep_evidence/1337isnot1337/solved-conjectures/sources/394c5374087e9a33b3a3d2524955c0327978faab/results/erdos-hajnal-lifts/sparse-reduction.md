# Purity is equivalent to the Erdős–Hajnal property for every graph

**Partial result toward [ProofAtlas rank 93](https://www.proofatlas.ai/open-problems/#problem-erdos-hajnal-conjecture).**
Fix any finite simple graph $H$. The following two assertions are equivalent.

1. **Erdős–Hajnal.** For some $c>0$, every nonempty $H$-free graph of
   order $n$ contains a clique or stable set of size at least $n^c$.
   Throughout, exclusion and copies are induced.
2. **Purity** in the sense of [Nguyen, Section 2](https://arxiv.org/abs/2610.24887v2).
   For some $s\ge 2$, every $0<\epsilon\le 1/2$ and every $H$-free
   graph of order $n>\epsilon^{-s}$ admit at least $1/\epsilon$ disjoint
   blocks of size at least $\epsilon^s n$. For each pair of blocks, either
   every vertex has fewer than an $\epsilon$ fraction of the opposite
   block as neighbors or every vertex has fewer than that fraction as
   nonneighbors. The choice can vary with the pair.

In particular, **any proof of purity for one graph gives the
Erdős–Hajnal property for that same graph**. This includes graphs
without leaves. We do not prove purity for every graph.

The necessary direction follows from the [polynomial Rödl theorem of
Bucić, Fox and Pham](https://doi.org/10.1112/blms.70493). The sufficient
direction uses a [relaxation of two-labeled lifts](free-lifts.md)
and induction through hereditary classes. It also suffices to bound
the *average* density of edges or nonedges on each pair in assertion 2.
We include that version in the proof.

## Sparse criterion

Say a class has the Erdős–Hajnal property if a single exponent works
throughout the class. A hereditary class is closed under taking induced
subgraphs. A homogeneous set here means a clique or a stable set. A graph
is $y$-sparse if its maximum degree is at most $y$ times its order, and
$y$-restricted if it or its complement is $y$-sparse. All blocks are
disjoint and nonempty. A pair of sets is pure if all or none of the
cross edges are present.

Let $H$ have order $h\ge 3$ and a vertex $v$ such that $F=H-v$
has the Erdős–Hajnal property. Let $\mathcal C$ consist of the
$H$-free graphs and their complements. This class is hereditary, closed
under complement, and proper since it excludes the disjoint union of
$H$ and its complement.
Suppose that for each sufficiently large integer $a$ there are constants
$d\ge 4$, $b\ge 1$, $c>0$ such that for all
sufficiently small $y>0$, every nonempty $y$-sparse $G\in\mathcal C$ of
order $n$ has at least one of the following outcomes.

1. A homogeneous set of size at least $`(y^d n)^c`$.
2. A $y^4$-restricted induced subgraph of order at least $y^d n$.
3. For some integer $k\ge 1/y$, at least $k$ blocks each of size at
   least $n/k^d$, all pairs complete, or all pairs anticomplete.
4. A pure pair $X,Y$ of sizes at least $y^d n$ and $(1-by)n$ respectively.
5. At least $y^{-a}$ blocks of size at least $y^d n$, each pair having
   either edge density or nonedge density at most $y^{8a}$.

**Theorem.** Then $\mathcal C$ has the Erdős–Hajnal property.

The constants and the threshold for $y$ may depend on $a$.
The fifth outcome allows an arbitrary pattern of dense pairs and
bounds only the **average** error density of each pair.

### Descent through classes

For a hereditary class $\mathcal D$ closed under complement, put

```math
L(\mathcal D)=\{Q:\text{some relaxed lift of }Q
                   \text{ belongs to }\mathcal D\}.
```

Start with $\mathcal C_0=\mathcal C$ and let $\mathcal C_{i+1}$
consist of $L(\mathcal C_i)$ and the complements of its members.
These classes are hereditary, by restricting a lift to the selected
indices with their two labels and the apex. They are nested, since the
$z$ labels induce the index graph. Each is closed under complement.

By the [relaxed lift theorem](free-lifts.md), take an index graph $Q_1$
built by substitution from $F$ that forces $H$ after finitely many
relaxed lifts. Do the same for the complement of $H$ using the
complement of $F$, obtaining $Q_2$. Let $N$ be the larger of the two
lengths. Every sequence of $N$ relaxed lifts starting from the disjoint
union $J_0$ of $Q_1,Q_2$ forces **both** $H$ and its complement. We may
restrict to the respective index sets separately. Both $Q_1,Q_2$ have
the Erdős–Hajnal property by substitution. Let $J$ be the disjoint union of $J_0$ and its complement. Both $J_0$ and $J$ have the property by substitution
into a stable pair, using [Alon, Pach and Solymosi](https://doi.org/10.1007/s004930100016).

We claim that $\mathcal C_{2N}$ excludes $J$. A member containing $J$
would yield a sequence of $2N$ steps ending in $\mathcal C$, each taking
a relaxed lift, possibly complementing its input beforehand. Write the
sequence as $T_0,\ldots,T_{2N}$ where $T_0$ contains $J$ and
$T_{j+1}$ is a relaxed lift of $T_j$ or of its complement. Record the
choice by $e_j=0$ or $e_j=1$ respectively. Set $s_{2N}=0$ and
$s_j=s_{j+1}+e_j$ modulo two. Replace $T_j$ by its complement when
$s_j=1$. Each step is now either an ordinary application of the relaxed
lift operation or the operation of complementing, taking a relaxed lift
and complementing back, according as $s_{j+1}$ is zero or one.

Both kinds preserve a copy of the input on the $z$ labels. Take the more
frequent kind and skip every step of the other kind by restricting to
those labels. At each retained step restrict to the previously retained
indices, keeping both labels and its apex. This gives at least $N$
consecutive relaxed lifts inside the terminal graph, after complementing
throughout if needed. In either orientation the starting graph
contains $J_0$, since both $J$ and its complement contain it. The
terminal graph would contain both $H$ and its complement, contrary
to membership in $\mathcal C$. Thus $\mathcal C_{2N}$ excludes $J$
and has the Erdős–Hajnal property.

We prove the property downwards from $\mathcal C_{2N}$. Suppose it holds
with exponent $\gamma>0$ on $\mathcal C_{i+1}$. We show that for
$\mathcal C_i$ we can dispense with outcome 5, allowing a larger
constant $d$ and replacing $b$ by $\max(b,4)$. This is the key step.

### Turning the fifth outcome into one of the first four

Choose an integer $a\ge 6$ large enough for the hypothesis and with
$a\gamma/2\ge 5$. Use the corresponding $d,b,c$, enlarging $d$ so
that $d\ge 4a$. Set $\epsilon=y^a$. Assume outcome 5 holds. If
$n\le y^{-d}$, a singleton gives outcome 2. Otherwise take
$\ell=\lceil 1/\epsilon\rceil$ blocks and let $w=\lceil y^d n\rceil$.
Inside each block choose a uniform $w$-subset independently. Call edges errors on sparse pairs and nonedges errors on dense pairs.
The expected sum of the new error densities is at most $\ell^2\epsilon^8\le 4\epsilon^6$.
Fix choices with sum no greater than this. In each part remove vertices
incident with more than $\epsilon^2 w$ errors to any other part. By summing their degrees at most $4\epsilon^4 w$ vertices
per part are removed. Keep exactly $W=\lceil w/2\rceil$ vertices
in each part, writing $B_i$ for the resulting blocks. Each pair now has
cross error degrees at most $2\epsilon^2 W$ in both directions. The whole union has size at most
$4y^{d-a}n\le yn$ for small $y$.

If some block has at most $yn$ outside vertices of degree strictly
between zero and $W/2$ into it, then at most another $2yn$ vertices
have degree at least $W/2$ into it, by $y$-sparsity of $G$.
Outside refers to vertices outside the whole union. Thus this block
is anticomplete to at least $(1-4y)n$ outside vertices. Its size
is at least $y^d n/2$, giving outcome 4 with the adjusted constants.

Otherwise double counting gives one outside vertex $v$ with these
intermediate degrees on more than $y\ell$ blocks. Choose just
$r=\lceil y^{-a/2}\rceil$ of them, possible for small $y$.
On these indices make $Q$ by declaring the sparse pairs to be its
edges. In each block choose a neighbor $b_i$ of $v$ in $G$. Then in
turn choose a nonneighbor $z_i$ of $v$ in $G$, avoiding errors with
previously chosen vertices in every other index block. There are
more than $W/2$ candidates and at most $4r\epsilon^2 W<W/2$
exclusions per block. In the complement of $G$ the chosen vertices
with $v$ induce a relaxed lift of $Q$. The only uncontrolled cross pairs are between
two $b$ labels, which are unrestricted in a relaxed lift.

Thus $Q\in\mathcal C_{i+1}$, and it has a homogeneous set of size
$t\ge r^\gamma$. On the union of its blocks the maximum degree in
$G$ for a clique of indices, or in the complement for a stable set,
is at most the following fraction of the order of the union.

```math
1/t+2\epsilon^2\le y^{a\gamma/2}+2y^{2a}\le y^4 .
```

This gives outcome 2. The first four outcomes therefore suffice on
$\mathcal C_i$, with $d+1$ in place of $d$ and the indicated change of
$b$. The argument in the next section proves the inductive step and
hence the theorem.

### Sparsification once the fifth outcome is removed

Suppose the first four outcomes hold for all sufficiently small $y$
with constants $d,b,c$ in a proper hereditary class closed under
complement. We give the details to keep track of all scale losses.
Increasing $d$ if necessary is harmless.

For small $y$ and any $y$-sparse graph of order $n$ in the class,
one of these holds for a fixed $D\ge d$.

- A homogeneous set has size at least $`(y^D n)^c`$.
- A $y^2$-restricted induced subgraph has order at least $y^D n$.
- For some $k\ge y^{-1/2}$ there are $k$ blocks of width at least
  $n/k^D$, all pairs complete or all pairs anticomplete.

In fact, repeatedly apply the first four outcomes at $2y$ to a
remainder of order at least $n/2$. The first three give these conclusions
directly since $(2y)^4\le y^2$ for small $y$, increasing $D$ to cover
the factor two in width. In the fourth record $X$ and continue inside
$Y$. This loses at most $2byn$ vertices per step. Thus unless done, one
can record $\lfloor 1/(4by)\rfloor$ blocks, each of size at least
$y^d n$, each complete or anticomplete to all later blocks. Taking the
more frequent kind gives $k\ge y^{-1/2}$ for sufficiently small $y$,
so $D=2d+2$ suffices.

Choose a fixed sufficiently small starting value $y_0$ and apply
[Rödl's theorem as stated in Nguyen, Theorem 2.4](https://arxiv.org/abs/2610.24887v2)
with a graph excluded from the class. In any member of order $n$,
this gives a $y_0$-restricted induced subgraph of order at least
$\delta n$ for fixed $\delta>0$. Fix $A\ge D$ large enough that
$y_0^A\le\delta$. Maintain a $y$-restricted induced subgraph of size
at least $y^A n$, complementing when needed. While $y>n^{-1/(4A)}$,
apply the preceding alternatives to it. A homogeneous set gives at
least $n^{c/2}$ vertices. A restricted subgraph allows replacement
of $y$ by $y^2$ since $A+D\le 2A$. The block outcome gives width at
least

```math
y^A n/k^D\ge n/k^{2A+D}.
```

For sufficiently large $n$ the starting value exceeds the stopping
threshold. If the iteration reaches the threshold, the final $y$ is
at least $n^{-1/(2A)}$, so the final graph has order at least $\sqrt n$.
The greedy bound on independence number in the sparse orientation
gives at least $n^{1/(4A)}/2$ vertices in a homogeneous set.

This proves that every sufficiently large member has a homogeneous
set of polynomial size or a complete or anticomplete family of $k\ge 2$
blocks of width $n/k^{2A+D}$. The conclusion follows by induction
using cographs, the graphs built from singletons by disjoint union and
complete join. Choose $\eta>0$ smaller than $1/(2A+D)$ and small enough
that the homogeneous-set alternatives give at least $n^\eta$ vertices,
including the finitely many smaller orders by using a pair when $n\ge2$.
Each block gives an induced cograph by induction and they combine to
one of order at least $k(n/k^{2A+D})^\eta\ge n^\eta$.
In every cograph the product of clique and independence numbers is at
least its order, by induction on unions and joins. Thus the exponent
$\eta/2$ works.

## Proof of the equivalence

We first make explicit the parameter conversion used here and for the
leaf corollary. For a graph $P$ of order $p\ge1$ with the Erdős–Hajnal
property, [Bucić, Fox and Pham, Theorem 4](https://arxiv.org/abs/2403.08303)
provide positive exponents $C,B$ such that at most $t^B n^p$ induced
copies force a set of size $M\ge t^C n$ and edge or nonedge density at
most $t$, for $0<t\le1/2$. Use $t=x^3$ with $0<x\le 1/2$.
In the sparse orientation delete vertices of degree greater than $2tM$
within this set. The degree sum is at most $tM^2$, so the remaining
order $m$ is at least $M/2$ and the maximum degree is at most
$2tM\le4tm\le xm$. Thus for $D\ge\max(1,3C+1,3B)$ we have an
$x$-restricted set of size at least $x^D n$ or more than
$(x^D n)^p$ labeled induced copies. Counting labeled copies only
increases a count taken over vertex sets. In a $P$-free graph the
first alternative always holds.

Suppose first that $H$ has the Erdős–Hajnal property. By
[Bucić, Fox and Pham](https://doi.org/10.1112/blms.70493), every
$H$-free graph of order $n$ has an $\epsilon^4$-restricted set of
size $m\ge\epsilon^{4D}n$ for some fixed $D\ge1$. Take $s=4D+6$
and $n>\epsilon^{-s}$. Within this set take $\lceil 1/\epsilon\rceil$
disjoint parts of size $\lceil\epsilon^2 m\rceil$. They fit since

```math
(1/\epsilon+1)(\epsilon^2+1/m)
\le (1/\epsilon+1)(\epsilon^2+\epsilon^6)\lt 1
```

for $\epsilon\le 1/2$. Their width exceeds $\epsilon^s n$ and
the relevant cross degrees are at most $\epsilon^4 m$, giving purity.

Conversely assume only the version of purity with average density
in place of individual cross degrees. This condition passes to every
induced subgraph $F$ of $H$, since every $F$-free graph is $H$-free.
It also passes to the complement by swapping the two density choices.

Induct on $h=|H|$. For $h\le 2$ the Erdős–Hajnal property is immediate.
For $h\ge 3$ choose any vertex $v$. The induction hypothesis gives the
Erdős–Hajnal property for $H-v$, so the sparse criterion applies once
we check the alternatives. For any sufficiently large integer $a$, use
the average-density condition at $\epsilon=y^{8a}$ in either orientation,
and take $d=8as$. If $n\le y^{-d}$, a singleton gives outcome 2.
Otherwise the condition gives outcome 5, even without sparsity of the
ambient graph. This proves the induction step.

## What this leaves open

The equivalence holds separately for each forbidden graph. For example,
requiring purity separately for each forest is equivalent to requiring
the property separately for each forest. The constants may depend on the
individual forbidden graph. In the notation
of [Huang, Ju and Zhou, Lemma 1.12](https://arxiv.org/abs/2606.06258v3),
their original wonderfulness condition can be dropped for a graph with
a leaf whose deletion has the Erdős–Hajnal property. For clarity, the
short extra argument is given below.

Suppose $v$ is a leaf with neighbor $u$, $F=H-v$ has the Erdős–Hajnal
property and the class of complements of $H$-free graphs is generalized
nice as in [Huang, Zhou and Zhou, Definition 2.7](https://arxiv.org/abs/2611.01963v1).
For a sparse member of that class apply generalized niceness at $y^a$.
Its four outcomes give outcomes 5, 1, 3 and 2 of the criterion,
respectively, increasing $d$ as necessary.

For a $y$-sparse $H$-free graph $G$ we use the standard leaf argument.
By [Bucić, Fox and Pham](https://doi.org/10.1112/blms.70493), $F$ is
viral. Thus for some fixed $D\ge 1$, either there is a $y^4$-restricted
set of size at least $y^{4D}n$, or there are at least
$`(y^{4D}n)^{h-1}`$ labeled induced copies of $F$. In the latter case
fix the images of all vertices of $F$ except $u$ so at least
$y^{4D(h-1)}n$ choices remain for $u$, by averaging. Take $X$ to be
$\lceil y^{4D(h-1)}n\rceil$ such choices. Let $Y$ be the vertices
outside $X$, the fixed tuple and all neighborhoods of the fixed tuple.
For $n\ge y^{-4D(h-1)}$ this leaves at least $(1-(2h+2)y)n$ vertices.
An edge between $X$ and $Y$ would extend the copy to $H$, giving
outcome 4 by its absence. For smaller $n$ a singleton suffices for
outcome 2. This proves the corollary.

The general question still requires a proof of purity for every $H$,
a way to establish the sparse alternatives in general, or another
argument. No such conclusion is assumed here.
