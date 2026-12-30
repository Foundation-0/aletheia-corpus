# Math notes — binary single-deletion covering constant $B_D$

Notation: window length $n=k+1\ge 2$. A cyclic word $w$ of period $p$ covers
$\{0,1\}^{n-1}$ iff every $y$ is a one-deletion of some cyclic length-$n$
window. $M(n)$ = minimum such $p$; $B_D=\limsup_n n M(n)/2^n$.
$I_1(y)\subset\{0,1\}^n$ = insertion ball, $|I_1(y)|=n+1$ (Levenshtein).
$\mathrm{vt}(x)=\sum_{i=1}^n i x_i\bmod(n+1)$, $\mathrm{wt}(x)=\sum x_i$,
$r(x)$ = number of runs. All arithmetic below is exact (integers / fractions).

---

## L0. Counting lower bounds: exact finite $\tfrac12$ vs asymptotic $B_D\ge1$ (N0)

Deleting one position from $x\in\{0,1\}^n$ yields exactly $r(x)$ distinct
$(n-1)$-strings (positions in the same run give the same result), and
$r(x)\le n$. Two different bounds must be distinguished.

**(a) Exact finite bound (weak).** A period-$p$ word has $\le p$ distinct
windows, covering $\le pn$ targets counted with multiplicity, so
$pn\ge 2^{n-1}$, i.e. $M(n)\ge 2^{n-1}/n$. Hence for every $n$,
$$nM(n)/2^n\ \ge\ n\cdot 2^{n-1}/n\,/\,2^n\ =\ \tfrac12 .$$
This exact bound gives only $nM(n)/2^n\ge\tfrac12$; by itself it does **not**
imply $B_D\ge1$. (An earlier draft of this note incorrectly concluded
$\ge1$ from $pn\ge2^{n-1}$; that step dropped a factor of $2$.)

**(b) Asymptotic bound $B_D\ge1$ via typical run-counts.** The factor $2$
is recovered by observing that a window can cover only targets whose run
count is close to its own. Inserting one bit into $y$ never decreases the
run count and raises it by at most $2$, so whenever $y$ is a one-deletion of
$x$,
$$r(x)-2\ \le\ r(y)\ \le\ r(x).$$
For uniform random $y\in\{0,1\}^{n-1}$, $\mathbb E[r(y)]=n/2$ and
$\mathrm{Var}[r(y)]=O(n)$, so by Chebyshev, for any $c(n)\to\infty$,
$$T_{\mathrm{typ}}=\{y:\ |r(y)-n/2|\le c(n)\sqrt n\}\quad
\text{has}\quad |T_{\mathrm{typ}}|=(1-o(1))\,2^{\,n-1}.$$
A window $x$ that covers some $y\in T_{\mathrm{typ}}$ must satisfy
$r(x)\le r(y)+2\le n/2+c(n)\sqrt n+2$, and $x$ covers exactly $r(x)$ targets
in total, hence at most $n/2+O(\sqrt n)$ targets of $T_{\mathrm{typ}}$. To
cover all of $T_{\mathrm{typ}}$ therefore requires
$$p\ \ge\ \frac{(1-o(1))\,2^{\,n-1}}{n/2+O(\sqrt n)}
\ =\ (1-o(1))\,\frac{2^{n}}{n},$$
so $nM(n)/2^n\ge 1-o(1)$ and $B_D=\limsup_n nM(n)/2^n\ge 1$. $\square$

The gap between (a) and (b) is exactly the statement that high-run windows
($r(x)\approx n$) are inefficient for covering *typical* targets: they cover
many targets, but those targets are themselves atypical (very high run
count, hence rare).

## L1. Product cover lemma (N0 — reproduces the $B_D\le4$ coverage mechanism)

Let $n=a+L$, $A=\mathrm{VT}_0(a)$. Then $S=A\times\{0,1\}^L$ covers every
$y\in\{0,1\}^{n-1}$.

*Proof.* Write $y=y_L y_R$ with $|y_L|=a-1$, $|y_R|=L$. Since
$\mathrm{VT}_0(a)$ is a perfect single-deletion code (L3), there is a (unique)
$u\in A$ with $y_L\sqsubseteq u$ (one insertion into $y_L$). Then
$x=u\,y_R\in S$ and deleting the inserted bit (inside the left block) gives
$y_Ly_R=y$. $\square$

$|S|=|\mathrm{VT}_0(a)|\,2^L\sim 2^n/(a+1)$. With $a=\alpha n$ the coverage
density is $\sim 1/(\alpha n)$. **Threading** $S$ into one cyclic word is the
hard part: $S$ is far from Eulerian (balance defect $\approx 2|S|$, computed
exactly below), and repairing balance by shortest de Bruijn paths costs
$\Theta(\log n)$ per pair because $\mathrm{VT}$ words are syndrome-separated.
The staccDOTsol shifted-permutation threading achieves amortized $O(1)$ and
yields $B_D\le 1/(\alpha(1-\alpha))$, minimized at $\alpha=1/2$ giving $4$.
We do **not** reprove that threading here; we record the product *barrier*
$Q C\ge 1/(\alpha(1-\alpha))\ge4$ as prior art.

## L2. Runs-mod-3 balanced cover (N0)

Let $S=\{x\in\{0,1\}^n: r(x)\equiv0\pmod3\}$.

**(a) Balance.** At any vertex $v\in\{0,1\}^{n-1}$, the in-edges $bv$ have run
counts $\{r(v)+[b\ne v_1]\}_{b\in\{0,1\}}=\{r(v),r(v)+1\}$ as a multiset; the
out-edges $vb$ have $\{r(v)+[b\ne v_{n-1}]\}_b=\{r(v),r(v)+1\}$. Equal
multisets $\Rightarrow$ for every residue class $T$, in-degree $=$ out-degree.
So $S$ is balanced (Eulerian if connected). The same holds for $\mathrm{wt}$.

**(b) Coverage.** For $y$ with $\rho=r(y)$: inserting a bit equal to an end bit
keeps $r=\rho$; inserting the opposite bit at an end gives $\rho+1$; inserting
the opposite bit inside a run of length $\ge2$ gives $\rho+2$. If $y$ is not
alternating it has a run of length $\ge2$, so $I_1(y)$ realizes all three of
$\{\rho,\rho+1,\rho+2\}$, hence all residues mod $3$, hence meets $S$. The two
alternating $y$ have $r=n-1$ and only realize $\{n-1,n\}$; they are covered iff
$n\equiv0,1\pmod3$, and both miss $S$ iff $n\equiv2\pmod3$. (Verified
exhaustively, verifier B2.)

**(c) Exact size.** $\#\{x:r(x)=r\}=2\binom{n-1}{r-1}$, so with $j=r-1$,
$|S|=2\sum_{j\equiv2(3)}\binom{n-1}{j}=\frac{2^n+4\cos(\pi(n-5)/3)}{3}
=\frac{2^n+c_n}{3}$, where $c_n\in\{4,2,-2,-4\}$ is periodic mod $6$
($c_n=4,2,-2,-4,-2,2$ for $n\equiv5,0,1,2,3,4$). Thus $|S|/2^n\to1/3$.
Consequently this balanced cover has period $\sim2^n/3$ and
$n|S|/2^n\sim n/3\to\infty$: **it does not give a finite $B_D$.** $\square$

## L3. VT perfect non-cyclic cover (N0, classical anchor)

$|I_1(y)|=n+1$; each $y$ has exactly one supersequence in $\mathrm{VT}_0(n)$;
$|\mathrm{VT}_0(n)|\sim2^n/(n+1)$. So the *non-cyclic* single-deletion covering
number has constant $1$. The gap $1$ vs $4$ is entirely the cyclic threading
cost. (Verifier B3 checks perfection for $n=4..7$.)

---

## Obstruction lemmas (N0 — why the natural non-product angles fail)

### C1. Local-statistic congruence covers have density $\ge1/3$

Call $t:\{0,1\}^n\to\mathbb Z$ *local* if $t(I_1(y))$ lies in an interval of
length $\le2$ for every $y$. Both $\mathrm{wt}$ (image $\{w(y),w(y)+1\}$) and
$r$ (image $\subseteq\{r(y),r(y)+1,r(y)+2\}$) are local; verifier C1 certifies
the spans exhaustively.

**Claim.** If $S=\{x:t(x)\equiv0\pmod m\}$ covers all $y$ with $t$ local, then
$m\le3$.
*Proof.* For each $y$, $t(I_1(y))\subseteq\{a_y,a_y+1,a_y+2\}$ must contain a
multiple of $m$. For $m\ge4$ the interval $\{1,2,3\}$ contains no multiple of
$m$; since $a_y$ ranges over $\ge4$ consecutive values as $y$ varies (e.g.
$a_y=\mathrm{wt}(y)$ takes all of $0..n-1$), some $y$ has $a_y\equiv1\pmod m$
with $m\ge4$, giving an uncovered ball. Hence $m\le3$. $\square$

For local $t$, $t\bmod m$ equidistributes (binomial / run counts), so
$|S|/2^n\to1/m\ge1/3$. Any such cover therefore has $n|S|/2^n\ge n/3\to\infty$.
**This falsifies the "direct cyclic weight-congruence / run-length automaton /
parity-coupled local statistic" angle (Mission Idea I, II):** the statistics
that are balance-friendly (C2) are exactly the local ones, and locality forces
constant density, never $O(1/n)$.

### C2. Balance $\iff$ local multiset invariance

For $S_T=\{x:t(x)\in T\}$: in-count at $v$ is $|\{t(0v),t(1v)\}\cap T|$,
out-count is $|\{t(v0),t(v1)\}\cap T|$ (multisets). These agree for **all** $T$
iff the multisets $\{t(0v),t(1v)\}=\{t(v0),t(v1)\}$ for every $v$ (test
singletons). $\mathrm{wt}$ and $r$ satisfy this (both give $\{t(v),t(v)+1\}$);
$\mathrm{vt}$ does not: $\{\mathrm{vt}(0v),\mathrm{vt}(1v)\}=\{\tau,\tau+1\}$
but $\{\mathrm{vt}(v0),\mathrm{vt}(v1)\}=\{\tau-w,\tau-w-1\}$ with
$w=\mathrm{wt}(v)$, unequal for $w\notin\{0,n\}$. (Verifier C2.) So a
*single-syndrome* $\mathrm{VT}$-type set can never be made Eulerian by choosing
the residue set $T$; balance repair must add edges.

### C3. VT shift-syndrome formula and the $\log$-threading tax

For $x\in\{0,1\}^n$, shift left by $s$ and append $b\in\{0,1\}^s$:
$$\mathrm{vt}(x')\equiv \mathrm{vt}(x)
-\sum_{i=1}^{s} i x_i - s\Big(\mathrm{wt}(x)-\sum_{i=1}^s x_i\Big)
+\sum_{j=1}^{s}(n-s+j)b_j \pmod{n+1}.$$
(Verifier C3 checks this identity exhaustively for $n=5..7$, $s\le3$.)

**Claim (log-tax).** If $2^s<n+1$, some $x\in\mathrm{VT}_0(n)$ has **no**
$s$-shift successor in $\mathrm{VT}_0(n)$.
*Proof/certificate.* From $x$, the $s$-shift successors have syndromes
$\mathrm{vt}(x)-R(x)+\{\text{subset sums of }(n-s+1,\dots,n)\}$, a set of
$\le2^s$ residues. To land in $\mathrm{VT}_0$ need $0$ in that set, i.e. a
subset sum equal to a target $R(x)$ that varies with $x$. With $2^s<n+1$ the
reachable set cannot cover all residues, and an exhaustive check (verifier C3)
exhibits a stuck $\mathrm{VT}_0$ word for each $s<\lceil\log_2(n+1)\rceil$.
$\square$

**Consequence.** The strategy "thread $\mathrm{VT}_0(n)$ into a cycle using
bridges of length $\le s$" (Mission Angles 1A/1B) requires
$s\ge\lceil\log_2(n+1)\rceil$, hence period
$\ge |\mathrm{VT}_0(n)|\cdot\log_2 n = \Theta(2^n\log n/n)$, i.e.
$n p/2^n=\Theta(\log n)\to\infty$. This is the precise form of the
"$\Theta(\log n)$ times too big" observation: a *perfect* syndrome code cannot
be threaded at $O(1)$ amortized cost. (This is an obstruction to that specific
strategy, not a general lower bound on $M(n)$.)

---

## Honest status of the gap

- Proved here (N0): L0–L3, C1–C3, exact $M(2..7)=2,2,6,10,16,24$ and the
  bracket $35\le M(8)\le 44$ (lower bound exhaustive via `search/exact_mn_fc`,
  upper bound an explicitly verified cyclic witness; see report/verifier).
- Prior art (cited, not reproved): $1\le B_D\le8$ (Pham–Ta–Vu),
  $B_D\le4$ + product barrier (staccDOTsol).
- **Not achieved:** any certified $B_D\le c<4$. The obstruction lemmas show the
  proposed non-product angles (local-statistic congruences, direct VT
  threading, single-syndrome balanced sets) all fail for precise reasons. A
  sub-$4$ construction must evade C1–C3 simultaneously: it needs a cover that
  is (i) density $O(1/n)$, (ii) Eulerian/short-bridge threadable, and (iii)
  spread across every insertion ball — and no such object was found here.
  The gap $1\le B_D\le4$ remains **open**.