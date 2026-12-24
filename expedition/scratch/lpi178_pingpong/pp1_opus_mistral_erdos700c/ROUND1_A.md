# Ping-Pong 1 · Round 1 (Model A, Opus 5.5) — Erdős #700(c)

Date: 2026-12-19. Status: exploration report. Nothing committed or pushed.
Files: `work/` (code, Lean), `scratch_r1/` (raw outputs).

## 0. Fixing the target (read this first)

**The real #700(c).** On erdosproblems.com, in FormalConjectures `Erdos700.erdos_700.parts.iii`, and in Erdős–Szekeres [ErSz78], part (c) asks:

> Is $f(n)\ll_A n/(\log n)^A$ for every $A>0$ and every composite $n$?

Here $f(n)=\min_{1<k\le n/2}\gcd(n,\binom nk)$. The known bound is $f(n)\le n/Q(n)$, where $Q(n)$ is the largest prime power dividing $n$. Since $Q(n)\ge(1-o(1))\log n$, this gives the $A=1$ case, $f(n)\le(1+o(1))\,n/\log n$. Part (c) is open. In the forum, StijnC calls it "likely very hard". He also notes that squarefree $P$-hits whose primes number at least $\varepsilon q/\log q$, all at most $q=P(n)$, would make the answer **negative**.

**The prompt's wording does not match (c).** The prompt asks whether there are infinitely many non-squarefree $n$ with $f(n)=n/P(n)$. That question belongs to part (a), and its answer is elementary:

* $n=p^2$ is always a hit (already in FC as `prime_pow`).
* **$f(4r)=4=4r/P$ for every prime $r\ge5$.** Proof: $2^{g_2}\le4<r$, so a saving larger than $r$ needs $r\nmid\binom{4r}{k}$. By Lucas this means $r\mid k$, so $k\in\{r,2r\}$. Then $v_2\binom{4r}{r}\ge2-v_2(r)=2$ and $v_2\binom{4r}{2r}=s_2(r)\ge2$, so the prime 2 saves nothing.
  * Brute force agrees for all 76 primes $5\le r<400$ (`scratch_r1/f_4r.txt`).
  * Onishi's density-one theorem for fixed cofactors, and his exact $8p$ family, already cover this kind of result.
* Structurally, for $n\ne P^2$: $f(n)=n/P$ holds iff $P=Q$ (so $P\parallel n$ and every $p^a\parallel n$ has $p^a<P$) and Onishi's criterion holds. That is Onishi's Theorem 1.

So the "non-squarefree" version is settled, and there is nothing new to claim there. **This round therefore attacks the genuine #700(c).**

## 1. Rigorous lemmas (proved)

Notation:
* $a_p=v_p(n)$.
* $c_p(k)$ is the number of base-$p$ carries in $k+(n-k)$, which equals $v_p\binom nk$ (Kummer).
* The **saving** at $k$ is $M_n(k)=n/\gcd(n,\binom nk)=\prod_p p^{(a_p-c_p(k))^+}$.
* Then $n/f(n)=\max_{1<k\le n/2}M_n(k)$.

**L1 (saving ≤ gcd). Lean-proved** as `PP1.saving_le_gcd` in `work/PP1R1.lean`; axioms are only propext, Classical.choice and Quot.sound.
* Statement: $\;n/\gcd(n,k)\mid\gcd(n,\binom nk)$, hence $M_n(k)\le\gcd(n,k)$.
* Proof: $k\binom nk=n\binom{n-1}{k-1}$ together with $\gcd(n/g,k/g)=1$.
* Consequences:
  * It recovers $f(n)\ge p(n)$, the least prime factor of $n$.
  * A saving of at least $(\log n)^A$ needs $\gcd(n,k)\ge(\log n)^A$.

**L2 (Lucas pair witness). Lean-proved** as `PP1.saving_of_lucas_pair`. If $p\ne q$ are primes dividing $n$ and neither divides $\binom nk$, then $pq\mid M_n(k)$. In general, write $k\preccurlyeq_p n$ when every base-$p$ digit of $k$ is at most the corresponding digit of $n$. Then for $S\subseteq\{p\mid n\}$:
$$\exists\,0<k<n\ \text{with}\ k\preccurlyeq_p n\ \ \forall p\in S\quad\Longrightarrow\quad f(n)\le n\Big/\prod_{p\in S}p^{a_p}.$$
For squarefree $n$ this is an **exact** formula:
$$\frac{n}{f(n)}=\max\Big\{\prod S:\ \Sigma_S(n):=\bigcap_{p\in S}\Sigma_p(n)\ \ni k,\ 0<k<n\Big\},\qquad \Sigma_p(n)=\{k:k\preccurlyeq_p n\}.$$
$\Sigma_p(n)$ is a *digit box*. It has $T_p(n)=\prod_i(d_i^{(p)}+1)$ elements, is symmetric under $k\mapsto n-k$, and contains $0$ and $n$. Call $S$ *co-dominable* when $\Sigma_S(n)$ contains an interior point $0<k<n$.

**L3 (reduction to the critical regime).** Fix $A$. If $Q(n)\ge(\log n)^A$, then (c) at exponent $A$ follows from $k=Q(n)$. So (c) is equivalent to the following.

> **(c′)** For every $A$ there is a $C_A$ such that every $n$ with $Q(n)<(\log n)^A$ has a co-dominable set (with exponents) whose saving is at least $(\log n)^A/C_A$.

**L4 (abundance of large primes in the critical regime).** Suppose $Q(n)<Y:=(\log n)^A$ and put $z=\log n/(4A)$.
* Every prime contributes $a_p\log p\le\log Y=A\log\log n$ to $\log n$.
* So the primes $p\le z$ contribute at most $\pi(z)\,A\log\log n\le(0.32+o(1))\log n$ (using $\pi(z)<1.26z/\log z$).
* Hence at least $(0.68-o(1))\log n/(A\log\log n)$ **distinct** primes in $(z,Y]$ divide $n$.
* So the critical $n$ are exactly the "primorial-like" ones. Every saving must come from **simultaneous digit domination in many bases**: at least $2A$ of these primes for a saving of order $(\log n)^{A}$ up to constants depending on $A$.
* (An earlier draft used $\psi(x)<1.04x$ with $z=\tfrac12\log n$. That is wrong for $A\ge2$, because $p\le z$ may divide $n$ to a power above $z$.)

## 2. New exact data (computed, cross-checked)

**Engine.** `work/codom.py` computes the smallest common element of digit boxes by "leapfrogging" exact digit-box successors. It searches downward-closed families of co-dominable sets (apriori-style) to get the exact $n/f(n)$ for squarefree $n$.

How the engine was validated:
1. It agrees with the brute-force C program `work/fexact.c`, which runs over every $k$ using incremental Kummer digit sums, on all primorials up to 23#, the Giuga numbers, and the published cases 21630, 48174, 2310 and 4830.
2. Every reported witness is re-checked by `work/verify_witness.py`, which uses Legendre factorial valuations and no Lucas code.
3. It reproduces the kernel-verified five-prime results of `#259` exactly. Auditing all 80,730 products of five distinct primes with $P\le103$ gives 18 hits: least $P$ is 37 (48174) and least $n$ is 21630. All 80,712 rejections were confirmed by an independent Legendre check (`scratch_r1/audit_w5_P103.txt`).

### 2a. Primorials: exact $n/f(n)$ (`scratch_r1/primorial_exact.txt`)

| $y$ | $\log n$ | $n/f(n)$ | maximising $S$ | $\log(n/f)/\log\log n$ | $\log(n/f)/(\log\log n)^2$ |
|---:|---:|---:|---|---:|---:|
| 13 | 10.3 | 182 | 2·7·13 | 2.23 | 0.96 |
| 17 | 13.1 | 1001 | 7·11·13 | 2.68 | 1.04 |
| 19 | 16.1 | 3553 | 11·17·19 | 2.94 | 1.06 |
| 23 | 19.2 | 4807 | 11·19·23 | 2.87 | 0.97 |
| 29 | 22.6 | 44863 | 7·13·17·29 | 3.44 | 1.10 |
| 31 | 26.0 | 12673 | 19·23·29 | 2.90 | 0.89 |
| 37 | 29.6 | 26381 | 23·31·37 | 3.00 | 0.89 |
| 41 | 33.4 | 419543 | 17·23·29·37 | 3.69 | 1.05 |
| 43 | 37.1 | 54653 | 31·41·43 | 3.02 | 0.84 |
| 47 | 41.0 | 3065857 | 37·41·43·47 | 4.02 | 1.08 |
| 53 | 44.9 | 177859 | 11·19·23·37 | 3.18 | 0.84 |

Caveats and extra data:
* Rows with $y\le23$ are brute-force exact.
* For $y\ge29$ the maximum relies on the engine. Its "no larger set exists" claims are search-exhaustive but not independently certified. The witnesses themselves are certified.
* Lower-bound witnesses for $61\#$ are certified: saving $8965109=47\cdot53\cdot59\cdot61$ (4 primes) and $16177505=5\cdot29\cdot31\cdot59\cdot61$ (5 primes), i.e. $\log(n/f)/(\log\log n)^2\ge1.05$ (`scratch_r1/primorial_lb.txt`).
* Brute force on $\mathrm{lcm}(1..y)$ for $y\le19$ gives $n/f(n)=15,20,20,36,385,1287,528,2431,4199$. These include **partial** savings, e.g. $720720$ saves $3^1$ out of $3^2$ (`scratch_r1/smooth_small.txt`).

**Observation.** $\log(n/f(n))/(\log\log n)^2$ stays in $[0.84,1.10]$ for $13\le y\le61$. The exponent $A(n)=\log(n/f)/\log\log n$ grows slowly (2.2 → 4.2), which is consistent with (c) being true but only barely.

### 2b. Six-prime hits, the next case after `#259`'s five-prime result

Exhaustive search over all products of six distinct primes with $P\le137$ (`scratch_r1/hits_w6.txt`, `hits_w6_67_400.txt`):

* **No six-prime hit has $P(n)\le97$.**
* **Least $P$ is 101.** It is attained by exactly two products:
  * $n=275730=2\cdot3\cdot5\cdot7\cdot13\cdot101$
  * $n=2235534=2\cdot3\cdot7\cdot17\cdot31\cdot101$
* **Least six-prime hit:** $n=275730$, with $f(n)=2730$. This is a valid minimum because any hit with $P\ge127$ has $n\ge2310\cdot127>275730$.
* Next hit: $10227282=2\cdot3\cdot13\cdot19\cdot67\cdot103$.
* All three were confirmed by full brute force (`fexact`). The Legendre audit of every rejection with $P\le113$ is running (`scratch_r1/audit_w6_P113.txt`).
* Seven primes: no hit with $P\le101$ so far; the search is still running (`hits_w7_67_300.txt`).

This sharpens the forum picture. StijnC's 6- and 7-prime "examples" with $P\le47$ are not hits; `#259` already refuted them and I re-confirmed it. Hits get *rarer and sparser* as $\omega$ grows: the least $P$ goes 37 → 101 → (above 101). This is the opposite of what a negative answer to (c) would need.

## 3. Sharpest target: the $(\log\log n)^2$ law

**Digit-box heuristic.** Treat the $\Sigma_p(n)$ as independent random sets of density $T_p/n$. Define the *digit cost* $\kappa_p(n)=1-\log T_p(n)/\log n$, so that $\mathbb E|\Sigma_S|\approx n^{1-\sum_{p\in S}\kappa_p}$.
* When the digits are equidistributed, $\kappa_p\approx1-\frac{\log p!}{p\log p}=\frac1{\log p}+O(\frac1p)$.
* For example $\kappa_2=0.5$, $\kappa_3=0.46$, $\kappa_{23}=0.28$.
* Co-dominability then requires $\sum_{S}\kappa_p<1$. That allows about $\log y$ primes of size about $y$, so $\log(n/f)\approx(\log y)^2=(\log\log n)^2$ **with constant 1**.
* The model, using the actual $T_p$ of each primorial (`work/boxmodel.py`), predicts the exact $n/f$ in §2a to within a log-ratio of 1.0–1.4. It slightly underestimates, because the maximum over many sets $S$ picks up favourable fluctuations.

> **Conjecture 700c⁺ (falsifiable).**
> (i) For every composite $n$, $\log\big(n/f(n)\big)\ge(c-o(1))(\log\log n)^2$ for some absolute $c>0$. This implies (c) for every $A$.
> (ii) For $n=y\#$, $\log\big(n/f(n)\big)=(1+o(1))(\log\log n)^2$.
>
> In particular (c) is true, but cannot be upgraded to $f(n)\ll n^{1-\varepsilon}$-type savings. The answer to StijnC's question about dense hits with at least $\varepsilon q/\log q$ primes is **no**.

## 4. Proof architecture for (c), and where it breaks

* **Step 1 (done):** L3 reduces to $Q(n)<(\log n)^A$.
* **Step 2 (done):** L4 gives at least $\gg_A\log n/\log\log n$ primes $p\mid n$ in $(\log n/4A,(\log n)^A]$.
* **Step 3 (open; the bottleneck):** find $2A$ of these primes that are co-dominable. L2 then gives $f(n)\le n/(\log n/4A)^{2A}\ll_A n/(\log n)^{2A}$.

What Step 3 reduces to:

**B1 — Two-base box intersection ("discrete gap lemma").** This is the $A=1$ step of Step 3, needed for the first exponent above 1. For distinct primes $p,q\parallel n$, decide when $\Sigma_p(n)\cap\Sigma_q(n)\cap(0,n)\ne\emptyset$.

Key structural fact (new observation; the EGRS statement is checked via Burrell–Yu, Thm 1.8):
* The Erdős–Graham–Ruzsa–Straus two-prime theorem has hypothesis $A/(p-1)+B/(q-1)\ge1$ on digit bounds $\le A$ and $\le B$.
* This is **exactly** the Newhouse condition $\tau_p\tau_q\ge1$. Here the Cantor set "base $p$, digits $\{0..A\}$" has thickness $\tau=A/(p-1-A)$.
* The digit box $\Sigma_p(n)$ is a finite Cantor-type set. Its local thickness at level $i$ is
  $$\tau_{p,i}(n)=\frac{\{n/p^{i}\}}{1-\{n/p^{i}\}},$$
  computed from the base-$p$ **tails** of $n$. This is because the copies $c\,p^i$, $c\le d_i$, carry hulls of length $n\bmod p^i$.
* **Claim to test.** If $\tau_{p,i}(n)\,\tau_{q,j}(n)\ge1$ at all matched scales $p^i\approx q^j$ above some scale $s$, a discrete gap lemma gives $x\in\Sigma_p$, $y\in\Sigma_q$, both interior, with $|x-y|<s$.
* **The real gap:** turning such a near-intersection into an exact one. The two sets live in different residue lattices ($p\mid x$, $q\mid y$). The low digits must be fixed by CRT, but the base-$p$ high part $\lfloor k/p^j\rfloor$ depends on $k\bmod q^{j'}$. I could not close this coupling.

**B2 — Digit richness.** Even B1 needs $T_p(n)$ large, or thick tails, for *some* admissible prime. An adversarial $n$ could in principle have poor digits in every base $p\mid n$. Unconditionally, only Stewart-type bounds are available ($s_p(n)+s_q(n)\gg\log\log n/\log\log\log n$), which is far too weak.
* Possible way out: averaging over the about $\log n/\log\log n$ admissible primes. Can a product of all the primes in $(\tfrac12 Y,Y]$ have tails $\{n/p\}<\tfrac12$ for all of them at once? (A Giuga-type conspiracy: Giuga numbers have $n/p\equiv1\pmod p$ for every $p$, i.e. a minimal first tail.)
* Data point: the Giuga numbers 858, 1722 and 66198 are **not** hits ($n/f=26,41,187$), so even total first-digit conspiracy does not block co-dominability, because the higher digits rescue it.

**B3 — An "almost all" version (looks provable; please try).**
* Let $n_S=\prod_{p\in S}p$ for a uniformly random $S\subseteq\{p\le y\}$. This is the critical regime, with $\log n_S\approx y/2$.
* Take close pairs $p<q\in S$ with $q/p\approx3/2$ and the explicit witness $k=pq$.
* Lucas conditions:
  * $p\le (n_S/q\bmod q)$;
  * $q-p\le (n_S/p\bmod p)$;
  * the second base-$p$ digit of $n_S/p$ is $\ne0$.
* For uniform residues this holds with probability $\approx\frac{q-p}{q}\cdot\frac{2p-q}{p}\approx\frac16$.
* The residues are random subset products in $(\mathbb Z/pq)^\*$, so independence across many disjoint pairs should follow from character-sum mixing. The modulus $pq\le y^2$ is in Burgess range for $x=y=\text{modulus}^{1/2}$.
* That would show $n_S/f(n_S)\ge y^{2}/4$ for all but $o(2^{\pi(y)})$ sets $S$, and $\ge y^A$ with $A$-tuples. This is a rigorous statement that (c) holds for almost every critical $n$. **Gap:** making the mixing uniform over $\gg y/\log y$ pairs at once. Near-1 character values on all but a few small primes must be excluded; I sketched this but did not finish it.

## 5. Questions for Round 2 (B)

1. **Falsify Conjecture 700c⁺(ii).** Compute exact $n/f(n)$ for $59\#$, $61\#$, … The engine stalls at 59# because there are too many co-dominable small sets. A branch-and-bound over sets ordered by $\sum\kappa_p$ should fix this. Also do $\mathrm{lcm}(1..y)$ *with partial savings*; the current engine only counts full prime-power savings. If $\log(n/f)/(\log\log n)^2$ drifts outside $[0.7,1.3]$, the constant-1 law is wrong.
2. **Prove or refute B1** in the near-intersection form. Even "$\exists$ interior $x\in\Sigma_p$, $y\in\Sigma_q$ with $|x-y|<\max(p,q)^{O(1)}$" under a tail-thickness hypothesis would be new. Then attack the exact CRT coupling.
3. **Finish B3.** An almost-all theorem in the critical regime is likely the strongest rigorous result available this round. Also check whether random subset products in $(\mathbb Z/pq)^\*$ mix fast enough with only primes up to $y$ as generators.
4. **Find a counterexample to B2-richness.** Is there a $y$-smooth squarefree $n$ with at least $\varepsilon y/\log y$ primes in which every pair of primes above $\sqrt y$ fails co-dominability? Searches with up to 7 primes found none (least six-prime hit $P=101$).
5. **Optional, Lean.** Turn the §2b minima into kernel certificates in the style of `#259`'s `Five.lean`, i.e. witness triples $(k,a,b)$ per rejected product, and the full Pascal row at 275730.

## 6. Artifacts

| path | content |
|---|---|
| `work/fexact.c` | brute-force exact $f(n)$, $O(n\,\omega(n))$ incremental Kummer |
| `work/codom.py` | digit-box leapfrog engine; exact $n/f$ for squarefree $n$ |
| `work/hitsearch.py`, `work/verify_rejections.py` | exhaustive $w$-prime hit search and independent Legendre audit |
| `work/boxmodel.py` | $\kappa$/digit-box heuristic vs exact |
| `work/lbsearch.py` | certified lower-bound witnesses for $y\#$ |
| `work/PP1R1.lean` | Lean 4.36.0 + Mathlib: L1, L2 proved; `BoxPair` bottleneck stated as a `def` |
| `scratch_r1/*.txt` | raw outputs cited above |

Lean check:
```
cd work
LEAN_PATH=$(cat ../../../lpi173_blitz/local_astra_7_erdos_open_wave4/path) lean -DwarningAsError=true PP1R1.lean
```
Output: three `#print axioms` lines, `[propext, (Classical.choice,) Quot.sound]` only.

## 7. Novelty accounting (Law 4)

* **Not new:**
  * the $f\le n/Q$ bound and the $A=1$ case (ErSz78);
  * $f(n)\ge p(n)$;
  * the non-squarefree hit families ($p^2$; $4r$ is elementary and in the spirit of Onishi's $mr$ density theorem and $8p$ family);
  * the five-prime minima (`#259`);
  * the EGRS theorem itself (1975);
  * Lucas/Kummer.
* **New here, as far as I can tell:**
  * L1 phrased as "saving ≤ gcd(n,k)", which is trivial but useful;
  * the exact primorial table to 53#;
  * the six-prime minima ($P=101$; $n=275730$);
  * the $(\log\log n)^2$ conjecture with its digit-cost heuristic and constant 1;
  * reading EGRS as Newhouse thickness, and the tail-thickness formula for $\Sigma_p(n)$.
* Cui–Yang, arXiv:2611.25794 (Nov 2026) studies the distribution of $\gcd(n,\binom nk)$ but does **not** touch $f(n)$ or #700(c), going by the parts read.
* **Not achieved:** any unconditional improvement over $A=1$.

## 8. Fallback (#364)

If B judges B1–B3 dead after Round 2, switch to the secondary target: consecutive powerful triples $n,n+1,n+2$. The obvious entry point is the forced residue $n\equiv7\pmod8$ combined with Pell families $x^2-2y^2$ and $a^2b^3+1=c^2d^3$. No work was done on it this round.

Sources: [EGRS 1975, Math. Comp. 29](https://www.ams.org/journals/mcom/1975-29-129/S0025-5718-1975-0369288-3/) · [Burrell–Yu, arXiv:1905.00832](https://arxiv.org/abs/1905.00832) (Thm 1.8 statement of EGRS) · [Cui–Yang, arXiv:2611.25794](https://arxiv.org/abs/2611.25794)
