# Erdős Problem #1056: status, proofs, obstruction

**STATUS = PARTIAL_UNSOLVED.** The all-$k$ question is still open. Nothing below resolves it.

Delivered here:

1. A precise quantifier audit, with the exact reduction to fibres of $n!\bmod p$ (Lemma 1, proved). The easy direction is also formalized in Lean.
2. Reflection and an infinite family for $k=4$ (Lemma 2, Proposition 3). These are known results, re-proved here. The distinctness criterion is slightly more general than the published $q\equiv1\pmod 6$ condition.
3. **New, rigorous, and Lean-verified:** an *algebraic single-window obstruction* (Theorem E). From it follows a finiteness corollary (Corollary F): **for every bound $L$, only finitely many primes $p$ have three consecutive blocks, each of length $\le L$, each with product $\equiv1\pmod p$.** So no construction with bounded block lengths, or with polynomial identities in one anchor, can reach large $k$.
4. Independent reproduction of every known finite record up to $k=16$, with two zero-shared-code exact verifiers and 35 negative controls.

---

## 0. Exact statement (from `FULL_SOLVE_CANDIDATES_RANKED.json`, live 2026-12-18)

> Let $k\ge2$. Does there exist a prime $p$ and consecutive intervals $I_1,\dots,I_k$ such that $\prod_{n\in I_i} n\equiv1\pmod p$ for all $1\le i\le k$?

The question asks whether this holds **for every** $k\ge2$. Noll–Simmons ask the equivalent question: are there solutions of $q_1!\equiv\cdots\equiv q_k!\pmod p$, $q_1<\dots<q_k$, for arbitrarily large $k$?

**Reading of "consecutive".** The intervals $I_i$ are nonempty integer intervals and each one is adjacent to the next: $\max I_i+1=\min I_{i+1}$. The non-adjacent reading is trivial. For any prime $p\ge5$ and any $k$, the disjoint intervals $[2+jp,\,p-2+jp]$ for $j=0,\dots,k-1$ all have product $\equiv(p-2)!\equiv1$. So the adjacent reading is the intended one.

## 1. Reduction (Lemma 1)

Define $M(p)=\max_c\#\{0\le n\le p-1:\ n!\equiv c \pmod p\}$.

**Lemma 1.** For a prime $p$ and $k\ge1$, the following are equivalent:

- (i) There are $k$ adjacent nonempty integer intervals, each with product $\equiv1\pmod p$.
- (ii) There are integers $0\le a_0<a_1<\dots<a_k\le p-1$ with $a_0!\equiv a_1!\equiv\dots\equiv a_k!\pmod p$. These residues are automatically nonzero.
- (iii) $M(p)\ge k+1$.

*Proof.* (i)⇒(ii): No product is $\equiv0$, so no $I_i$ contains a multiple of $p$. The union $U=I_1\cup\dots\cup I_k$ is a run of consecutive integers that contains no multiple of $p$. It therefore lies inside $(mp,(m+1)p)$ for a single integer $m$, possibly negative; note $0$ is itself a multiple of $p$. Translating by $-mp$ changes no residue. So we may take $U\subseteq[1,p-1]$ and write $I_i=(a_{i-1},a_i]$ with $0\le a_0<\dots<a_k\le p-1$. Then $a_i!=a_{i-1}!\prod_{n\in I_i}n\equiv a_{i-1}!$. Each $a_i!$ is nonzero mod $p$ because $a_i<p$.

(ii)⇒(i): Set $I_i=(a_{i-1},a_i]$. Then $\prod_{I_i}n\cdot a_{i-1}!=a_i!\equiv a_{i-1}!\not\equiv0$; cancel $a_{i-1}!$.

(ii)⇔(iii) is immediate. ∎

So **#1056 has answer YES iff $\sup_p M(p)=\infty$.**

- Both directions of the block/factorial transfer are formalized: `block_prod_one_of_factorial_eq` and `factorial_eq_of_block_prod_one` in `lean/Erdos1056Obstruction.lean`.
- Convention caveat: OEIS A060427 seems to exclude the trivial one-element interval $\{1\}$ (its $a(2)=11$, not $5$). That changes $k$ by at most one, because inside one window only the interval $\{mp+1\}$ can be a singleton with product $1$. It is irrelevant to unboundedness.

## 2. Reflection and the known infinite families

**Lemma 2 (Wilson reflection).** For an odd prime $p$ and $0\le n\le p-1$: $n!\,(p-1-n)!\equiv(-1)^{n+1}\pmod p$.

*Proof.* We have $-1\equiv(p-1)!=n!\prod_{j=1}^{p-1-n}(p-j)\equiv n!(-1)^{p-1-n}(p-1-n)!$. Also $(-1)^{p-1-n}=(-1)^n$ because $p-1$ is even. ∎

**Corollary 2a.** For every prime $p\ge5$: $0!\equiv1!\equiv(p-2)!\equiv1$. So $M(p)\ge3$, i.e. $k=2$ holds for **every** $p\ge5$, using $\{1\},[2,p-2]$. The fact $(p-2)!\equiv1$ is Lean-verified as `factorial_pred_pred`.

**Proposition 3 ($k=4$ for infinitely many $p$).** Let $q\ge3$ be odd and let $p$ be a prime with $p\mid q!-1$ and $p\notin\{q+2,\,2q+1\}$. Then $0,1,q,p-1-q,p-2$ are five distinct indices in $[0,p-1]$, and all their factorials are $\equiv1\pmod p$. Hence $M(p)\ge5$, i.e. $k=4$.

*Proof.* We have $p>q$, since otherwise $p\mid q!$. Also $p\ne q+1$, because $q+1$ is even and greater than 2.

- By Lemma 2 with $n=q$ odd: $(p-1-q)!\equiv1/q!\equiv1$.
- Distinctness: $p-1-q=1\iff p=q+2$, and $p-1-q=q\iff p=2q+1$, both excluded. $p-1-q\ne p-2$ since $q\ne1$. $p-2\ne q$ since $p\ne q+2$. $p-2>1$ since $p\ge5$. $0<1<q$.

∎

**Infinitely many such $p$.** Take $q\equiv1\pmod6$ with $q\ge7$. Then $3$ divides both $q+2$ and $2q+1$, and both exceed $3$, so neither is prime. Every prime factor $p$ of $q!-1$ is therefore admissible, and $p>q\to\infty$.

Credit: this is the tetrad construction of Hernández Santiago and octavioalberto (forum, 2026-06-03, Lean repo `octavioalberto/tetrads`), in the style of Hardy–Subbarao. Our criterion $p\notin\{q+2,2q+1\}$ is the exact distinctness condition. Makowski's $p=17$ example is the instance $(q,p)=(5,17)$, equivalently $(11,17)$.

## 3. New: algebraic single-window obstruction

**Theorem E (Lean-verified, `no_three_unit_blocks`).** Let $z\in\mathbb C$ and let $c_0<c_1<c_2<c_3$ be integers. Then the three equalities
$$\prod_{c_0<c\le c_1}(z+c)=\prod_{c_1<c\le c_2}(z+c)=\prod_{c_2<c\le c_3}(z+c)=1$$
cannot all hold.

*Proof.* If every factor of a block had $|z+c|>1$, the block product would have modulus $>1$. So each block contains some $d_t$ with $|z+c|\le1$ at $c=d_t$, giving $d_1<d_2<d_3$.

Now $|\operatorname{Re}z+d_t|\le1$ for each $t$, so $d_3-d_1\le2$. But $d_3-d_1\ge2$, so $d_3-d_1=2$, $d_2=d_1+1$, $\operatorname{Re}z+d_1=-1$ and $\operatorname{Re}z+d_3=1$.

Then $1\ge|z+d_3|^2=1+(\operatorname{Im}z)^2$ forces $\operatorname{Im}z=0$. Hence $z+d_2=0$, so the middle product is $0\ne1$. ∎

**Corollary F (bounded patterns give finitely many primes).** Fix lengths $L_1,L_2,L_3\ge1$. Put $s_0=0$ and $s_t=L_1+\dots+L_t$, and define
$$Q_t(x)=\prod_{c=s_{t-1}+1}^{s_t}(x+c)-1\in\mathbb Z[x].$$
There is a nonzero integer $D=D(L_1,L_2,L_3)$ with the following property: if some residue $x$ satisfies $Q_1(x)\equiv Q_2(x)\equiv Q_3(x)\equiv0\pmod p$, then $p\mid D$.

Consequently, for every $L$ the set of primes admitting **three consecutive blocks of lengths $\le L$**, each with product $\equiv1\pmod p$, is finite. Equivalently: for any witnesses $(p_j,\text{tuple}_j)$ with $k_j\ge3$ and $p_j\to\infty$, the maximal length among *every* three consecutive blocks tends to infinity.

*Proof.* A common complex root $\theta$ of $Q_1,Q_2,Q_3$ would satisfy the hypotheses of Theorem E with $z=\theta$ and $c_t=s_t$, which is impossible. So $\gcd_{\mathbb Q[x]}(Q_1,Q_2,Q_3)=1$. Bézout gives $\sum U_tQ_t=1$ with $U_t\in\mathbb Q[x]$; multiply by a common denominator $D\ne0$. Now let $x$ be a common root mod $p$. Each block is a run of consecutive residues $x+c$, so by Lemma 1 every window position corresponds to an integer $x$, and evaluating gives $p\mid D$. There are finitely many patterns with all $L_t\le L$. ∎

Exact computational illustration: `search/corollaryF_check.py` checks all patterns in $\{1,2,3\}^3$ (primes $<1500$) and $\{1,\dots,5\}^3$ (primes $<700$). It uses $D=\gcd$ of the nonzero pairwise resultants, which are monic, so a common root mod $p$ forces $p\mid\operatorname{Res}$. In every pattern, every brute-force exceptional prime divides $D$.

**What Theorem E / Corollary F rule out.** Any "explicit algebraic" route must fail if it works like this:

- choose an anchor residue $\theta$ as a root mod $p$ of a fixed polynomial, and impose block-product identities near $\theta$;
- equivalently, choose $p$ as a prime factor of a value $F(n)$ of a polynomial, with bounded block lengths.

Such a route produces at most 2 unit blocks per anchor, and only finitely many primes for any fixed bounded pattern. Connecting different anchors needs blocks whose length grows with $p$. The only such blocks with known products are Wilson-type ones (Lemma 2) and Gauss-factorial blocks, whose values are governed by Jacobi sums and are not forced to coincide.

## 4. The exact remaining obstruction (why $k\ge5$ is not forced)

The $k=4$ family uses exactly **one** "transcendental" divisibility condition, $p\mid q!-1$, which is free because $p$ is chosen afterwards as a prime factor. On top of that come Wilson reflection (which doubles the hit $q$ into $q$ and $p-1-q$) and the three always-free indices $0,1,p-2$.

Every further coincidence $a!\equiv b!$ beyond reflection is a condition $p\mid N$ for another integer $N$, for example $N=\prod_{a<m\le b}m-1$, or $p\mid r!-1$. Forcing two such conditions at once needs a guaranteed common large prime factor of two essentially unrelated integers, such as $\gcd(q!-1,\,r!-1)$ with a prime factor $>r$. No mechanism for that is known.

- Corollary F shows that polynomial identities cannot supply it.
- Pigeonhole and second-moment arguments do not supply it either. The expected number of distinct values of $n!\bmod p$ is about $(1-1/e)p$, so averaging gives only $M(p)\gtrsim1.6$.
- Known results on distinct residues of $n!\bmod p$ bound the *number of values*, not the size of the largest fibre.

A proof of YES seems to need either a new algebraic mechanism of unbounded length, or collision statistics (higher moments) for $n!\bmod p$ that are out of current reach.

**Heuristic.** Under a random-allocation model, $M(p)\approx\log p/\log\log p\to\infty$, so the expected answer is YES.

- The data agree. The survey of all 33,858 primes $5\le p\le4\cdot10^5$ (`search/survey_400000.txt`) has max fibre 13, at a single prime.
- Fibres of $\pm1$ are structurally enhanced: the three free indices, plus pairing of odd hits via Lemma 2. For example $p=3011$ and $p=52163$ attain their records at residue $1$, and $p=2374649$ at residue $-1$.
- The next record ($k=17$, 18 equal factorials) would cost about $e\cdot18!\approx1.7\times10^{16}$ modular steps under the same model. That was not attempted.

## 5. Finite witnesses (independently reproduced)

`search/maxfiber.c` recomputes the full fibre structure of $n!\bmod p$. It reproduces the record fibres at every OEIS A060427 prime, including Paul J. Lee's $a(15)=34614961$ (16 equal factorials, $k=15$) and $a(16)=169916011$ (17 equal factorials, $k=16$). The full index tuples are in `verify/data_1056.txt`.

- **Verifier A** (`verify/verifier_a.py`): Python, trial-division primality, forward factorial table.
- **Verifier B** (`verify/verifier_b.c`): C, Miller–Rabin primality, direct block products with no factorial table.

The two share no code. Both pass all 13 record tuples and all 20 family instances, and both reject all 35 negative controls (index shifts, wrong prime, composite moduli, out-of-range, non-increasing, singleton, collapse $p=q+2$ and $p=2q+1$, even $q$, non-divisor, composite $p$). They agree on 3 of 3 repeated runs: see `verify/parity.log`.

## 6. Files

| Path | Content |
|---|---|
| `PROOF_AND_STATUS.md` | this document |
| `lean/Erdos1056Obstruction.lean`, `lean/build.log` | Theorem E, Lemma 1 transfer lemmas, $(p-2)!\equiv1$. Built against Lean v4.33.1 with Mathlib (formal-conjectures checkout). 0 `sorry`; axioms are only `propext`, `Classical.choice`, `Quot.sound` |
| `search/maxfiber.c`, `search/maxfiber_oeis_primes.txt` | record fibres |
| `search/survey.c`, `search/survey_400000.txt` | survey of $M(p)$ |
| `search/family_instances.py`, `search/family_instances.txt` | Prop. 3 instances |
| `search/corollaryF_check.py`, `search/corollaryF_check*.txt` | exact Corollary F illustration |
| `verify/` | data, two verifiers, parity runner and log |
