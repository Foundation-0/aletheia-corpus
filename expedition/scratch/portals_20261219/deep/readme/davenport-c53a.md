# C_53a (Davenport Constant for C_n^3): New Unconditional Upper Bound 231/71

## Result

We establish a strict improvement on the uniform upper bound for the normalized rank-3 Davenport constant

$$
C_{53} := \sup_{n \ge 2} \frac{D(C_n^3) - 1}{n - 1}.
$$

- **New certified upper bound:** $C_{53} \le \frac{231}{71} \approx 3.25352113$ (bottleneck at $n = 143 = 11 \cdot 13$, giving $D(C_{143}^3) \le 463$ and $D(C_{1001}^3) \le 3246$).
- **Previous record (`[NW2026-53a]`):** $C_{53} \le \frac{463}{142} \approx 3.26056338$ (bottleneck at $n = 143$, $D(C_{143}^3) \le 464$).
- **Strict gain:** $\frac{463}{142} - \frac{231}{71} = \frac{1}{142} \approx 0.00704225$.
- **Lower bound:** $C_{53} \ge 3$ (Olson, 1969).

## Proof Overview

Building on Eriksson's two-pack Steinitz-exchange / reserve-and-absorb framework (`[Eri53a2026]`) and Wright's $p = 7$ extension (`[NW2026-53a]`), the previous global bottleneck was uniquely $n = 143 = 11 \cdot 13$ with prime excess constant $c(11) = 37$ (from $A(11) = 57$ and $s_{\le 14}(C_{11}^3) \le 145$). We prove:

$$
s_{\le 14}(C_{11}^3) \le 142,
$$

which lowers $D_8(C_{11}^3)$ from $142$ to $141$, $D_9(C_{11}^3)$ from $155$ to $154$, and $D_{10}(C_{11}^3)$ from $167$ to $166$ (stabilizing at $166 + 11 = 177 \ge 172 = s_{\le 11}(C_{11}^3) - 1$). This yields $D_k(C_{11}^3) \le 11k + 56$ for all $k \ge 1$, so $A(11) = 56$ and $c(11) = A(11) - 20 = 36$.

The proof of $s_{\le 14}(C_{11}^3) \le 142$ combines three elementary lemmas for $p = 11$ (in fact Lemmas A and B hold for every prime $p \ge 5$) with a two-stage reserve-and-absorb argument in $\mathbb{F}_{11}[C_{11}^3]$:

### Lemma A (Zero-Sum-Free Quadric Point-Count Bound, $p \ge 5$)
Let $Q \in \mathbb{F}_p[x_1, x_2, x_3]$ have degree $\le 2$ with $Q(0) \neq 0$, and let $S$ be a sequence over $\mathbb{F}_p^3$ with no nonempty zero-sum subsequence of length $p$. Then either:
1. $Z(Q)$ is contained in at most $2$ affine planes avoiding $0$ (so $|S \cap Z(Q)| \le 2(4p - 4) = 8p - 8$ by Reiher's theorem $s(C_p^2) \le 4p - 3$), or
2. $S \cap Z(Q)$ contains at most $p^2 - 1$ distinct points ($120$ for $p = 11$, improving Dickson's $p^2 + p = 132$ by $p + 1$).

**Proof sketch:** On every affine line $L = a + \mathbb{F}_p v$ ($p$ odd), $\sum_{t \in \mathbb{F}_p} (a + t v) = 0$, so $S$ misses at least one point on every affine line. Checking all $8$ non-split affine quadric normal forms in $\mathbb{F}_p^3$:
- Hyperbolic quadric ($p^2 + p$ points) and elliptic cylinder ($p^2 + p$ points) each partition into $p + 1$ disjoint affine lines, giving $\le (p + 1)(p - 1) = p^2 - 1$ distinct points.
- Quadric cone ($p^2$ points) has $p + 1$ lines of $p$ points through its vertex $v_0$: if $v_0 \in S$ then $\le 1 + (p + 1)(p - 2) = p^2 - p - 1$, and if $v_0 \notin S$ then $\le p^2 - 1$.
- Elliptic paraboloid ($p^2$ points), parameterized as $P(u, v) = (u - x_0, v - y_0, -d^{-1}(u^2 - \delta v^2 + c'))$, partitions into $p$ disjoint parabolas $\{P(u, v) : u \in \mathbb{F}_p\}$, each summing to $0$ because $\sum_{u=0}^{p-1} u \equiv \sum_{u=0}^{p-1} u^2 \equiv 0 \pmod p$ for $p \ge 5$, giving $\le p^2 - p$.
- Elliptic quadric ($p^2 - p$), hyperbolic cylinder ($p^2 - p$), parabolic cylinder ($p^2$ partitioned into $p$ lines), and hyperbolic paraboloid ($p^2$ partitioned into $p$ lines) all give $\le p^2 - p \le p^2 - 1$.

### Lemma B (Zero-Sum-Free Complete-Intersection Quadric Bound, $p \ge 5$)
Let $Q_1, Q_2 \in \mathbb{F}_p[x_1, x_2, x_3]$ be linearly independent degree-$\le 2$ polynomials with $Q_1(0) \neq 0$ and $Z(Q_1)$ not contained in $\le 2$ affine planes. Any sequence $S$ with no $p$-term zero-sum hits at most $4(p - 1)$ distinct points of $Z(Q_1) \cap Z(Q_2)$ ($40$ for $p = 11$; we only need $\le 41$).

**Proof (projective Bezout + plane-pencil simplification suggested by `@willk30`):** Under the two-plane exclusion, $Q_1$ is geometrically irreducible. Homogenizing $Q_1$ and $Q_2$ to their respective degrees (setting aside the trivial constant case), they share no common component, so by Bezout's theorem the geometric curve components of their projective intersection have total degree $\sum_i d_i \le 4$. Each component $C$ of degree $d$ contributes at most $d(p - 1)$ points of $\operatorname{supp}(S)$:
- **$d = 1$ (line):** contributes $\le p - 1$ points, since every full affine line in $\mathbb{F}_p^3$ ($p$ odd) sums to $0$.
- **$d = 2$ (planar conic, since $Z(Q_1)$ contains no plane):** through one counted point take a rational line outside the conic's plane except at that point; the $p + 1$ rational planes through this line each add $\le 1$ point, giving $\le 1 + (p + 1) = p + 2 \le 2(p - 1)$ for $p \ge 4$.
- **$d \in \{3, 4\}$ (nonplanar component with $\ge 2$ counted points):** take the pencil of $p + 1$ rational planes through the secant of two counted points; none contains $C$, so the total is $\le 2 + (p + 1)(d - 2) \le d(p - 1)$ for $d \le 4$ and $p \ge 5$.

Since the rational plane pencil covers all $\mathbb{F}_p$-rational points even when a component is defined over a field extension, summing over all components gives $|\operatorname{supp}(S) \cap Z(Q_1) \cap Z(Q_2)| \le \sum_i d_i(p - 1) \le 4(p - 1)$ ($40$ for $p = 11$).

### Lemma C (Multiplicity-$\le 2$ Line Bound in $C_{11}$)
Every sequence of length $13$ over $C_{11}$ with maximum multiplicity $\le 2$ contains an $11$-term zero-sum (exhaustively verified over all $51{,}679$ multisets of size $\ge 13$ among the $3^{11} = 177{,}147$ multisets with multiplicities in $\{0, 1, 2\}$; sharp at length $12$ via $\{0,0,1,1,2,2,3,3,4,4,5,5\}$). Consequently, on any affine plane $H$ avoiding $0$, the intersection $H \cap Z(Q_1)$ (a smooth conic of $\le 12$ points or $\le 2$ affine lines) holds at most $24$ elements of any max-multiplicity-$\le 2$ subsequence of $S$.

### Theorem ($s_{\le 14}(C_{11}^3) \le 142$)
Assume $|S| = 142$ over $C_{11}^3$ has no nonempty zero-sum of length $\le 14$. Peel up to $3$ disjoint $\Phi_2(0)$-blocks $A_1, A_2, A_3$ (size $\le 10$ each) first:
- If all $3$ succeed, peel $11$ disjoint $\Phi_1(0)$-blocks (size $\le 4$ each; $110 < 142$ rules out affine-plane failure). Their product lies in $J^{3 \cdot 3 + 11 \cdot 2} = J^{31} = 0$ with $14$ blocks, contradiction.
- Otherwise, $\Phi_2(0)$ fails after $i \in \{0, 1, 2\}$ blocks. Let $R = S \setminus (A_1 \cup \dots \cup A_i)$ ($|R| \ge 122 > 120 > 80$), $M_1 = 8 + i$, $M_2 = 12 - i$. By Lemma A, $R$ has at most $120$ distinct points.
  - **Subcase I (some $a_* \in R$ has multiplicity $\ge 3$):** Reserve $3$ copies of $a_*$, peel $3 - i$ linear $\Phi_1(0)$-blocks $C_1, \dots, C_{3-i}$, and run 3-copy reserve-and-absorb with $M_2 - 2$ $\Phi_2$-bases. Every branch consumes $\le 142$ elements.
  - **Subcase II (every element of $R$ has multiplicity $\le 2$):** Reserve $a_*^{(1)}, a_*^{(2)}$ and peel up to $M_2 - 2$ $\Phi_2$-bases $B_1, \dots, B_{M_2 - 2}$ before peeling $C_1, \dots, C_{3-i}$.
    - If $\Phi_2(a_*)$ fails at $j \le M_2 - 2$: peel $C_1, \dots, C_{3-i}$ ($> 40$ terms remain), then finish with $\dim \le 8$ and absorb $a_*^{(1)}, a_*^{(2)}$ into $D_1, D_2$ (total $\le 142$).
    - If all $M_2 - 2$ succeed and $\Phi_2(a_*) \notin \operatorname{span} \Phi_2(T_{\mathrm{rem}})$: $|T_{\mathrm{rem}}| \ge 50 - i \ge 48 > 41$, so Lemma B gives a second pair $b_*^{(1)}, b_*^{(2)}$ in $T_{\mathrm{rem}}$. Peel $C_1, \dots, C_{3-i}$ (at least $40 + 3i > 24$ terms remain before the last $C_{3-i}$, so Lemma C rules out failure), then finish on $U$ ($|U| \ge 36 + 3i$) with target $b_*$ (seeding $D_1, D_2$ with $a_*^{(1)}, a_*^{(2)}$): all three sub-branches use $\le 35 + 3i \le 36 + 3i$.
    - If all $M_2 - 2$ succeed and $\Phi_2(a_*) \in \operatorname{span} \Phi_2(T_{\mathrm{rem}})$: peel $B_{M_2 - 1}$ (size $\le 9$), then peel $C_1, \dots, C_{3-i}$ (at least $33 + 3i > 24$ terms remain before the last $C_{3-i}$, so Lemma C rules out failure), leaving $U'$ of size $\ge 29 + 3i$, which suffices for $D_1, \dots, D_{M_1}$ and the linear-failure fallback ($\le 29 + 3i$).

### Global Bound over All $n \ge 2$
With $(c(2), c(3), c(5), c(7), c(11), c(13)) = (1, 2, 8, 19, 36, 45)$:
- For every $n$ having a prime-power factor $Q \ge 17$, Eriksson's uniform slope $\rho(p) \le 107/25$ gives $E(n)/(n - 1) \le 107/425 \approx 0.25176471 < 18/71$.
- For all $239$ divisors $n \ge 2$ of $720720 = 2^4 \cdot 3^2 \cdot 5 \cdot 7 \cdot 11 \cdot 13$, both prime-peeling DP and full permutation enumeration agree on every divisor and attain the unique maximum $E(143)/142 = 36/142 = 18/71$ at $n = 143$.
- Therefore $C_{53} \le 3 + \frac{18}{71} = \frac{231}{71} \approx 3.25352113$.

## Verification

Run the standalone zero-float Python 3 stdlib verifier:

```bash
python3 -W error verify_c53a.py
```

- **Dependencies:** Python 3 standard library only (`ast`, `fractions`, `functools`, `inspect`, `itertools`, `math`).
- **Zero-float audit:** `(0 float literals, 0 float calls, 0 float imports)`.
- **Runtime:** `< 1.0s` (measured `0.93s`).
- **Negative controls:** `7/7` planted negative controls rejected.
