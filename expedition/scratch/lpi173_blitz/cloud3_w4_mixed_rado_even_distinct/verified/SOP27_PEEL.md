# SOP-27 Why-Peel: Prime-Endpoint Obstruction for Mixed Rado Numbers $F(4, \ell) = 4\ell + 4$

## 1. Bare Algebraic Mechanism

For odd $\ell \ge 13$, write $p = 4\ell + 3$. The exact threshold $F(4, \ell) = 4\ell + 4$ for prime $p$ comes from two tightly locked pieces:

1. **Lower-bound prime-denominator wall (`lower`):** Colour $R = [1, 3] \cup [4\ell, 4\ell + 2]$ red and $B = [4, 4\ell - 1] \cup \{p\}$ blue.
   - Red avoids $a + b + c + d = e$: sums from $[1, 3]$ lie in $[4, 12]$ (disjoint from $R$ since $4\ell \ge 52$), while any sum using an element $\ge 4\ell$ is at least $4\ell + 3 > \max R$.
   - Blue avoids $\sum_{i=1}^\ell 1/x_i = 1/y$: since $y \in B \implies y \ge 4$ and $\sum 1/x_i \ge \ell / p > 1/5$, we must have $y = 4$. Clearing denominators by $4 p d$ where $d = \prod_{x_i < p} x_i$ (`clearP`) yields $p \mid 4 d c_p$, where $c_p$ is the multiplicity of $p$. Because $p$ is prime and $p > \ell \ge c_p$, $\gcd(p, 4d) = 1$ forces $c_p = 0$. All $x_i$ then lie in $[4, 4\ell - 1]$, contradicting $\sum 1/x_i \ge \ell/(4\ell - 1) > 1/4$.
2. **Upper-bound odd-$\ell$ closure (`upper`):** At $n = 4\ell + 4$, the single extra blue identity
   $$\frac{(\ell - 1)/2}{4\ell - 4} + \frac{(\ell + 1)/2}{4\ell + 4} = \frac{1}{8} + \frac{1}{8} = \frac{1}{4}$$
   closes the 21-vertex finite forcing hypergraph of 4-sums and reciprocal $\ell$-sums, leaving zero avoiding 2-colourings on $[1, 4\ell + 4]$ for **every** odd $\ell \ge 13$ (regardless of whether $4\ell + 3$ is prime).
3. **Why composite $p = 4\ell + 3$ breaks `paint` when $d \mid p$, $d \ge 5$:** Using $c_p = p/d$ copies of $p$ leaves $\ell - p/d$ terms summing to $1/4 - 1/d = (d - 4)/(4d)$, whose average denominator is $4\ell - 12/(d - 4)$. Whenever $d \in \{5, 7\}$, $12/(d - 4) \in \{12, 4\}$ hits an exact blue integer ($4\ell - 12$ or $4\ell - 4$), immediately killing `paint` (e.g. $7 \mid p \implies \frac{3(\ell-1)/7}{4\ell-4} + \frac{p/7}{p} = \frac{1}{4}$). For larger factors $d \ge 11$, splitting between two nearby blue denominators in $[4, 4\ell - 1]$ similarly breaks `paint` (verified for $d = 11, 13, 17$: e.g. $\ell = 35, 61, 79, 97$).

## 2. Sharp Peel Discovery & Remaining Boundary Wall

**Semiprime persistence ($p = 3q$, $q$ prime):** Primality of $p = 4\ell + 3$ is **sufficient, not necessary**, even for the exact same colouring `paint`! Suppose $p = 4\ell + 3 = 3q$ with $q$ prime (e.g. $\ell = 21, p = 87 = 3 \cdot 29$; $\ell = 27, p = 111 = 3 \cdot 37$). The only multiples of $q$ in $B$ are $\{q, 2q, 3q\}$ with multiplicities $c_1, c_2, c_3$. Lower-bounding all remaining terms by $1/(3q)$ gives
$$\frac{1}{4} \ge \frac{c_1}{q} + \frac{c_2}{2q} + \frac{\ell - c_1 - c_2}{3q} = \frac{2\ell + 4 c_1 + c_2}{2p} \implies 16 c_1 + 4 c_2 \le 6 \implies c_1 = 0,\; c_2 \le 1.$$
Clearing denominators modulo $q$ requires $q \mid (3 c_2 + 2 c_3)$ with $3 c_2 + 2 c_3 \le 2\ell + 1 < 2q$ (since $q = (4\ell + 3)/3 > \ell$). Because $q$ is odd, $c_2 = 0$ forces $c_3 = 0$, while $c_2 = 1$ forces $c_3 = (q - 3)/2$. In the latter case, $1/(2q) + \frac{q-3}{2}/(3q) = 1/6$ leaves exactly $r = \ell/3$ terms in $[4, 4\ell - 1]$ that must sum to $1/4 - 1/6 = 1/12$, impossible since $\frac{\ell/3}{4\ell - 1} > \frac{1}{12}$! Thus $F(4, \ell) = 4\ell + 4$ holds for **every** odd $\ell \ge 13$ with $4\ell + 3 = 3q$ ($q$ prime) as well.

**Remaining walls:**
1. Exact arithmetic characterization of the jump set $J_4 = \{\ell \ge 13 \text{ odd} : F(4, \ell) = 4\ell + 4\}$: does $F(4, \ell) = 4\ell + 3$ hold for all odd $\ell \ge 13$ whose $p = 4\ell + 3$ has a prime factor $q \ge 5$ (or can non-canonical colourings push other composite $p$ to $4\ell + 4$)?
2. Extension to **even** $\ell$ (where the upper bound still sits at $4\ell + 8$ instead of $4\ell + 4$ when $\ell + 1$ is prime) and general $k \ge 5$ down below $\ell = k^2$.

## 3. Escalation Tag

`LPI174_ESCALATE: YES`
**1-Equation Wall:** For odd $\ell \ge 13$, does the jump set $F(4, \ell) = 4\ell + 4$ equal precisely $\{4\ell + 3 \in \mathbb{P} \cup 3\mathbb{P}\}$ (with `paint` failing whenever $4\ell + 3$ has a prime factor $\ge 5$ or two factors of $3$), and for even $\ell \ge 14$ with $\ell + 1$ prime does $F(4, \ell)$ stay $\le 4\ell + 4$ or strictly exceed $4\ell + 4$?
