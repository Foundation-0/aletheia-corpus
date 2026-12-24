# SOP-27 Why-Peel: Mixed Linear-Reciprocal Rado Numbers $F(k, \ell) = k\ell + k - 1$

## 1. Bare Algebraic Mechanism

Every avoiding 2-coloring of $[1, n]$ with $k \ge 4$, $\ell \ge k^2$, and $n \ge k\ell$ collapses in two rigid stages:

1. **Initial-segment lock (`initial`):** Reciprocal splitting (`splitBan`) forces $1, 2, \dots, k-1$ all red. Then $k = 1 + \dots + 1$ is forced blue, and $\ell/(k\ell) = 1/k$ forces $k\ell$ red (`center`).
2. **Opposite-side blue bands (`finish`):** Sums of $m = k-1$ elements from $\{1, \dots, m\}$ cover the full interval $[m, m^2]$. Adding $k\ell \in R$ forces both bands
   $$L \in [k\ell - m^2, k\ell - m] \subset B, \qquad H \in [k\ell + m, \min(n, k\ell + m^2)] \subset B$$
   to be blue. A two-denominator blue $U_\ell$-solution at $y = k$ using $a$ copies of $L = k\ell - s$ and $(\ell - a)$ copies of $H = k\ell + q$ satisfies
   $$\frac{a}{k\ell - s} + \frac{\ell - a}{k\ell + q} = \frac{1}{k} \iff k a (q + s) = q(k\ell - s).$$

### Why $(kt + k - 1) \mid (k - 1)(\ell - t)$ locks $F(k, \ell) = k\ell + k - 1$
At the sharp threshold $n = k\ell + m$ we are restricted to $q = m = k - 1$. Because $\gcd(k, k - 1) = 1$, the factor $k$ on the left of $k a (m + s) = m(k\ell - s)$ **forces** $k \mid s$, so $s = kt$ with $1 \le t \le k - 2$ (from $m \le kt \le m^2$). Dividing by $k$ yields the exact integrality lock:
$$a = \frac{(k - 1)(\ell - t)}{kt + k - 1} \in (0, \ell) \iff (kt + k - 1) \mid (k - 1)(\ell - t).$$
Note also the arithmetic identity $(k-1)(k\ell + k - 1) = k(k-1)(\ell - t) + (k-1)(kt + k - 1)$, which implies that $(kt + k - 1)/\gcd(t, k-1) > 1$ strictly divides $k\ell + k - 1$; hence every sharp progression automatically lands on composite endpoints $k\ell + k - 1$.

## 2. Can We Tighten Odd-$\ell$ $k\ell + k$ or Even-$\ell$ $k\ell + 2k$?

### Odd $\ell$: $F(k, \ell) \le k\ell + k$ is **SHARP AND UNIMPROVABLE**
Whenever $p = k\ell + k - 1$ is **prime** (with $k \ge 4$, $\ell \ge k^2$), the extended canonical coloring
$$R = [1, k - 1] \cup [k\ell, k\ell + k - 2], \qquad B = [k, k\ell - 1] \cup \{p\}$$
avoids both $L_k$ and $U_\ell$ on $[1, p]$:
- Red avoids $L_k$: any $k$-sum from $[1, k-1]$ lies in $[k, k(k-1)] \subset [k, k\ell - 1]$, while any $k$-sum using an element $\ge k\ell$ is at least $k\ell + k - 1 = p > \max R$.
- Blue avoids $U_\ell$: if $b \ge k + 1$, then $\sum_{i=1}^\ell 1/x_i \ge \ell/p > 1/(k+1) \ge 1/b$ (since $k - 1 < \ell$). So $b = k$. If $p$ is unused, $\sum 1/x_i \ge \ell/(k\ell - 1) > 1/k$. If $p$ is used $c$ times ($1 \le c \le \ell < p$), clearing denominators by $M = k \prod_{x_i < p} x_i$ gives $p \mid cM$, impossible since $p$ is prime and every factor of $cM$ lies in $[1, p-1]$.

Therefore $F(k, \ell) \ge k\ell + k$ whenever $k\ell + k - 1$ is prime. For odd $\ell = 2j + 1$, $k\ell + k - 1 = 2kj + (2k - 1)$ with $\gcd(2k, 2k - 1) = 1$, so by Dirichlet's theorem infinitely many odd $\ell \ge k^2$ give prime $k\ell + k - 1$, where combining with `Mixed.near` yields the **second exact infinite family** $F(k, \ell) = k\ell + k$ (e.g. $F(4, 17) = 72$ since $71$ is prime).

### Even $\ell$: $k\ell + 2k$ is a real gap — **GENUINE OPEN WALL**
At $q = k$ ($n = k\ell + k$), the two-value equation simplifies to $a = (k\ell - s)/(k + s) = k(\ell + 1)/(k + s) - 1$, which requires $(k + s) \mid k(\ell + 1)$ for some $s \in [m, m^2]$. When $\ell + 1$ is prime (e.g. $k = 4, \ell = 18, \ell + 1 = 19$), no divisor of $k(\ell + 1)$ falls in $[2k - 1, k^2 - k + 1]$, forcing the two-value band method up to $(t, q) = (2, 2k)$ where $a = (\ell - 2)/2$ always works.

Yet the canonical lower-bound coloring **never** extends past $k\ell + k - 1$ to $k\ell + k$, even for even $\ell$: with $H = k(\ell + 1)$ and $L = (k - 1)(\ell + 1) \in [k, k\ell - 1]$,
$$\frac{k - 1}{(k - 1)(\ell + 1)} + \frac{\ell - k + 1}{k(\ell + 1)} = \frac{1}{k}$$
is an unconditional blue $U_\ell$-solution. Beating $k\ell + k$ for even $\ell$ therefore requires coloring $(k-1)(\ell+1)$ red without creating an $L_k$-collision; conversely, proving $F(k, \ell) \le k\ell + k$ for all even $\ell \ge k^2$ requires ruling out $(k-1)(\ell+1) \in R$ (or using multi-denominator blue solutions outside $[k\ell - m^2, k\ell - m]$).

## 3. Escalation Tag

`LPI174_ESCALATE: YES`
**1-Equation Wall:** For even $\ell \ge k^2$ ($k \ge 4$) with $\ell + 1$ prime, does every avoiding coloring on $[1, k\ell + k]$ force $(k-1)(\ell+1) \in B$ (closing $F(k, \ell) \in \{k\ell + k - 1, k\ell + k\}$ uniformly via $\frac{k-1}{(k-1)(\ell+1)} + \frac{\ell-k+1}{k(\ell+1)} = \frac{1}{k}$), or does a non-canonical coloring with $(k-1)(\ell+1) \in R$ push $F(k, \ell) > k\ell + k$?
