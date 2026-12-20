# SOP-27 Why-Peel: Arbitrary-Tree 2-Adic Nested Nonlinear Difference Determinants (`cloud5_w3`)

## 1. Bare 2-Adic Mechanism

Let $B(x) = 1 + x + x^2$, $H_P(x) = B(x) + 2P(x)$, and $F_{t,P}(x) = x + 4t H_P(x)$ for arbitrary $P \in \mathbb{Z}[x]$ and $t \in \mathbb{Z}$.

1. **Closed polynomial semigroup on $B(x) + 2\mathbb{Z}[x]$ (`delta`):**
   Because $B(x + \delta) - B(x) = \delta(1 + 2x + \delta)$, setting $\delta = 4t H_Q(x)$ yields
   $$H_P(x + 4t H_Q(x)) - H_P(x) = 4t H_Q(x)\big(1 + 2x + 4t H_Q(x) + 2 c(x)\big) = 4t H_R(x)$$
   for an explicit polynomial $R \in \mathbb{Z}[x]$. Crucially, $B'(x) = 1 + 2x \equiv 1 \pmod 2$ acts as the identity on $\mathbb{F}_2[x]$, so multiplying by $H_Q(x)$ copies $B(x) \pmod 2$ unchanged while pushing every nonlinear correction into $2\mathbb{Z}[x]$. Every internal tree composition $D_{(L,R)}(x) = D_L(x + D_R(x)) - D_L(x)$ therefore simply multiplies the outer power of $2$: $4t \cdot 4s = 4(4ts)$, making $W(T) = \sum_{\ell \in L(T)} (2 + v_2(n_\ell))$ strictly additive and completely independent of tree shape (`norm`).

2. **Why leaf iteration extracts $2^{2 + v_2(n)}$ (`twice`, `lift`):**
   Iterating $F_{t,P}$ twice gives
   $$F_{t,P}^{\circ 2}(x) - x = 4t H_P(x) + 4t H_P(x + 4t H_P(x)) = 8t H_P(x) + 16t^2 H_R(x) = 4(2t) H_{P + t H_R}(x).$$
   Every factor of $2$ in $n = (2k + 1)2^e$ doubles $t$ while keeping $H \equiv B \pmod 2$, and odd steps $2k + 1$ add $F^{\circ 2}$ shifts of strictly higher 2-adic order ($8 H_S$), preserving the leading $4 H_Q$.

3. **Why Vandermonde determinants lock to $2^{W(T)} \Delta \cdot (\text{odd})$ (`sharp`, `orbit`):**
   Because $B(x) = 1 + x + x^2$ has constant second divided difference $B[a,b,c] = 1$, every $H_P(x) = B(x) + 2P(x)$ satisfies $H_P[a,b,c] = 1 + 2r(a,b,c) \equiv 1 \pmod 2$. Since $M_T(a,b,c) = (b-a)(c-a)(c-b)\, D_T[a,b,c]$, `norm` immediately gives $M_T(a,b,c) = 2^{W(T)} (b-a)(c-a)(c-b)(1 + 2z)$. Finally, $B(x) = 1 + x(x+1) \equiv 1 \pmod 2$ on all $x \in \mathbb{Z}$ forces $v_2(F_P^{\circ m}(x) - x) = 2 + v_2(m)$ (`gap`), adding $2 + 2 + 2 = 6$ to the orbit index Vandermonde valuation (`orbit`).

## 2. Sharpness Boundary & Hidden Infinite Classification

1. **Exact step-size sharpness (why $4$ cannot drop to $2$ for general trees, yet survives for odd-length leaves):**
   Replacing $4$ by $2$ in $F(x) = x + 2t H_P(x)$ turns `twice` into
   $$F_{t,P}^{\circ 2}(x) - x = 4t\big(H_P(x) + t H_R(x)\big).$$
   At $t = 1$, $H_P + H_R \equiv B + B \equiv 0 \pmod 2$ cancels the leading quadratic mod $2$, jumping $v_2$ by at least $+1$ (witnessed by $P = 0, n = 2, (0,2,4) \mapsto 6528 = 2^7 \cdot 51$ instead of $2^6$). By contrast, `delta` itself still closes at step $2$ because $1 + 2x + 2t H_Q + 2c \equiv 1 \pmod 2$, so pure trees with **odd** leaf lengths $n_\ell$ still preserve exact $2^{|L(T)|}$ valuations at step size $2$!

2. **Higher-degree polynomial residue classes beyond $B(x) = 1 + x + x^2$:**
   Three mod-$2$ constraints govern the mechanism: (a) $B[a,b,c] \equiv 1 \pmod 2$ on $\mathbb{Z}^3$, (b) $B'(x) \equiv 1 \pmod 2$ on $\mathbb{Z}$, and (c) $B(x) \equiv 1 \pmod 2$ on $\mathbb{Z}$. Exhaustive search over $\mathbb{F}_2[x]$ up to degree $8$ reveals that among quadratics, $1 + x + x^2$ is unique, **but** in higher degree the kernel of all three functional constraints is the exact ideal $x^3(x+1)^3 \mathbb{F}_2[x]$ ($8$ classes of degree $\le 8$), and its polynomial-derivative sub-ideal $x^4(x+1)^4 \mathbb{F}_2[x^2]$ (starting at $B(x) = 1 + x + x^2 + x^4 + x^8$) preserves `delta` even inside the polynomial ring $\mathbb{Z}[x]$!

## 3. Escalation Tag

`LPI174_ESCALATE: YES`
**1-Equation Wall:** Does the full classification of integral polynomial residue classes $B \in \mathbb{F}_2[x]$ (and odd-prime $p$-adic analogues $x + p^s(B(x) + p P(x))$) whose arbitrary binary nested difference trees preserve $v_p(M_T(a,b,c)) = W_p(T) + v_p((b-a)(c-a)(c-b))$ equal precisely the coset $B(x) \equiv 1 + x + x^2 \pmod{2,\; x^3(x+1)^3}$ (with polynomial closure on $x^4(x+1)^4 \mathbb{F}_2[x^2]$), and can step size $2$ be completely characterised by restricting to odd leaf lengths $2 \nmid n_\ell$?
