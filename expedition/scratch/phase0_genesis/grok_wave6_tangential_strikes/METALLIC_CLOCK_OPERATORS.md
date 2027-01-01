# Metallic clock operators

An escapement, stripped of horology, is a piecewise-affine return map on the cylinder \(S^1 \times \mathbb{R}\). A metallic mean is the quadratic irrational

\[
\mu_k = \frac{k + \sqrt{k^2 + 4}}{2} = [k;\overline{k}], \qquad k \ge 1,
\]

and the rotation number used below is its reciprocal

\[
\theta_k = \mu_k^{-1} = \frac{-k + \sqrt{k^2 + 4}}{2} = [0;\overline{k}].
\]

The integer sequence attached to \(\mu_k\) is

\[
U_0 = 0,\quad U_1 = 1,\quad U_{n+1} = k U_n + U_{n-1}.
\]

Its companion is \(V_0 = 2\), \(V_1 = k\), \(V_{n+1} = k V_n + V_{n-1}\), and \(V_n = U_{n-1} + U_{n+1}\) for \(n \ge 1\) once \(U_{-1} = 1\). Both sequences live in the ring \(\mathbb{Z}[\alpha]\) with \(\alpha = \mu_k\), so \(\alpha^2 = k\alpha + 1\) and \(\alpha^{-1} = \theta_k\). In that basis

\[
\alpha^n = U_n \alpha + U_{n-1}.
\]

The lab `metallic_escapement_lab.py` checks every identity below with integers and rational numbers only.

No result in this note is an N2 theorem. Every positive theorem below is N0: Lucas-sequence arithmetic, including the 2-adic lift, the three-gap theorem in the constant-quotient case, and the elementary theory of a symplectic Euler step. The metallic advantage claimed for locking and for adaptive time steps fails on those same identities.

## A1. Return grid

Define \(g_n(k) = \gcd(U_n, U_{n-1} - 1)\) for \(n \ge 1\).

**Theorem A1.** For every integer \(k \ge 1\) and every \(n \ge 1\),

\[
g_n(k) =
\begin{cases}
V_{n/2} & \text{if } n \equiv 2 \pmod{4}, \\
\gcd(k, 2)\, U_{n/2} & \text{if } n \equiv 0 \pmod{4}, \\
2 & \text{if } n \equiv 3 \pmod{6} \text{ and } k \text{ is odd}, \\
1 & \text{if } n \text{ is odd and not both } k \text{ odd and } 3 \mid n.
\end{cases}
\]

The value \(g_{24}(1) = 144\) is the case \(k = 1\), \(n = 24 \equiv 0 \pmod{4}\), so \(g_{24}(1) = U_{12}(1) = 144\). The same age at the silver parameter is not 144:

\[
g_{24}(2) = 27720,\quad g_{24}(3) = 467280,\quad g_{24}(4) = 14930352.
\]

Also \(g_{20}(1) = 55\). The lab checks the formula for \(k = 1,\ldots,20\) and \(n = 1,\ldots,120\).

**Proof of the odd case.** The Cassini identity for this recurrence is

\[
U_n U_{n-2} - U_{n-1}^2 = (-1)^{n-1}.
\]

It holds for \(n = 1\) by \(U_{-1} = 1\), and both sides obey the same recurrence in \(n\). If \(n\) is odd then the right side is \(+1\), so

\[
U_n U_{n-2} = (U_{n-1} - 1)(U_{n-1} + 1) + 2.
\]

Any common divisor of \(U_n\) and \(U_{n-1} - 1\) divides 2. Thus \(g_n \in \{1, 2\}\).

Parity is read off the recurrence modulo 2. If \(k\) is even then \(U_n\) is even if and only if \(n\) is even, so an odd index forces \(g_n = 1\). If \(k\) is odd the sequence modulo 2 is the Fibonacci parity sequence, and \(U_n\) is even if and only if \(3 \mid n\). An odd multiple of 3 is congruent to 3 modulo 6, and then \(U_{n-1}\) is odd, so \(g_n = 2\). Otherwise \(U_n\) is odd and \(g_n = 1\).

**Proof of the even case.** Write \(n = 2r\). The element \(\alpha^n - 1\) has content \(g_n\), because \(\{1, \alpha\}\) is a \(\mathbb{Z}\)-basis and

\[
\alpha^n - 1 = U_n \alpha + (U_{n-1} - 1).
\]

Also \(\gcd(U_r, U_{r-1}) = 1\), so \(\alpha^r\) has content 1. It is a unit in \(\mathbb{Z}[\alpha]\), with inverse \(\alpha^{-r}\). Therefore \(g_{2r}\) equals the content of \(\alpha^r - \alpha^{-r}\).

The conjugate root is \(\beta = k - \alpha = -\alpha^{-1}\). If \(r\) is odd then \(\alpha^{-r} = -\beta^r\), hence

\[
\alpha^r - \alpha^{-r} = \alpha^r + \beta^r = V_r.
\]

If \(r\) is even then \(\alpha^{-r} = \beta^r\) and \(\alpha - \beta = 2\alpha - k\), hence

\[
\alpha^r - \alpha^{-r} = U_r(\alpha - \beta) = U_r(2\alpha - k).
\]

The content of that element is \(U_r \gcd(k, 2)\). Both \(U_r\) and \(V_r\) are positive for \(k \ge 1\) and \(r \ge 1\).

This is the content form of the usual factorisation \(U_{2r} = U_r V_r\). It is not a new identity. The same piecewise rule is the return grid already proved for this family.

## A2. Pisano period

Let \(\pi_k(m)\) be the least positive integer \(\pi\) such that

\[
U_\pi \equiv 0 \pmod{m}, \qquad U_{\pi+1} \equiv 1 \pmod{m}.
\]

Equivalently, \(\alpha^\pi = 1\) in \((\mathbb{Z}/m\mathbb{Z})[\alpha]\). The order exists because the companion matrix

\[
\begin{pmatrix} k & 1 \\ 1 & 0 \end{pmatrix}
\]

has determinant \(-1\), so it is invertible modulo every \(m\).

**Theorem A2.** For every \(m \ge 1\) and \(n \ge 1\),

\[
m \mid g_n(k) \iff \pi_k(m) \mid n.
\]

In particular \(g_n(k)\) is the largest positive integer \(m\) with \(\pi_k(m) \mid n\), and it is the least common multiple of all such \(m\).

If \(\gcd(m_1, m_2) = 1\), then \(\pi_k(m_1 m_2) = \operatorname{lcm}(\pi_k(m_1), \pi_k(m_2))\).

**Proof.** The condition \(m \mid g_n\) says that both coefficients of \(\alpha^n - 1\) vanish modulo \(m\), so \(\alpha^n = 1\) in the ring. The set of such \(n\) is the set of multiples of the order \(\pi_k(m)\). Thus every \(m\) with \(\pi_k(m) \mid n\) divides \(g_n\), and \(g_n\) itself is one of them.

For coprime moduli the Chinese remainder theorem gives

\[
(\mathbb{Z}/m_1 m_2\mathbb{Z})[\alpha] \cong (\mathbb{Z}/m_1\mathbb{Z})[\alpha] \times (\mathbb{Z}/m_2\mathbb{Z})[\alpha],
\]

because the polynomial \(x^2 - kx - 1\) is monic. The order of \(\alpha\) in a product of groups is the least common multiple of the orders.

The lab checks the divisibility form for \(k = 1,\ldots,6\), \(m \le 30\), \(n \le 60\), and the coprime product law for moduli up to 12 whose product is at most 30.

## A3. Odd primes

Let \(\Delta = k^2 + 4\) and let \(\bigl(\Delta / p\bigr)\) be the Legendre symbol.

**Theorem A3.** Let \(p\) be an odd prime and let \(\tau = \pi_k(p)\).

1. If \(\bigl(\Delta / p\bigr) = 1\), then \(\tau\) divides \(p - 1\).
2. If \(\bigl(\Delta / p\bigr) = -1\), then \(\tau\) divides \(2(p + 1)\) and \(\tau\) does not divide \(p + 1\).
3. For every integer \(t \ge 1\),

\[
v_p(g_{\tau t}) = v_p(g_\tau) + v_p(t),
\]

and \(v_p(g_n) = 0\) whenever \(\tau\) does not divide \(n\).

**Proof of the divisor bounds.** In \(\mathbb{F}_p\), the polynomial \(x^2 - kx - 1\) has discriminant \(\Delta\). If the symbol is \(+1\), then \(\alpha\) lies in \(\mathbb{F}_p^\times\), so \(\alpha^{p-1} = 1\) and \(\tau\) divides \(p - 1\).

If the symbol is \(-1\), then \(\mathbb{F}_p(\alpha) = \mathbb{F}_{p^2}\). Frobenius swaps the two roots, so \(\alpha^p = \beta\). The product of the roots is \(-1\), hence \(\alpha^{p+1} = \alpha\beta = -1\). For odd \(p\) one has \(-1 \ne 1\), so \(\tau\) does not divide \(p + 1\), while \(\alpha^{2(p+1)} = 1\) and \(\tau\) divides \(2(p + 1)\). The split case \(\bigl(\Delta / p\bigr) = 0\) is excluded.

**Proof of the valuation, for odd \(p\).** Content of \(a + b\alpha\) means \(\gcd(a, b)\). Then \(g_n\) is the content of \(\alpha^n - 1\). Since \(\alpha^\tau = 1\) modulo \(p\) and \(v = v_p(g_\tau)\) is exact,

\[
\alpha^\tau = 1 + p^v \delta
\]

with \(p\) not dividing the content of \(\delta\).

Two binomial steps stay inside this ring. Let \(y = 1 + p^w u\) with \(w \ge 1\) and with \(p\) not dividing the content of \(u\). For the \(p\)-power,

\[
y^p = 1 + p \cdot p^w u + \sum_{j=2}^{p-1} \binom{p}{j} p^{wj} u^j + p^{wp} u^p.
\]

For \(2 \le j \le p - 1\) the binomial coefficient contributes at least one factor \(p\), so the valuation is at least \(1 + wj \ge w + 2\). The last term has valuation \(wp \ge 3w \ge w + 2\). Therefore

\[
y^p = 1 + p^{w+1}(u + p\eta)
\]

and \(p\) does not divide the content of \(u + p\eta\). If instead the exponent \(s\) is not divisible by \(p\), the same expansion gives

\[
y^s = 1 + p^w(su + p^w \eta)
\]

and \(p\) does not divide the content of \(su\). Writing \(t = s p^r\) and iterating from \(\alpha^\tau\) produces

\[
\alpha^{\tau t} = 1 + p^{v + r} \delta_t
\]

with \(p\) not dividing the content of \(\delta_t\). That content valuation is \(v_p(g_{\tau t})\).

The identity \(p \mid g_n\) if and only if \(\tau \mid n\) is Theorem A2 at modulus \(p\), so the valuation is zero off the multiples of \(\tau\).

The factor \(\binom{p}{2} = p(p-1)/2\) was used with \(p\) odd, so that the extra \(p\) in the binomial coefficient is exactly one. The same binomial count does not cover \(p = 2\). That case is Theorem A3b.

The odd-prime lifting was checked on 742 pairs with \(k \le 8\), primes at most 47, and \(\tau t \le 100\).

## A3b. The prime 2

**Theorem A3b.** Let \(\tau = \pi_k(2)\). For every integer \(t \ge 1\),

\[
v_2(g_{\tau t}) = v_2(g_\tau) + v_2(t),
\]

and \(v_2(g_n) = 0\) whenever \(\tau\) does not divide \(n\).

This is the \(p = 2\) case of the lifting-the-exponent lemma for the Lucas sequence \(U_n(k, -1)\). Grade N0.

**Rank.** If \(k\) is even then \(U_n\) is even if and only if \(n\) is even, so \((U_2, U_3) \equiv (0, 1) \pmod 2\) and \(\tau = 2\). Theorem A1 gives \(g_2 = k\), hence \(v_2(g_2) = v_2(k) \ge 1\). If \(k\) is odd then \(U_n\) is even if and only if \(3 \mid n\), so \((U_3, U_4) \equiv (0, 1) \pmod 2\) and \(\tau = 3\). Theorem A1 gives \(g_3 = 2\), hence \(v_2(g_3) = 1\).

The same recurrence modulo 2, started at \((V_0, V_1) = (2, k)\), shows that \(V_n\) is even for every \(n\) when \(k\) is even, and that \(V_n\) is even if and only if \(3 \mid n\) when \(k\) is odd.

**Doubling and tripling.** In \(\mathbb{Z}[\alpha]\),

\[
V_{2r} = V_r^2 - 2(-1)^r, \qquad U_{2r} = U_r V_r,
\]

\[
U_{3n} = U_n\bigl(V_n^2 - (-1)^n\bigr), \qquad V_{3n} = V_n\bigl(V_n^2 - 3(-1)^n\bigr).
\]

The first two are \(\alpha^{2r} + \beta^{2r}\) and \((\alpha^{2r} - \beta^{2r})/(\alpha - \beta)\). The tripling identities are the same expansions of \(\alpha^{3n} \pm \beta^{3n}\), reduced by \(\alpha\beta = -1\).

**Even \(k\).** For every \(r \ge 1\), \(V_r\) is even, so \(V_r^2 \equiv 0 \pmod 4\) and \(V_{2r} \equiv 2 \pmod 4\). Thus \(v_2(V_n) = 1\) for every even \(n \ge 2\). For odd \(s\), induction on \(s\) gives \(v_2(V_s) = v_2(k)\). The case \(s = 1\) is \(V_1 = k\). For odd \(s \ge 3\) write \(s - 1 = 2^b t\) with \(t\) odd and \(b \ge 1\). Then

\[
U_{s-1} = U_t \prod_{j=0}^{b-1} V_{2^j t}.
\]

Here \(U_t\) is odd, \(v_2(V_t) = v_2(k)\) by induction, and \(v_2(V_{2^j t}) = 1\) for \(j \ge 1\). Hence \(v_2(U_{s-1}) \ge v_2(k)\) and \(v_2(2U_{s-1}) \ge v_2(k) + 1\). The identity \(V_s = k U_s + 2 U_{s-1}\) with \(U_s\) odd then has leading term of valuation \(v_2(k)\) and no cancellation.

Let \(t = 2^a s\) with \(s\) odd, and set \(n = 2t\). If \(a = 0\) then \(n \equiv 2 \pmod 4\), so \(g_n = V_s\) and \(v_2(g_n) = v_2(k)\). If \(a \ge 1\) then \(n \equiv 0 \pmod 4\), so \(g_n = 2 U_{2^a s}\) and

\[
U_{2^a s} = U_s \prod_{j=0}^{a-1} V_{2^j s}.
\]

The factor \(U_s\) is odd, \(v_2(V_s) = v_2(k)\), and each later \(V\) contributes valuation 1. Therefore \(v_2(g_n) = v_2(k) + a\).

**Odd \(k\).** First, \(v_2(U_m) = 1\) for every \(m \equiv 3 \pmod 6\). The seed is \(U_3 = k^2 + 1\): if \(k = 2c + 1\) then \(k^2 + 1 = 4c(c+1) + 2\) and \(c(c+1)\) is even, so \(U_3 \equiv 2 \pmod 8\). For \(m = 3s\) with \(s\) odd, \(U_{3s} = U_s(V_s^2 + 1)\). If \(3 \nmid s\) then \(V_s\) is odd, \(V_s^2 + 1 \equiv 2 \pmod 8\), and \(U_s\) is odd. If \(3 \mid s\) then \(s \equiv 3 \pmod 6\) is a smaller index, \(V_s\) is even so \(V_s^2 + 1\) is odd, and the inductive valuation of \(U_s\) is 1.

Second, \(v_2(V_{3s}) = 2\) for every odd \(s\). The seed is \(V_3 = k(k^2 + 3)\) with \(v_2(k^2 + 3) = 2\), because \(k^2 + 3 = 4\bigl(c(c+1) + 1\bigr)\) and \(c(c+1) + 1\) is odd. The tripling formula gives \(V_{3s} = V_s(V_s^2 + 3)\). If \(3 \nmid s\) then \(V_s\) is odd and \(V_s^2 + 3 \equiv 4 \pmod 8\). If \(3 \mid s\) then \(V_s^2 + 3\) is odd and \(v_2(V_{3s}) = v_2(V_s)\), which is 2 by induction on the smaller index \(s \equiv 3 \pmod 6\).

Third, \(v_2(V_{3s \cdot 2^j}) = 1\) for every \(j \ge 1\). For \(j = 1\) the index \(3s\) is odd, so \(V_{6s} = V_{3s}^2 + 2\). The square has valuation 4 and the sum has valuation 1. For \(j \ge 2\) the previous index is even and already of valuation 1, so \(V_{2r} = V_r^2 - 2 \equiv 2 \pmod 4\).

Let \(t = 2^a s\) with \(s\) odd, and set \(n = 3t\). If \(a = 0\) then \(n\) is odd and \(n \equiv 3 \pmod 6\), so \(g_n = 2\). If \(a = 1\) then \(n = 6s \equiv 2 \pmod 4\), so \(g_n = V_{3s}\) and \(v_2(g_n) = 2\). If \(a \ge 2\) then \(g_n = U_{n/2}\) and

\[
U_{3 \cdot 2^{a-1} \cdot s} = U_{3s} \prod_{j=0}^{a-2} V_{3s \cdot 2^j}.
\]

The valuations are \(1 + 2 + (a - 2) = a + 1\).

**Off the multiples of \(\tau\).** Theorem A2 at modulus 2 says that \(2 \mid g_n\) if and only if \(\tau \mid n\).

The odd factor \(s\) is already inside the lemmas above. Equivalently, the pure power satisfies \(\alpha^{\tau 2^a} = 1 + 2^{v_2(g_\tau)+a} u\) in \(\mathbb{Z}[\alpha]\) with the content of \(u\) odd, and an odd exponent preserves that content valuation: in the basis \(\{1, \alpha\}\),

\[
(1 + 2^w u)^s = 1 + 2^w(su + 2^w \eta),
\]

every term of degree \(\ge 2\) in the binomial expansion is divisible by \(2^{2w}\), and multiplication of both coefficients by the odd integer \(s\) keeps the content odd.

The lab still records the rectangle search: no failure for \(k = 1,\ldots,20\) and \(\tau t \le 160\) (1330 pairs). An independent integer check of the lemmas in this proof, for \(k \le 60\), odd indices below 80, and the lift for \(t < 120\), also returned no mismatch. The proof does not depend on either search.

## A4. Rotation spectrum

Let \(S_m = \{\, j\theta_k \bmod 1 : 0 \le j < U_m \,\}\) and write \(N = U_m\).

**Theorem A4.** For \(m \ge 2\) the circle is cut by \(S_m\) into exactly two gap lengths:

\[
\theta_k^{m-1}
\quad\text{with multiplicity}\quad
U_m - U_{m-1},
\]
\[
\theta_k^{m-1} + \theta_k^m
\quad\text{with multiplicity}\quad
U_{m-1}.
\]

Let \(0 = x_1 \le \cdots \le x_N < 1\) be the ordered points of \(S_m\). The star discrepancy

\[
D_N^* = \max_{1 \le i \le N} \max\bigl(i/N - x_i,\; x_i - (i-1)/N\bigr)
\]

equals \(1/U_m\) when \(m\) is odd, and equals

\[
\frac{1 + (U_m - 1)\,\theta_k^m}{U_m}
\]

when \(m\) is even.

This is the constant-quotient case of the three-gap theorem of Sós and Świerczkowski, together with the star-discrepancy formula for that case (Ramshaw, 1981). Grade N0.

**Proof.** The relation \(\theta^2 = 1 - k\theta\) gives the powers of \(\theta\) in the basis \(\{1, \theta\}\). By induction on \(m\),

\[
\theta U_m - U_{m-1} = (-1)^{m-1} \theta^m.
\]

(The step \(m = 1\) is \(\theta = \theta\). The inductive step is the common recurrence.) Dividing the Binet form of \(\alpha^m\) by \(\alpha^m\) also gives the partition-of-unity identity

\[
U_m \theta^{m-1} + U_{m-1} \theta^m = 1,
\]

so \(U_m \theta^m < \theta < 1\). In particular, for \(0 \le j < N\),

\[
\frac{j\,\theta^m}{N} < \frac{1}{N}.
\]

Cassini at index \(m - 1\) reads \(U_m U_{m-2} - U_{m-1}^2 = (-1)^{m-1}\). Combined with \(\gcd(U_m, U_{m-1}) = 1\), the inverse of \(p = U_{m-1}\) modulo \(N\) is

\[
\pi \equiv
\begin{cases}
N - U_{m-1} & \text{if } m \text{ is odd}, \\
U_{m-1} & \text{if } m \text{ is even}.
\end{cases}
\]

Set \(\varepsilon = \theta^m\) and \(\sigma = (-1)^{m-1}\). Then

\[
\theta = \frac{p}{N} + \sigma\frac{\varepsilon}{N}.
\]

Write \(jp = q_j N + r_j\) with \(0 \le r_j < N\). As \(j\) runs through \(0,\ldots,N-1\), so does \(r_j\). Let \(j(r)\) be the inverse index, \(j(r) \equiv r\pi \pmod{N}\).

If \(m\) is odd then \(\sigma = +1\) and

\[
\{j\theta\} = \frac{r_j}{N} + \frac{j\varepsilon}{N},
\]

which lies in the bin \([r_j/N,\ (r_j+1)/N)\). The geometric order is the order of \(r\). The successive differences of \(j(r)\) are either \(\pi\) or \(\pi - N\), so there are only two gap lengths:

\[
\frac{1 + \pi\varepsilon}{N}, \qquad \frac{1 + \pi\varepsilon}{N} - \varepsilon.
\]

Substituting \(\pi = N - U_{m-1}\) and \(1/N = \theta^{m-1} + U_{m-1}\theta^m/N\) collapses these to \(\theta^{m-1} + \theta^m\) and \(\theta^{m-1}\). The short gap occurs when \(j(r) \ge U_{m-1}\), which is \(U_m - U_{m-1}\) times.

If \(m\) is even then \(\sigma = -1\) and the same perturbation is negative and smaller than \(1/N\), so the point of residue \(r \ge 1\) lies in \(((r-1)/N,\ r/N]\) and the order by \(r\) is unchanged. The two gaps are again \(\theta^{m-1}\) and \(\theta^{m-1} + \theta^m\), with the long gap occurring \(U_{m-1}\) times.

For the discrepancy in the odd case, the point of residue \(r\) is \(r/N + j(r)\varepsilon/N\). Both \(i/N - x_i\) and \(x_i - (i-1)/N\) are at most \(1/N\), and the value \(1/N\) is attained at the origin. For the even case the point is \(r/N - j(r)\varepsilon/N\), the second deviation is nonpositive, and the first deviation attains

\[
\frac{1}{N} + \frac{(N-1)\varepsilon}{N}.
\]

The lab compares the gap multiset and this discrepancy, by exact ordering in \(\mathbb{Q}(\sqrt{\Delta})\), for every window with \(k \le 6\) and \(U_m \le 180\) (29 windows).

The constant partial quotient means the Gauss map fixes \(\theta_k\): \(1/\theta_k = k + \theta_k\). That is the renormalisation. It is the reason the gaps at level \(m\) are the two monomials \(\theta^{m-1}\) and \(\theta^{m-1}+\theta^m\), not a special property of clocks.

One negative statement belongs here. Digit strings \(N = \sum d_j U_j\) with \(0 \le d_j \le k\) and with \(d_j = k\) forcing \(d_{j-1} = 0\) are not unique. For \(k = 1\),

\[
3 = U_4 = U_3 + U_1,
\]

and both strings satisfy the local rule because \(U_1 = U_2 = 1\). A unique metallic numeration needs the greedy place, or the classical indexing that does not use both unit places. The lab records this collision.

Along the convergents, \(\|U_m \theta_k\| = \theta_k^m\), so

\[
\liminf_{q \to \infty} q\,\|q\theta_k\| = \frac{1}{\sqrt{k^2 + 4}}.
\]

Hurwitz says the largest possible liminf is \(1/\sqrt{5}\), attained at \(k = 1\) and its modular images. Larger \(k\) is a worse constant. Every quadratic irrational has a periodic continued fraction, so every quadratic irrational is badly approximable. Metallic means are the period-1 slice of that class, not a class that beats the other quadratics.

## B. Impulsive return map

Fix rationals \(\beta, w, \alpha\) with \(0 < \beta \le w \le 1\) and \(\alpha \in [0, 1)\). On the circle,

\[
f(x) =
\begin{cases}
1 - x/w & \text{if } 0 \le x < w, \\
0 & \text{if } w \le x < 1,
\end{cases}
\qquad
T_\alpha(x) = x + \alpha + \beta f(x) \bmod 1.
\]

The derivative is \(1 - \beta/w \in [0, 1)\) on the window and \(1\) off it. Any cycle that hits the window at least once is attracting. The itinerary and the integer unwinds are constant on each tongue, so the fixed-point equation is linear over \(\mathbb{Q}\) and the tongue is a rational interval.

**Theorem B1.** For \(0 < \beta \le w \le 1\), the period-1 lock of winding 1 is exactly the half-open interval \([1 - \beta,\ 1)\). Its fixed point

\[
x = w(\alpha + \beta - 1)/\beta
\]

lies in \([0, w)\), and the tongue width is \(\beta\), independent of \(w\).

The interval is the solution set of one linear equation. Grade N0.

If \(w = 1\) the complementary piece is empty, and the same algebra still gives this fixed point.

**Proof.** A fixed point in the window of winding \(s = 1\) solves

\[
x = x\bigl(1 - \beta/w\bigr) + \alpha + \beta - 1,
\]

hence \(x = w(\alpha + \beta - 1)/\beta\). The condition \(0 \le x < w\) is \(1 - \beta \le \alpha < 1\). The raw advance is then \(x + 1\), so the unwind is 1 and the point returns. There is no period-1 point off the window for \(\alpha \in (0, 1)\), because that piece is a pure translation by \(\alpha\).

The lab uses \(\beta = 1/5\), \(w = 1/2\), and recomputes every attracting itinerary of period at most 4 (32 tongues). Each tongue is replayed at its midpoint by the piecewise map. The merged components are

\[
[17/90,\ 2/9),\ 
[17/65,\ 4/13),\ 
[2/5,\ 1/2),\ 
[32/55,\ 7/11),\ 
[47/70,\ 41/58),\ 
[4/5,\ 1).
\]

Their total length is \(204437/435435\).

Membership at these parameters:

| frequency | in some tongue of period \(\le 4\) |
| --- | --- |
| \(\theta_1, \theta_2, \theta_3, \theta_5\) | yes |
| \(\theta_4, \theta_7\) | no |
| \(1/2,\ 1/3,\ 2/3,\ 3/4\) | no |
| \(1/5,\ 3/5,\ 5/6,\ 9/10\) | yes |

So the golden, silver, and bronze reciprocals fall into low-period tongues, while four low-order rationals do not. Raising the coupling to \(\beta = 1/2\) makes the period-1 tongue \([1/2,\ 1)\). Then \(\theta_1 > 1/2\) locks and \(\theta_k < 1/2\) for every \(k \ge 2\) stays out of that tongue. Golden locks sooner than silver because \(\theta_1\) is the largest metallic reciprocal, not because of a resistance principle.

Mean impulse is not a metallic invariant. On a locked cycle the mean dissipation per step equals the mean of the impulse \(f\), once a linear damper \(e \mapsto \lambda e + \iota f(x)\) has reached steady state: input and dissipation match. At \(\alpha = 9/10\), on the period-1 cycle, that mean is \(1/2\). At the midpoint of a period-2 tongue it is \(1/4\).

If \(\beta = 0\), then \(T\) is rotation by \(\alpha\). For every irrational \(\alpha\), Weyl equidistribution gives

\[
\lim_{N \to \infty} \frac{1}{N}\sum_{j=0}^{N-1} f(\{j\alpha\}) = \int_0^1 f = \frac{w}{2}.
\]

The integral at \(w = 1/2\) is \(1/4\). The rational orbit of \(\alpha = 1/2\) visits \(0\) and \(1/2\), where \(f\) is \(1\) and \(0\), so the mean is \(1/2\). Every irrational, metallic or Liouville or otherwise, shares the mean \(w/2\). The rate at which the finite average approaches the integral is bounded by the variation of \(f\) times the star discrepancy. That rate is classical uniform distribution, and the best extreme constant sits at the golden ratio by Hurwitz. It is not a new dissipation law, and it does not separate metallic means from other badly approximable numbers.

## C. Symplectic Euler

On the harmonic oscillator, one step of size \(h \in \mathbb{Q}\) is

\[
p' = p - h q, \qquad q' = q + h p'.
\]

The linear part is

\[
M(h) =
\begin{pmatrix}
1 - h^2 & h \\
-h & 1
\end{pmatrix},
\qquad \det M(h) = 1,\quad \operatorname{tr} M(h) = 2 - h^2.
\]

**Theorem C1.** The quadratic form \(I(q, p) = q^2 - h\, qp + p^2\) is invariant. Starting from \((q, p) = (1, 0)\), so that \(I = 1\) and \(H = (q^2 + p^2)/2 = 1/2\), the free orbit satisfies

\[
\frac{1}{2 + h} \le H \le \frac{1}{2 - h}
\]

whenever \(0 < h < 2\). Both endpoints are attained on the real conic \(I = 1\). The sharp deviation from \(1/2\) is

\[
\frac{h}{2(2 - h)}.
\]

**Proof.** Substitute \(q' = (1 - h^2)q + hp\) and \(p' = -hq + p\) into \(I\). The difference \(I(q', p') - I(q, p)\) is an element of \(\mathbb{Q}[h, q, p]\). Exact coefficient arithmetic reduces it to the zero polynomial. The lab repeats that reduction.

On the compact conic \(I = 1\) (positive definite for \(|h| < 2\)), the critical points of \(H = (1 + h\, qp)/2\) satisfy the Lagrange condition. They are the pairs with \(q = p\) and with \(q = -p\). The constraint then forces

\[
qp \in \Bigl\{ -\frac{1}{2 + h},\ \frac{1}{2 - h} \Bigr\},
\]

and the two values of \(H\) are \(1/(2 + h)\) and \(1/(2 - h)\). The larger deviation from \(1/2\) is \(h / (2(2 - h))\).

**Theorem C2.** At \(h = 1\), \(M^3 = -I\) and \(M^6 = I\). A kick that adds \(\kappa\) inside the first momentum update, repeated every 6 steps, acts on \((1, 0)\) by

\[
(q_n, p_n) = (1,\ n\kappa)
\]

after \(n\) periods. The energy is exactly

\[
H_n = \frac{1}{2} + \frac{n^2 \kappa^2}{2}.
\]

For \(\kappa = 1/5\) this is \(1/2 + n^2/50\).

**Proof.** \(M(1) = \begin{pmatrix} 0 & 1 \\ -1 & 1 \end{pmatrix}\). Then

\[
M^2 = \begin{pmatrix} -1 & 1 \\ -1 & 0 \end{pmatrix}, \qquad M^3 = -I, \qquad M^6 = I.
\]

A kicked step at \(h = 1\) is the affine map \(X \mapsto MX + (\kappa, \kappa)\). Over one period only the first step is kicked, so the translation is \(M^5(\kappa, \kappa)\). Since \(M^5 = -M^2\),

\[
-M^2 \begin{pmatrix} \kappa \\ \kappa \end{pmatrix} = \begin{pmatrix} 0 \\ \kappa \end{pmatrix}.
\]

Adding that vector \(n\) times to \((1, 0)\) gives the orbit and the energy.

**Comparison, same mean step \(h = 1/5\), sixteen steps, start \((1, 0)\).** The uniform band has deviation bound \(1/18\). The uniform schedule stays inside it. The two alternating schedules

\[
\frac{2}{13},\ \frac{16}{65}
\qquad\text{and}\qquad
\frac{8}{55},\ \frac{14}{55}
\]

both have mean \(1/5\). The first ratio is \(8/5 = U_6(1)/U_5(1)\), a golden convergent. The second ratio is \(7/4\), a convergent of \(\sqrt{3}\), which is not a metallic mean of this family. Both leave the uniform band. The lab compares the exact maxima with \(1/18\).

A non-metallic control also removes the resonant drift. Alternating steps \(3/4\) and \(5/4\), six of them, have monodromy determinant 1 and trace

\[
\frac{32786593}{16777216},
\]

which lies strictly between \(-2\) and \(2\). The eigenvalues of \(\lambda^2 - (\operatorname{tr})\lambda + 1\) then lie on the circle and are not \(1\). The affine period map has a unique fixed point, and orbits of that map stay bounded. The resonant uniform step is the schedule that drifts. Avoiding it is ordinary Floquet theory for a periodic product of symplectic matrices. Badly approximable ratios, metallic or not, are a sufficient Diophantine way to stay off low-order resonances. They are not a necessary one: the rational pair \((3/4,\ 5/4)\) already does it.

## Verdicts

| claim | result | novelty |
| --- | --- | --- |
| Closed form of \(g_n(k)\) | proved, Theorem A1 | N0, Lucas content; same piecewise rule as the earlier return grid |
| \(m \mid g_n\) iff \(\pi_k(m) \mid n\) | proved, Theorem A2 | N0 |
| Odd-prime lifting of \(v_p(g_n)\) | proved, Theorem A3 | N0 |
| 2-adic lifting | proved, Theorem A3b | N0, Lucas lifting-the-exponent at \(p = 2\) |
| Two gaps and \(D_N^*\) at \(N = U_m\) | proved, Theorem A4 | N0, Sós–Świerczkowski and Ramshaw 1981 |
| Unique digits on all \(U_j\) with the local rule | false, \(3 = U_4 = U_3 + U_1\) at \(k = 1\) | negative |
| Period-1 tongue has width \(\beta\) | proved, Theorem B1 | N0, one linear equation |
| Metallic ratios resist low-period locks | false at \(\beta = 1/5\), \(w = 1/2\), period \(\le 4\) | kill |
| Golden resists the wide tongue better than silver | false at \(\beta = 1/2\): \(\theta_1\) locks, \(\theta_{k \ge 2}\) does not | kill |
| Metallic mean impulse beats other irrationals | false for \(\beta = 0\): the mean is \(w/2\) for every irrational | kill |
| Metallic adaptive steps beat uniform symplectic energy | false: uniform has the sharp band; both tested variable schedules leave it | kill |
| Metallic steps are required to kill resonant drift | false: trace of the \((3/4,\ 5/4)\) monodromy is inside \((-2, 2)\) | standard Floquet |

There is no N2 theorem in this file. The metallic-clock track is closed: every positive statement is N0, and every metallic-advantage slogan in the table is false.

## Scope, not open conjectures

Theorem A3b closes the 2-adic line for every \(k \ge 1\) and every \(t \ge 1\).

Theorem A4 is stated only at the convergent windows \(N = U_m\). Off those windows the three-gap theorem allows three lengths for every irrational, metallic or not.

The tongue census stops at period 4. Periods 5 and 6, in an earlier enumeration with the same solver, still lock \(\theta_1, \theta_2, \theta_3\) and still leave \(1/2,\ 1/3,\ 2/3,\ 3/4\) unlocked. An independent solver should rebuild the intervals from the piecewise map rather than from this file.

The energy comparison uses sixteen steps and two explicit ratios. A schedule whose steps stay closer to \(1/5\) can have a smaller excess. It still does not inherit the invariant \(I\) of the constant step \(h = 1/5\), so it is not bounded by Theorem C1.

## Receipt

```
python3 -I -B metallic_escapement_lab.py
python3 -I -O -B metallic_escapement_lab.py
python3 -I -B -W error metallic_escapement_lab.py
```

The three runs exit 0, write the same 1099 bytes, and write no warnings. The source has no bare `assert`. Its SHA-256 is `15701b5737ecd0e7c014eb9d2dfd2787605db62dd970b808172486895bdff364`.
