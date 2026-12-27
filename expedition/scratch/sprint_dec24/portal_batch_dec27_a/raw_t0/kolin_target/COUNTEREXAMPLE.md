# Disproof of Ben-Aroya–Ta-Shma (*Theory of Computing* 2013, Remark 4.3)

**Target:** `targets/ben-aroya-ta-shma-toc2013.v009a005-high-dim-divisor-bound/`  
**Source:** Avraham Ben-Aroya and Amnon Ta-Shma, *"Constructing Small-Bias Sets from Algebraic-Geometric Codes"*, *Theory of Computing*, Vol. **9** (5), 2013, pp. 253–272, Remark 4.3, p. 266 (`doi:10.4086/toc.2013.v009a005`).  
**Outcome:** **DISPROVED (NO).**

---

## 1. Statement Disproved

Lemma 4.2 of the paper (attributed to Henning Stichtenoth) proves that for any function field $F/\mathbb{F}_q$ and any divisor $G \in \mathcal{D}_F$ with $\dim(G) > 1$,
$$N(F) \le \deg(G) \cdot (q + 1),$$
where $N(F)$ is the number of places of degree $1$ (rational places) of $F/\mathbb{F}_q$. Remark 4.3 asks:

> "Lemma 4.2 only uses the fact that $G$ is non-trivial. We wonder if one can strengthen the lemma for divisors $G$ of high dimension. In particular, is it true that if $\dim(G) > \ell$ then
> $$N(F) \le \frac{\deg(G) \cdot (q + 1)}{f(\ell)}$$
> for some function $f$ that goes to infinity with $\ell$?"

We prove that the answer is **NO**, even under the strongest auxiliary conditions appearing in §4 of the paper ($\deg(G) < g(F)$, $\operatorname{Closure}(\mathcal{L}(G)) = F$, $G \ge 0$ supported at a single rational place disjoint from an evaluation set $Y$ of size $N(F) - 1$, and even if $f$ is allowed to depend arbitrarily on $q$).

---

## 2. Main Theorem

**Theorem 1 (Disproof of Remark 4.3).**  
Let $q = 16$. For every integer $\ell \ge 1$, there exists a global algebraic function field $F/\mathbb{F}_{16}$ (with $\mathbb{F}_{16}$ as its full constant field) of genus $g(F)$ and an effective divisor $G \in \mathcal{D}_F$ such that:
1. $\dim_F(G) > \ell$;
2. $0 < \deg(G) < g(F)$ (indeed $\deg(G) = 8g_m + 5$ and $g(F) = 16g_m + 6$ for an integer $g_m \ge \max(\ell, 225)$);
3. $\operatorname{Closure}(\mathcal{L}_F(G)) = F$;
4. $G$ is supported at a single rational place $\tilde{P}_0$, disjoint from a set $Y$ of $N(F) - 1 \ge 12 g_m$ rational places; and
5. $N(F) > |Y| > \dfrac{\deg(G) \cdot (q + 1)}{12}$.

Consequently, there is **no** function $f : \mathbb{N} \to (0, \infty)$ (not even one depending on $q$) with $\lim_{\ell \to \infty} f(\ell) = \infty$ such that $N(F) \le \deg(G)(q + 1)/f(\ell)$ holds for all $F/\mathbb{F}_q$ and $G \in \mathcal{D}_F$ with $\dim(G) > \ell$ (any such $f$ must satisfy $f(\ell) < 12$ for every $\ell \ge 1$ at $q = 16$).

**Theorem 2 (All Square Prime Powers $q = r^2 \ge 4$ and Arbitrarily Small $\deg(G)/N(F)$).**  
For every prime power $r \ge 2$ and $q = r^2$, for every integer $\ell \ge 1$, there exists $F_m/\mathbb{F}_{r^2}$ (with full constant field $\mathbb{F}_{r^2}$) and an effective divisor $G = (2g_m + 1) P_0 \in \mathcal{D}_{F_m}$ with $\dim(G) = g_m + 2 > \ell$, $\operatorname{Closure}(\mathcal{L}(G)) = F_m$, and
$$N(F_m) > \frac{\deg(G) \cdot (q + 1)}{3(r^2 + 1)/(r - 1)}.$$
Moreover, for any fixed $\varepsilon \in (0, 1)$, choosing a prime power $r \ge 2$ with $\frac{2}{r - 1} \le \varepsilon$ and taking $G = (g_m + \ell) P_0$ on $F_m/\mathbb{F}_{r^2}$ with $g_m \ge \ell$ yields $\dim(G) \ge \ell + 1 > \ell$, $\deg(G)/N(F_m) < \frac{2}{r - 1} \le \varepsilon$, and
$$N(F_m) > \frac{\deg(G) \cdot (q + 1)}{2(r^2 + 1)/(r - 1)},$$
with denominator independent of $\ell$. (And for $r \ge 3$, $N(F_m) > (r - 1) g_m \ge 2g_m$, so $G$ is disjoint from $N(F_m) - 1 > \deg(G)$ rational places when $g_m > \ell$.)

---

## 3. Preliminaries: The Second Garcia–Stichtenoth Tower

Let $r \ge 2$ be a prime power and $q = r^2$. Consider the second Garcia–Stichtenoth tower $T_2 = (F_1 \subset F_2 \subset \cdots)$ over $\mathbb{F}_{r^2}$ (Garcia–Stichtenoth, *J. Number Theory* **61** (1996), 248–273):
$$F_1 = \mathbb{F}_{r^2}(x_1), \qquad F_{m+1} = F_m(x_{m+1}), \qquad x_{m+1}^r + x_{m+1} = \frac{x_m^r}{x_m^{r-1} + 1} \quad (m \ge 1).$$

**Lemma 1 (Parameters of $T_2$).**  
For every $m \ge 1$, $\mathbb{F}_{r^2}$ is the full constant field of $F_m$, $[F_{m+1} : F_m] = r$, there is a unique rational place $P_\infty^{(m)} \in \mathbb{P}_{F_m}$ lying over the pole $P_\infty$ of $x_1$ (with $v_{P_\infty^{(m)}}(x_m) = -1$ and $e(P_\infty^{(m)} \mid P_\infty^{(m-1)}) = r$), and:
1. *(Rational places)* $N(F_m) \ge (r^2 - r) r^{m-1} + 1 = (r - 1) r^m + 1$.
2. *(Genus, Garcia–Stichtenoth 1996)* For every even $m \ge 2$, $g(F_m) = (r^{m/2} - 1)^2 < r^m$; for every odd $m \ge 1$, $g(F_m) = (r^{(m-1)/2} - 1)(r^{(m+1)/2} - 1) < r^m$.

*Proof of (1) and constant-field/pole properties (self-contained).*  
Define $\Omega := \{\alpha \in \mathbb{F}_{r^2} : \alpha^r + \alpha \ne 0\}$. Because $\operatorname{Tr}_{\mathbb{F}_{r^2}/\mathbb{F}_r}(T) = T^r + T$ is a surjective $\mathbb{F}_r$-linear map $\mathbb{F}_{r^2} \to \mathbb{F}_r$ with kernel of size $r$, we have $|\Omega| = r^2 - r$. For any $\alpha \in \Omega$, we have $\alpha \ne 0$ and $\alpha^{r-1} + 1 = (\alpha^r + \alpha)/\alpha \ne 0$. Let $c := \alpha^r / (\alpha^{r-1} + 1) \in \mathbb{F}_{r^2}$. Then $c \ne 0$, and using $\alpha^{r^2} = \alpha$,
$$c^r = \frac{\alpha^{r^2}}{(\alpha^{r-1} + 1)^r} = \frac{\alpha}{\alpha^{1 - r} + 1} = \frac{\alpha^r}{\alpha + \alpha^r} \cdot \alpha = \frac{\alpha^r}{\alpha^{r-1} + 1} = c.$$
Hence $c \in \mathbb{F}_r \setminus \{0\}$. Since $\operatorname{Tr}_{\mathbb{F}_{r^2}/\mathbb{F}_r}$ is surjective with $r$-element fibers and $\frac{d}{dT}(T^r + T - c) = 1 \ne 0$, the polynomial $T^r + T - c$ splits into $r$ distinct linear factors over $\mathbb{F}_{r^2}$; every root $\beta$ satisfies $\beta^r + \beta = c \ne 0$ and hence lies in $\Omega$.

For $m = 1$, $F_1 = \mathbb{F}_{r^2}(x_1)$ has $|\Omega| = r^2 - r$ rational places with $x_1(P) \in \Omega$, plus $P_\infty^{(1)} = P_\infty$ with $v_{P_\infty}(x_1) = -1$. Inductively, assume $F_m$ has full constant field $\mathbb{F}_{r^2}$, at least $(r^2 - r) r^{m-1}$ rational places $P$ with $x_m(P) \in \Omega$, and a rational place $P_\infty^{(m)}$ with $v_{P_\infty^{(m)}}(x_m) = -1$.
- At $P_\infty^{(m)}$, $v_{P_\infty^{(m)}}(x_m^r / (x_m^{r-1} + 1)) = -r - (-(r - 1)) = -1$. The polynomial $T^r + T - u_m$ (with $u_m = x_m^r/(x_m^{r-1}+1)$) has derivative $1 \ne 0$, hence is separable, and thus $F_{m+1}/F_m$ is separable of degree at most $r$. If $P_\infty^{(m+1)} \mid P_\infty^{(m)}$ is any place above $P_\infty^{(m)}$ with ramification index $e$ and inertia degree $f$, then $v_{P_\infty^{(m+1)}}(x_{m+1}) < 0$ implies $r \cdot v_{P_\infty^{(m+1)}}(x_{m+1}) = v_{P_\infty^{(m+1)}}(x_{m+1}^r + x_{m+1}) = -e$, forcing $r \mid e$. By the fundamental equality $\sum_{P' \mid P_\infty^{(m)}} e(P' \mid P_\infty^{(m)}) f(P' \mid P_\infty^{(m)}) = [F_{m+1} : F_m] \le r$, we obtain $[F_{m+1} : F_m] = r$, $P_\infty^{(m+1)}$ is the unique place above $P_\infty^{(m)}$ with $e(P_\infty^{(m+1)} \mid P_\infty^{(m)}) = r$ and $f(P_\infty^{(m+1)} \mid P_\infty^{(m)}) = 1$ (so $\deg(P_\infty^{(m+1)}) = 1$, forcing the full constant field of $F_{m+1}$ to equal $\mathbb{F}_{r^2}$ since it embeds into the residue field of $P_\infty^{(m+1)}$), and $v_{P_\infty^{(m+1)}}(x_{m+1}) = -1$.
- At each rational place $P$ of $F_m$ with $x_m(P) = \alpha \in \Omega$, we have $u_m \in \mathcal{O}_P$ and $T^r + T - u_m \equiv T^r + T - c \pmod{P}$, which splits into $r$ distinct linear factors over $\mathbb{F}_{r^2}$ with all roots in $\Omega$. By Kummer's theorem (Stichtenoth, *Algebraic Function Fields and Codes*, 1993, Thm. III.3.7 — ref. `[8]` of `v009a005`), $P$ splits completely into $r$ distinct rational places $Q$ of $F_{m+1}$, each with $x_{m+1}(Q) \in \Omega$.

Thus $F_{m+1}$ has at least $(r^2 - r) r^m$ rational places with $x_{m+1} \in \Omega$, plus $P_\infty^{(m+1)}$ (distinct since $v_{P_\infty^{(m+1)}}(x_{m+1}) = -1 < 0$), proving (1). Part (2) is the exact genus theorem of Garcia–Stichtenoth (1996, *J. Number Theory* **61**, 248–273), and clearly $(r^{m/2} - 1)^2 = r^m - 2 r^{m/2} + 1 < r^m$ and $(r^{(m-1)/2} - 1)(r^{(m+1)/2} - 1) = r^m - r^{(m+1)/2} - r^{(m-1)/2} + 1 < r^m$ for all $m \ge 1$. $\square$

*(Remark on characteristic: the argument above works for every prime power $r$, including odd $r$ where $\operatorname{Tr}(T) = T^r + T$ still maps $\mathbb{F}_{r^2} \to \mathbb{F}_r$ surjectively with $r$-element kernel $\{\gamma \in \mathbb{F}_{r^2} : \gamma^r = -\gamma\}$! In fact, in Theorem 1 we specialize to $r = 4$, $q = 16$, characteristic $2$, where $T^4 + T = \operatorname{Tr}_{\mathbb{F}_{16}/\mathbb{F}_4}(T)$ and we explicitly factor the extension into two standard degree-$2$ Artin–Schreier steps.)*

---

## 4. Proof of Theorem 1 ($q = 16$, $\deg(G) < g(F)$, $\operatorname{Closure}(\mathcal{L}(G)) = F$)

Fix $r = 4$, $q = 16$ (characteristic $p = 2$). Given any integer $\ell \ge 1$, choose an even integer $m \ge 4$ large enough that
$$g_m := g(F_m) = (2^m - 1)^2 \ge \ell.$$
Since $m \ge 4$, we have $g_m \ge (2^4 - 1)^2 = 225$. Let $P_0 := P_\infty^{(m)} \in \mathbb{P}_{F_m}$. By Lemma 1(1)–(2),
$$N(F_m) - 1 \ge 3 \cdot 4^m = 3 (2^m)^2 > 3 (2^m - 1)^2 = 3 g_m.$$
Set $S := 3 g_m$, and pick $S$ distinct rational places $Q_1, \dots, Q_S \in \mathbb{P}_{F_m} \setminus \{P_0\}$. Set
$$t := 8 g_m + 5,$$
which is odd ($2 \nmid t$).

**Step 1 (Auxiliary function $h \in F_m$).**  
Consider the divisors on $F_m$:
$$D_1 := (t - 1) P_0 - \sum_{i=1}^S Q_i, \qquad D_2 := t P_0 - \sum_{i=1}^S Q_i.$$
We have $\deg(D_1) = (8 g_m + 4) - 3 g_m = 5 g_m + 4 > 2 g_m - 2$ and $\deg(D_2) = \deg(D_1) + 1$. By the Riemann–Roch theorem (Theorem 3.5 of `v009a005`),
$$\dim_{F_m}(D_2) = \deg(D_2) - g_m + 1 = \dim_{F_m}(D_1) + 1.$$
Pick any $h \in \mathcal{L}_{F_m}(D_2) \setminus \mathcal{L}_{F_m}(D_1)$. Then:
- $v_{P_0}(h) = -t$ (negative and odd);
- $v_R(h) \ge 0$ for every place $R \in \mathbb{P}_{F_m} \setminus \{P_0\}$; and
- $v_{Q_i}(h) \ge 1$ (so $h(Q_i) = 0$) for every $i \in \{1, \dots, S\}$.

**Step 2 (Two iterated degree-$2$ Artin–Schreier extensions).**  
We apply Stichtenoth's standard Artin–Schreier theorem (ref. `[8]`, Prop. III.7.8) and Kummer's theorem (ref. `[8]`, Thm. III.3.7) twice in characteristic $2$.

1. *First extension $K := F_m(w)$ with $w^2 + w = h$.*  
   For every $u \in F_m$ with $v_{P_0}(u) < 0$, $v_{P_0}(u^2 + u) = 2 v_{P_0}(u)$ is even, whereas $v_{P_0}(h) = -t$ is odd; thus $h \ne u^2 + u$ for all $u \in F_m$, so $T^2 + T - h$ is irreducible over $F_m$ and $[K : F_m] = 2$. By Prop. III.7.8:
   - $P_0$ is totally ramified with a unique place $P_1 \mid P_0$, $e(P_1 \mid P_0) = 2$, $\deg(P_1) = 1$, and different exponent $d(P_1 \mid P_0) = (2 - 1)(t + 1) = t + 1$.
   - Since $e(P_1 \mid P_0) = 2 = [K : F_m]$, we have $f(P_1 \mid P_0) = 1$ and $\deg(P_1) = 1$, so the full constant field of $K$ is still $\mathbb{F}_{16}$.
   - No place $R \in \mathbb{P}_{F_m} \setminus \{P_0\}$ ramifies in $K/F_m$ (as $v_R(h) \ge 0$).
   - By the Hurwitz genus formula, $2g(K) - 2 = 2(2g_m - 2) + (t + 1) = 4g_m + t - 3$.
   - At $P_1$, $v_{P_1}(w^2 + w) = v_{P_1}(h) = 2 v_{P_0}(h) = -2t < 0$, forcing $v_{P_1}(w) < 0$ and $2 v_{P_1}(w) = -2t$, i.e., $v_{P_1}(w) = -t$ (odd). At every $R' \in \mathbb{P}_K \setminus \{P_1\}$, $v_{R'}(h) \ge 0$ forces $v_{R'}(w) \ge 0$ (else $v_{R'}(h) = 2 v_{R'}(w) < 0$).
   - At each $Q_i$ ($1 \le i \le S$), $T^2 + T - h \equiv T(T + 1) \pmod{Q_i}$ splits into $2$ distinct linear factors over $\mathbb{F}_{16}$. By Kummer's theorem, $Q_i$ splits into $2$ distinct rational places $Q_{i,0}, Q_{i,1} \in \mathbb{P}_K$ with $w(Q_{i,0}) = 0$ and $w(Q_{i,1}) = 1$.

2. *Second extension $F := K(z)$ with $z^2 + z = w$.*  
   Since $v_{P_1}(w) = -t$ is odd and $v_{R'}(w) \ge 0$ for all $R' \in \mathbb{P}_K \setminus \{P_1\}$, the exact same application of Prop. III.7.8 yields:
   - $[F : K] = 2$ (hence $[F : F_m] = 4$), and $\mathbb{F}_{16}$ is the full constant field of $F$.
   - $P_1$ is totally ramified with a unique place $\tilde{P}_0 \mid P_1$, $e(\tilde{P}_0 \mid P_1) = 2$ (hence $e(\tilde{P}_0 \mid P_0) = 4$), $\deg(\tilde{P}_0) = 1$, and $d(\tilde{P}_0 \mid P_1) = t + 1$; no other place of $K$ ramifies in $F/K$.
   - By the Hurwitz genus formula,
     $$2g(F) - 2 = 2(2g(K) - 2) + (t + 1) = 2(4g_m + t - 3) + (t + 1) = 8g_m + 3t - 5.$$
     Substituting $t = 8g_m + 5$ gives $2g(F) - 2 = 32g_m + 10$, hence
     $$g(F) = 16g_m + 6.$$
   - At $\tilde{P}_0$, $2 v_{\tilde{P}_0}(z) = v_{\tilde{P}_0}(w) = -2t$, so $v_{\tilde{P}_0}(z) = -t$; at every $U \in \mathbb{P}_F \setminus \{\tilde{P}_0\}$, $v_U(w) \ge 0$ forces $v_U(z) \ge 0$. Thus $(z)_\infty = t \tilde{P}_0$.
   - Fix $\mathbb{F}_4 = \{0, 1, \omega, \omega^2\} \subset \mathbb{F}_{16}$ where $\omega^2 + \omega + 1 = 0$. At each $Q_{i,0}$ ($w(Q_{i,0}) = 0$), $T^2 + T \equiv T(T + 1)$ has distinct roots $0, 1 \in \mathbb{F}_{16}$; at each $Q_{i,1}$ ($w(Q_{i,1}) = 1$), $T^2 + T + 1 \equiv (T + \omega)(T + \omega^2)$ has distinct roots $\omega, \omega^2 \in \mathbb{F}_{16}$. By Kummer's theorem, each $Q_{i,0}$ and $Q_{i,1}$ splits into $2$ distinct rational places of $F$. Since the places $Q_{i,b}$ lie over distinct places $Q_i \ne P_0$, all $4S$ resulting rational places form a set $Y \subseteq \mathbb{P}_F \setminus \{\tilde{P}_0\}$ of size
     $$|Y| = 4S = 12 g_m, \qquad N(F) \ge |Y| + 1 = 12 g_m + 1.$$

**Step 3 (Divisor $G$ and verification of properties (1)–(5)).**  
Set $G := t \tilde{P}_0 = (8 g_m + 5) \tilde{P}_0 \in \mathcal{D}_F$.
- *Property (4):* $G \ge 0$ is supported solely at $\tilde{P}_0 \notin Y$, with $|Y| = 12 g_m$ and $N(F) \ge 12 g_m + 1$.
- *Property (2):* $0 < \deg(G) = 8 g_m + 5 < 16 g_m + 6 = g(F)$.
- *Property (1):* Let $G_0 := (2g_m + 1) P_0 \in \mathcal{D}_{F_m}$. Because $\tilde{P}_0$ is the unique place of $F$ above $P_0$ and $e(\tilde{P}_0 \mid P_0) = 4$, we have
  $$\operatorname{Con}_{F/F_m}(G_0) = 4(2g_m + 1) \tilde{P}_0 = (8g_m + 4) \tilde{P}_0 < (8g_m + 5) \tilde{P}_0 = G.$$
  Hence $\mathcal{L}_{F_m}(G_0) \subseteq \mathcal{L}_F(G)$. Since $\deg(G_0) = 2g_m + 1 > 2g_m - 2$, Riemann–Roch gives $\dim_{F_m}(G_0) = (2g_m + 1) - g_m + 1 = g_m + 2$. Moreover, $z \in \mathcal{L}_F(G) \setminus F_m$ (as $(z)_\infty = t \tilde{P}_0$ and $[F_m(z) : F_m] = 4$), so
  $$\dim_F(G) \ge g_m + 3 > g_m \ge \ell.$$
- *Property (3):* First, we prove $\operatorname{Closure}(\mathcal{L}_{F_m}(G_0)) = F_m$. Set $E := \operatorname{Closure}(\mathcal{L}_{F_m}(G_0)) \subseteq F_m$ (the minimal subfield of $F_m$ containing $\mathbb{F}_{16}$ and $\mathcal{L}_{F_m}(G_0)$). Since $\dim_{F_m}(G_0) = g_m + 2 > 1$ and $\mathbb{F}_{16}$ is the full constant field of $F_m$, $\mathcal{L}_{F_m}(G_0)$ contains a transcendental element over $\mathbb{F}_{16}$, so $E/\mathbb{F}_{16}$ is a function field with full constant field $\mathbb{F}_{16}$ and finite degree $D := [F_m : E]$. Let $\{s_1, \dots, s_k\}$ ($k = g_m + 2$) be an $\mathbb{F}_{16}$-basis of $\mathcal{L}_{F_m}(G_0)$, and define
  $$G'' := \sum_{P' \in \mathbb{P}_E} \max_{1 \le i \le k}\{-v_{P'}(s_i)\} \cdot P' \in \mathcal{D}_E.$$
  Since $1 \in \mathcal{L}_{F_m}(G_0)$, for every $P' \in \mathbb{P}_E$ writing $1 = \sum c_i s_i$ gives $\min_i v_{P'}(s_i) \le v_{P'}(1) = 0$, hence $\max_i\{-v_{P'}(s_i)\} \ge 0$, so $G'' \ge 0$ and $\deg_E(G'') \ge 0$. Clearly $s_1, \dots, s_k \in \mathcal{L}_E(G'')$ (and each $s_i \ne 0$, so $G''$ is a finite divisor), giving $\dim_E(G'') \ge g_m + 2$. For every $P \in \mathbb{P}_{F_m}$ lying over $P' \in \mathbb{P}_E$, we have $e(P \mid P') \cdot \max_i\{-v_{P'}(s_i)\} = \max_i\{-v_P(s_i)\} \le v_P(G_0)$ because $s_i \in \mathcal{L}_{F_m}(G_0)$; hence $\operatorname{Con}_{F_m/E}(G'') \le G_0$ (as in Claim 4.6 of `v009a005`), so by Cor. III.1.13 of ref. `[8]`,
  $$D \cdot \deg_E(G'') = \deg_{F_m}(\operatorname{Con}_{F_m/E}(G'')) \le \deg_{F_m}(G_0) = 2g_m + 1.$$
  Furthermore, $\dim_E(G'') \le \deg_E(G'') + 1$ for every effective divisor $G'' \ge 0$: writing $G'' = \sum_{j=1}^s P_j'$ with $P_j' \in \mathbb{P}_E$ (not necessarily distinct), $\dim_E(0) = 1$, and for any $A \ge 0$ and $P' \in \mathbb{P}_E$ with local uniformizer $\pi_{P'}$ and $a = v_{P'}(A)$, the $\mathbb{F}_{16}$-linear map $\mathcal{L}_E(A + P') \to \mathcal{O}_{P'}/\mathfrak{m}_{P'}$ given by $u \mapsto (\pi_{P'}^{a+1} u) \bmod \mathfrak{m}_{P'}$ has kernel $\mathcal{L}_E(A)$ and image of dimension at most $\deg(P')$, giving $\dim_E(A + P') \le \dim_E(A) + \deg(P')$; induction on $s$ yields $\dim_E(G'') \le \deg_E(G'') + 1$. Thus
  $$g_m + 2 \le \dim_E(G'') \le \deg_E(G'') + 1 \le \frac{2g_m + 1}{D} + 1 \implies D(g_m + 1) \le 2g_m + 1 < 2(g_m + 1).$$
  Thus $D = 1$, i.e., $E = F_m$. Finally, since $F_m = E \subseteq \operatorname{Closure}(\mathcal{L}_F(G))$ and $z \in \mathcal{L}_F(G)$ with $w = z^2 + z \in F_m(z)$, we have $F = K(z) = F_m(z) \subseteq \operatorname{Closure}(\mathcal{L}_F(G)) \subseteq F$, so $\operatorname{Closure}(\mathcal{L}_F(G)) = F$.
- *Property (5):* Since $q + 1 = 17$ and $g_m \ge 225$,
  $$17 \cdot \deg(G) = 17(8g_m + 5) = 136 g_m + 85 < 144 g_m = 12 \cdot |Y| < 12 \cdot N(F)$$
  (as $8 g_m \ge 1800 > 85$). Thus $N(F) > |Y| > \frac{\deg(G)(q + 1)}{12}$.

This completes the proof of Theorem 1. $\blacksquare$

---

## 5. Proof of Theorem 2 (All Square Prime Powers $q = r^2 \ge 4$ and Small $\deg(G)/N(F)$)

Let $r \ge 2$ be any prime power and $q = r^2$. Given any $\ell \ge 1$, pick even $m \ge 2$ so that $g_m = (r^{m/2} - 1)^2 \ge \ell$. By Lemma 1, $N(F_m) \ge (r - 1) r^m + 1 > (r - 1) g_m + 1$.
1. Setting $G := (2g_m + 1) P_\infty^{(m)}$ gives $\dim_{F_m}(G) = g_m + 2 > \ell$ (by Riemann–Roch), $\operatorname{Closure}(\mathcal{L}_{F_m}(G)) = F_m$ (by the identical Claim 4.6 argument from Step 3, since $D(g_m + 1) \le 2g_m + 1 \implies D = 1$), and (as $g_m \ge 1$)
   $$\deg(G) \cdot (q + 1) = (2g_m + 1)(r^2 + 1) \le 3 g_m (r^2 + 1) < \frac{3(r^2 + 1)}{r - 1} \cdot N(F_m).$$
2. Given any fixed $\varepsilon \in (0, 1)$, choose a prime power $r \ge 2$ with $\frac{2}{r - 1} \le \varepsilon$, and set $G := (g_m + \ell) P_\infty^{(m)}$ for any even $m \ge 2$ with $g_m \ge \ell$. Since $\deg(G) = g_m + \ell \le 2 g_m$, Riemann's inequality ($\dim(G) \ge \deg(G) + 1 - g_m$) yields $\dim_{F_m}(G) \ge \ell + 1 > \ell$; moreover $\deg(G)/N(F_m) < \frac{2g_m}{(r-1)g_m} = \frac{2}{r - 1} \le \varepsilon$, and
   $$\deg(G) \cdot (q + 1) \le 2 g_m (r^2 + 1) < \frac{2(r^2 + 1)}{r - 1} \cdot N(F_m),$$
   whose denominator $\frac{2(r^2 + 1)}{r - 1}$ is independent of $\ell$. (When $r \ge 3$ and $g_m > \ell$, $\deg(G) < 2g_m \le (r - 1) g_m \le N(F_m) - 1$, so $G$ is disjoint from $N(F_m) - 1$ rational places.) $\blacksquare$

---

## 6. Verification Summary

The pure-integer script `verify.py` (zero imports, strictly `+`, `-`, `*`) checks:
1. Exact arithmetic in $\mathbb{F}_{16} = \mathbb{F}_2[a]/(a^4 + a + 1)$: field axioms (multiplicative inverses, subfield $\mathbb{F}_4 = \{0, 1, \omega, \omega^2\}$ with $\omega^2 + \omega + 1 = 0$), exact count $|\Omega| = |\{\alpha \in \mathbb{F}_{16} : \alpha^4 + \alpha \ne 0\}| = 12$, verification that every $\alpha \in \Omega$ has $\alpha \ne 0$, $\alpha^3 + 1 \ne 0$, $c = \alpha^4/(\alpha^3 + 1) \in \mathbb{F}_4 \setminus \{0\}$, and exactly $4$ distinct roots of $T^4 + T = c$ all lying in $\Omega$.
2. Exact Artin–Schreier splitting checks in $\mathbb{F}_{16}$: $T^2 + T = 0$ has exactly $2$ distinct roots $\{0, 1\}$ and $T^2 + T = 1$ has exactly $2$ distinct roots $\{\omega, \omega^2\}$ (yielding all $4$ roots of $T^4 + T = 0$).
3. Exact integer verification of all Theorem 1 inequalities (genus $g_m = (2^m - 1)^2$, $N(F_m) - 1 \ge 3 \cdot 4^m > 3g_m$, $\deg(D_1) = 5g_m + 4 > 2g_m - 2$, Hurwitz genus $g(F) = 16g_m + 6$, $\deg(G) = 8g_m + 5 < g(F)$, $\dim(G) \ge g_m + 3$, Claim 4.6 closure inequality $2(g_m + 1) > 2g_m + 1$, and ratio $17 \deg(G) < 12 |Y| < 12 N(F)$) for even $m \in \{4, 6, 8, 10, 12, 14\}$ (and $17 \deg(G) < 13 N(F)$ at $m = 2$).
4. Exact integer verification of Theorem 2 inequalities for all $r \in \{2, 3, 4, 5, 7, 8, 9, 11, 13, 16\}$ and even $m \in \{2, 4, 6, 8\}$, plus small-$\varepsilon$ checks for $\varepsilon \in \{1/2, 1/4, 1/8, 1/16\}$.
5. Exact check of the `r = 2, m = 2` and `r = 4, m = 2` Garcia–Stichtenoth Hurwitz genus sanity checks (`g(F_2) = (r - 1)^2`).

---

## 7. Scope and Non-Claims

- This disproof is **not externally peer-reviewed and not formalized in Lean 4**.
- It relies on two standard published theorems in algebraic function field theory: the exact genus formula for the second Garcia–Stichtenoth tower $T_2$ (Garcia–Stichtenoth, *J. Number Theory* **61** (1996), 248–273) and Stichtenoth's standard Artin–Schreier/Kummer/Riemann–Roch/Hurwitz/conorm results (`[8]` in `v009a005`, Thm. I.5.17, Thm. III.3.7, Prop. III.7.8, Cor. III.1.13, and the Hurwitz genus formula). The rational-place lower bound of $T_2$, the full constant field property, the conorm inequality $\operatorname{Con}_{F_m/E}(G'') \le G_0$, and $\dim_E(G'') \le \deg_E(G'') + 1$ are proved self-containedly.
- It refutes the literal question in Remark 4.3 (no $f(\ell) \to \infty$, even if $f$ depends on $q$, holds for all $F/\mathbb{F}_q$ and $G \in \mathcal{D}_F$ with $\dim(G) > \ell$), including under the restrictions $\deg(G) < g(F)$, $\operatorname{Closure}(\mathcal{L}(G)) = F$, $G \ge 0$ disjoint from $Y$, and any fixed upper bound $\deg(G)/N(F) \le \varepsilon$ (with $q$ chosen depending on $\varepsilon$).
- It does **not** rule out a different inequality in which the denominator grows with $\ell$ **only** when $q$ is held fixed **and** $\deg(G) / g(F) \to 0$ (where Voloch's Castelnuovo bound, Theorem 4.4 of `v009a005`, applies), nor does it refute a bound of the form $N(F) \le \frac{\deg(G) \cdot (q+1)}{f(\ell)}$ with $f$ depending on the pair $(\ell, \varepsilon \sqrt{q})$ as $\varepsilon \sqrt{q} \to 0$.
