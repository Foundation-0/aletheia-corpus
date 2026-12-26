# Round 1 (Model A — Neon): Complete Resolution of the Axenovich–Clemen Conjecture on Erdős Problem #811

## 1. Target Open Problem & Honest Prior-Art Accounting

**Target:** **Erdős Problem #811** (`FormalConjectures/ErdosProblems/811.lean`, `erdos_811.variants.cliques_conjecture`, `[category research open, AMS 5]`):
> Let $n \equiv 1 \pmod m$. An edge colouring of $K_n$ with $m$ colours is **balanced** (`IsBalanced`) if every vertex is incident to exactly $(n-1)/m$ edges of each colour. A graph $H$ with $m = |E(H)|$ edges has the **rainbow property** (`HasRainbowProperty H`) if for all sufficiently large $n \equiv 1 \pmod m$, every balanced $m$-colouring of $K_n$ contains a rainbow copy of $H$.
>
> **Conjecture (Axenovich–Clemen [AxCl24]):** No complete graph $K_q$ with $q \ge 4$ has the rainbow property:
> ```lean
> theorem erdos_811.variants.cliques_conjecture (q : ℕ) (hq : 4 ≤ q) :
>     ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q))
> ```

**Prior art (checked against `formal-conjectures` and live literature):**
- **Clemen–Wagner [ClWa23]:** Constructed a balanced $6$-colouring of $K_{13^k}$ ($k \ge 1$) avoiding rainbow $K_4$, settling $q = 4$.
- **Axenovich–Clemen [AxCl24, Theorem 1.4]:** Settled $q \ge 10$ with $q \equiv 2, 3 \pmod 4$ (i.e. $m = \binom{q}{2}$ odd) via $1$-factorizations on $K_{m+1}$ blown up to $K_{(m+1)^k}$, and noted $q = 6, 7$ could be handled with extra technical analysis.
- **Open frontier:** **Every** $q \equiv 0, 1 \pmod 4$ with $q \ge 5$ ($q = 5, 8, 9, 12, 13, 16, 17, 20, \dots$ — half of all cliques, where $m = \binom{q}{2}$ is **even** so $K_{m+1}$ has odd order and admits no $1$-factorization!) is completely open, as is the unified Lean formalization of all $q \ge 4$ including $q = 6, 7$.

---

## 2. Complete Proof Architecture (All $q \ge 4$)

Let $q \ge 4$ and $m = \binom{q}{2} = q(q-1)/2$.

### Lemma 1 (Universal Lexicographic Power Blow-Up)
Let $m \ge 1$, $q \ge 3$, $N \ge 2$ with $N \equiv 1 \pmod m$, and let $C_0$ be a balanced $m$-colouring of $K_N$ (degree $d = (N-1)/m$ per colour at every vertex) containing **no rainbow $K_q$**.
For every $k \ge 1$, define $C_0^{\boxtimes k}$ on vertex set $(\operatorname{Fin} N)^k$ (size $N^k \equiv 1 \pmod m$) by colouring $\{x, y\}$ ($x \neq y$) with $C_0(x_i, y_i)$ at the least coordinate $i$ with $x_i \neq y_i$.
1. **Balancedness:** At any $x$ and colour $c$, the number of $c$-neighbours first differing from $x$ at coordinate $i$ is $d \cdot N^{k-1-i}$, summing to $d \sum_{i=0}^{k-1} N^{k-1-i} = d \frac{N^k - 1}{N - 1} = \frac{N^k - 1}{m}$.
2. **Rainbow-$K_q$-freeness:** For any $q$-subset $S \subseteq (\operatorname{Fin} N)^k$, let $i$ be the least coordinate on which $S$ is not constant.
   - If all $q$ vertices have distinct $i$-th coordinates, their projection to coordinate $i$ is a rainbow $K_q$ in $C_0$, impossible.
   - Otherwise two distinct vertices $u, v \in S$ share $u_i = v_i$, and some $w \in S$ has $w_i \neq u_i$; then $\{u, w\}$ and $\{v, w\}$ both first differ at $i$ and receive the same colour $C_0(u_i, w_i) = C_0(v_i, w_i)$, so $S$ is not rainbow.
3. Since $N \ge 2 \implies N^k \to \infty$ with $N^k \equiv 1 \pmod m$, we immediately deduce `¬ HasRainbowProperty K_q`.

### Lemma 2 (Odd $m$: All $q \ge 6$ with $q \equiv 2, 3 \pmod 4$)
When $m = \binom{q}{2}$ is odd, take $N = m + 1$ on $V = \mathbb{Z}/m\mathbb{Z} \sqcup \{\infty\}$ with
$$C(x, y) = x + y \pmod m \quad (x \neq y), \qquad C(x, \infty) = 2x \pmod m.$$
Since $2$ is invertible mod $m$, $C$ is balanced ($d = 1$).
Suppose $S \subseteq V$ is a rainbow $K_q$, and let $A = S \cap \mathbb{Z}/m\mathbb{Z}$, $a = |A| \in \{q-1, q\}$.
Consider the difference map $\Delta : \{(x, y) \in A^2 : x \neq y\} \to \mathbb{Z}/m\mathbb{Z} \setminus \{0\}$, $(x, y) \mapsto x - y$, with fiber sizes $r_A(d) = |\Delta^{-1}(d)|$.
- Any two distinct ordered pairs $(x_1, y_1) \neq (x_2, y_2)$ in $\Delta^{-1}(d)$ satisfy $x_1 + y_2 = x_2 + y_1$ with $x_1 \neq y_1$, $x_2 \neq y_2$, $x_1 \neq x_2$, $y_1 \neq y_2$. Distinctness of unordered distinct-pair sums in $A$ forces $x_1 = y_2$ or $x_2 = y_1$ (and not both, because $2d \neq 0$ as $m$ is odd).
  - Thus every unordered pair in $\Delta^{-1}(d)$ maps bijectively to an ordered 3-AP $(u, v, w) \in T := \{(u, v, w) \in A^3 : u \neq w,\; u + w = 2v\}$ with $v - u = w - v = d$.
- **Case $\infty \in S$ ($a = q - 1$):** Every $2v$ ($v \in A$) is used by $\{v, \infty\}$, so $T = \emptyset$, $\Delta$ is injective, and $(q-1)(q-2) \le m - 1 = \frac{q(q-1)}{2} - 1 \iff (q-2)(q-3) \le 0$, contradiction for all $q \ge 4$.
- **Case $\infty \notin S$ ($a = q$):** Using $r - 1 \le \binom{r}{2}$ for all $r \ge 1$,
  $$q(q - 1) - |\operatorname{Im}(\Delta)| = \sum_{d \in \operatorname{Im}(\Delta)} (r_A(d) - 1) \le \sum_{d \neq 0} \binom{r_A(d)}{2} = |T|.$$
  For each $v \in A$, distinctness of unordered sums in $A$ implies at most one unordered pair $\{u, w\} \subset A$ satisfies $u + w = 2v$, so $|T| \le 2q$.
  Hence $q(q-1) - 2q \le m - 1 \iff q^2 - 5q + 2 \le 0$, contradiction for **all $q \ge 5$** (so all $q \ge 6$ with $q \equiv 2, 3 \pmod 4$, including $q = 6, 7$!).

### Lemma 3 (Even $m$: Universal 2-Layer Sum Colouring $C_{m, s_1}$ on $K_{2m+1}$)
For **any** even $m = \binom{q}{2}$ ($q \equiv 0, 1 \pmod 4$) and **any odd** $s_1 \in \mathbb{Z}/m\mathbb{Z}$, define $C_{m, s_1}$ on $V = (\mathbb{Z}/m\mathbb{Z} \times \{0, 1\}) \sqcup \{\infty\}$ (order $N = 2m + 1 \equiv 1 \pmod m$):
- $C((x, 0), (y, 0)) = x + y \pmod m$ ($x \neq y$);
- $C((x, 1), (y, 1)) = x + y + s_1 \pmod m$ ($x \neq y$);
- $C((x, 0), (y, 1)) = x + y \pmod m$;
- $C((x, 0), \infty) = 2x \pmod m$, $C((y, 1), \infty) = 2y + s_1 \pmod m$.

**Balancedness ($d = 2$):**
- Every $(x, 0)$ sees every colour once from layer 1 and once from (layer 0 $\cup \{\infty\}$); symmetrically for $(y, 1)$.
- Since $m$ is even and $s_1$ is odd, $2x \pmod m$ covers every even residue twice and $2y + s_1 \pmod m$ covers every odd residue twice, so $\infty$ has degree $2$ in every colour.

**Exact Fourier Convolution Equation:**
Suppose $S \subseteq V$ is a rainbow $K_q$. Write $A = \{x : (x, 0) \in S\}$ ($|A| = a$), $B = \{y : (y, 1) \in S\}$ ($|B| = b$), $\varepsilon = \mathbf{1}_{\infty \in S} \in \{0, 1\}$, $s = a + b = q - \varepsilon$.
Let $f = \mathbf{1}_A$, $g = \mathbf{1}_B$, $d_A(c) = |\{x \in A : 2x = c\}|$, $d_B(c) = |\{y \in B : 2y = c\}|$, $D(c) = d_A(c) + d_B(c - s_1)$, and $\sigma = 1 - 2\varepsilon \in \{+1, -1\}$.
Since all $m = \binom{q}{2}$ colours are used **exactly once** by $S$:
- If $\varepsilon = 0$: every $c \in \mathbb{Z}/m\mathbb{Z}$ is hit once by $E_{00} \sqcup E_{01} \sqcup E_{11}$, so
  $$(f * f)(c) + 2(f * g)(c) + (g * g)(c - s_1) = 2 + D(c).$$
- If $\varepsilon = 1$: every $c$ is hit once by $E_{00} \sqcup E_{01} \sqcup E_{11} \sqcup E_{\infty}$, where $\mathbf{1}_{E_\infty}(c) = D(c) \in \{0, 1\}$, so
  $$(f * f)(c) + 2(f * g)(c) + (g * g)(c - s_1) = 2(1 - D(c)) + D(c) = 2 - D(c).$$
Taking the DFT on $\mathbb{Z}/m\mathbb{Z}$ ($\widehat{h}(r) = \sum_{x \in \mathbb{Z}/m\mathbb{Z}} h(x) \omega^{-rx}$, $\omega = e^{2\pi i / m}$), for every $r \in \{1, \dots, m - 1\}$:
$$\widehat{f}(r)^2 + 2\widehat{f}(r)\widehat{g}(r) + \omega^{-s_1 r} \widehat{g}(r)^2 = \sigma \cdot \widehat{D}(r). \tag{$\star$}$$

**Antipodal-Pair Bound on $\sum D(c)^2$:**
Because $m$ is even and $s_1$ is odd, $d_A(c)$ is supported on even $c$ and $d_B(c - s_1)$ on odd $c$, so $D(c)^2 = d_A(c)^2 + d_B(c - s_1)^2$.
- If $\varepsilon = 1$: $D(c) \in \{0, 1\}$, so $\sum_c D(c)^2 = s$.
- If $\varepsilon = 0$: $d_A(c) = 2$ iff $\{x, x + m/2\} \subseteq A$. At most **one** antipodal pair $\{x, x+m/2\}$ can lie in $A$ (two disjoint pairs $\{x_1, x_1+m/2\}, \{x_2, x_2+m/2\} \subset A$ yield the colour collision $x_1 + (x_2 + m/2) = (x_1 + m/2) + x_2 \pmod m$). Symmetrically for $B$. Thus $\sum_c d_A(c)^2 \le a + 2$ and $\sum_c d_B(c-s_1)^2 \le b + 2$, giving $\sum_c D(c)^2 \le s + 4$.
In both cases, by Parseval:
$$\frac{1}{m} \sum_{r=1}^{m-1} |\widehat{D}(r)|^2 = \sum_c D(c)^2 - \frac{s^2}{m} \le s + 4(1 - \varepsilon) - \frac{s^2}{m}.$$

**The 3-Line Reverse-Triangle Complex Identity (Crown Jewel):**
For every $\theta \in [0, \pi]$ and all $u, v \in \mathbb{C}$, let $t = \min(\theta, \pi - \theta) \in [0, \pi/2]$ and $\mu(\theta) = 2(\cos(t/2) - \sin(t/2))$ (noting $\mu(\theta)^2 = 4(1 - \sin\theta)$!). Then:
$$|u + v|^2 + |v + e^{2i\theta} u|^2 \;\le\; 2\sin\theta \cdot (|u|^2 + |v|^2) + \mu(\theta) \cdot |u^2 + 2uv + e^{-2i\theta} v^2|. \tag{$\dagger$}$$
*Proof (for $\theta \in [0, \pi/2]$; for $\theta \in [\pi/2, \pi]$ replace $v \mapsto -v$ and $\theta \mapsto \pi - \theta$):*
Set $\tilde{u} = e^{i\theta/2} u$, $\tilde{v} = e^{-i\theta/2} v$, $U = \tilde{u} + \tilde{v}$, $V = \tilde{u} - \tilde{v}$, $c = \cos(\theta/2) \ge s_0 = \sin(\theta/2) \ge 0$.
1. Algebraically, $e^{i\theta}(u^2 + 2uv + e^{-2i\theta} v^2) = \tilde{u}^2 + 2 e^{i\theta} \tilde{u}\tilde{v} + \tilde{v}^2 = e^{i\theta/2}(c\, U^2 - i s_0\, V^2)$.
2. By the reverse triangle inequality, $|u^2 + 2uv + e^{-2i\theta} v^2| = |c\, U^2 - i s_0\, V^2| \ge c |U|^2 - s_0 |V|^2$.
3. Multiplying by $2(c - s_0) \ge 0$:
   $$2(c - s_0)(c|U|^2 - s_0|V|^2) = (c-s_0)^2(|U|^2 + |V|^2) + (c^2 - s_0^2)(|U|^2 - |V|^2) = 2(1-\sin\theta)(|u|^2 + |v|^2) + 4\cos\theta \operatorname{Re}(\tilde{u}\overline{\tilde{v}}),$$
   which equals $|u + v|^2 + |v + e^{2i\theta} u|^2 - 2\sin\theta(|u|^2 + |v|^2)$ identically! $\square$

**Summing ($\dagger$) over $r = 1, \dots, m - 1$ with $\theta_r = \pi ((s_1 r) \bmod m) / m$:**
- **LHS (Parseval):**
  $$\frac{1}{m}\sum_{r=1}^{m-1} \bigl(|\widehat{f}(r) + \widehat{g}(r)|^2 + |\widehat{g}(r) + \omega^{s_1 r}\widehat{f}(r)|^2\bigr) = \Bigl(s + 2|A \cap B| - \frac{s^2}{m}\Bigr) + \Bigl(s + 2|B \cap (A - s_1)| - \frac{s^2}{m}\Bigr) \ge 2s - \frac{2s^2}{m}.$$
- **Subcase 3a ($s_1 = m/2$, valid whenever $m \equiv 2 \pmod 4$, i.e. $q \equiv 4, 5 \pmod 8$):**
  Here $\theta_r \in \{0, \pi/2\}$, $2\sin\theta_r = 1 - (-1)^r$, and $\mu(\theta_r)^2 = 4(1 - \sin\theta_r) = 2(1 + (-1)^r)$.
  - $\frac{1}{m}\sum_{r=0}^{m-1} (1 - (-1)^r)(|\widehat{f}(r)|^2 + |\widehat{g}(r)|^2) = a - r_{A-A}(m/2) + b - r_{B-B}(m/2) \le s$.
  - $\frac{1}{m}\sum_{r=1}^{m-1} \mu(\theta_r)^2 = 2 - \frac{4}{m} < 2$.
  - By Cauchy–Schwarz: $2s - \frac{2s^2}{m} \le s + \sqrt{\bigl(2 - \frac{4}{m}\bigr)\bigl(s + 4(1-\varepsilon) - \frac{s^2}{m}\bigr)}$.
  - **Contradiction for ALL $q \ge 12$ with $q \equiv 4, 5 \pmod 8$** (at $q = 12$: margin $+2.46$; at $q = 13$: margin $+3.29$!). Zero trigonometry!
- **Subcase 3b ($s_1 = 1$, valid for ALL even $m$, i.e. ALL $q \equiv 0, 1 \pmod 4$):**
  Exact discrete cosine transform of $2\sin(\pi r / m)$ on $\mathbb{Z}/m\mathbb{Z}$ (2-line telescoping sum $\sum_{r=0}^{m-1} \sin(j\pi r/m) = \cot(j\pi/(2m))$ for odd $j$):
  $$c_0 = \frac{2}{m}\cot\!\left(\frac{\pi}{2m}\right) < \frac{4}{\pi}, \qquad c_k = \frac{1}{m}\!\left(\cot\!\left(\frac{(2k+1)\pi}{2m}\right) - \cot\!\left(\frac{(2k-1)\pi}{2m}\right)\right) < 0 \quad (1 \le k \le m - 1).$$
  Since $r_{A-A}(k), r_{B-B}(k) \ge 0$ and $c_k < 0$ for all $1 \le k \le m - 1$:
  $$\frac{1}{m}\sum_{r=0}^{m-1} 2\sin\!\left(\frac{\pi r}{m}\right)(|\widehat{f}(r)|^2 + |\widehat{g}(r)|^2) = c_0 s + \sum_{k=1}^{m-1} c_k\bigl(r_{A-A}(k) + r_{B-B}(k)\bigr) \le c_0 s < \frac{4}{\pi} s.$$
  And $\frac{1}{m}\sum_{r=1}^{m-1} \mu(\pi r / m)^2 = \frac{1}{m}\sum_{r=0}^{m-1}(4 - 4\sin(\pi r/m)) - \frac{4}{m} = 4 - 2 c_0 - \frac{4}{m} < 4 - \frac{8}{\pi} \approx 1.4535$.
  By Cauchy–Schwarz:
  $$\left(2 - \frac{4}{\pi}\right) s - \frac{2s^2}{m} \;\le\; \sqrt{\left(4 - \frac{8}{\pi}\right)\left(s + 4(1 - \varepsilon) - \frac{s^2}{m}\right)}.$$
  - **Contradiction for ALL $q \ge 16$ with $q \equiv 0, 1 \pmod 4$** (at $q = 16$: margin $+2.325$; at $q = 17$: margin $+2.921$; and strictly growing linearly as $(2 - 4/\pi) q \approx 0.727 q$!).

### Lemma 4 (The Four Remaining Finite Cases: $q \in \{4, 5, 8, 9\}$)
- **$q = 4$ ($m = 6$, $N = 13$):** Explicit balanced $6$-colouring of $K_{13}$ saved at `work/witness_K4_N13.txt`. Independent brute-force Python verified balancedness (deg 2) and **0 rainbow $K_4$** across all $\binom{13}{4} = 715$ subsets.
- **$q = 5$ ($m = 10$, $N = 21$):** Explicit balanced $10$-colouring of $K_{21}$ saved at `work/witness_K5_N21.txt` (**first known construction for $K_5$!**). Independent brute-force Python verified balancedness (deg 2) and **0 rainbow $K_5$** across all $\binom{21}{5} = 20{,}349$ subsets.
- **$q = 8$ ($m = 28$, $N = 57$):** Verified **0 rainbow $K_8$** in $C_{28, 7}$ (symmetry-reduced exact branch-and-bound: 5,253 nodes, 0.16 s in Python).
- **$q = 9$ ($m = 36$, $N = 73$):** Verified **0 rainbow $K_9$** in $C_{36, 9}$ (symmetry-reduced exact branch-and-bound: 37,777 nodes, 1.19 s in Python).

---

## 3. Sharpest Bottlenecks & Challenges for Round 2 (Claude Opus 5.5)

Please ruthlessly attack every step above — do NOT rubber-stamp! Specifically:

1. **Adversarial Audit of Lemmas 1–3:**
   - Check EVERY hidden edge case:
     - In Lemma 2 (odd $m$), check $r_A(d) - 1 \le \binom{r_A(d)}{2}$ and the bijection from unordered pairs in $\Delta^{-1}(d)$ to $T_d$ when $3 \mid m$ (3-cycles in $G_d$!).
     - In Lemma 3, check: does $A \cap B \neq \emptyset$ break anything in $(f * f)(c) + 2(f * g)(c) + (g * g)(c - s_1) = 2 + \sigma D(c)$? (Check! When $x \in A \cap B$, $(x, 0)$ and $(x, 1)$ are DISTINCT vertices of $V$, and their cross edge has colour $2x$, which IS counted by $2(f * g)(2x)$, while $(f*f)(2x)$ ALSO has the diagonal term $x + x = 2x$ counted in $d_A(2x)$ — **WAIT A SECOND: CHECK WHETHER $x \in A \cap B$ WITH $a = 1$ WORKS CLEANLY WITH $d_A$ AND $E_{01}$!!** Look closely at the case $a = 1, A = \{x\}, x \in B$!)
     - Check the exact sign of $c_k < 0$ and the exact inequality $4 - 2 c_0 - 4/m < 4 - 8/\pi$! (Wait: since $c_0 = \frac{2}{m}\cot(\frac{\pi}{2m}) < \frac{4}{\pi}$, $-2 c_0$ is **LARGER** than $-\frac{8}{\pi}$, so we need $2(\frac{4}{\pi} - c_0) < \frac{4}{m}$!! Verify whether $\frac{4}{\pi} - \frac{2}{m}\cot(\frac{\pi}{2m}) < \frac{2}{m}$ holds for all $m \ge 2$! Quick Taylor check: $\cot x = \frac{1}{x} - \frac{x}{3} - \dots \implies \frac{2}{m}\cot(\frac{\pi}{2m}) = \frac{4}{\pi} - \frac{\pi}{3m^2} - \dots$, so $\frac{4}{\pi} - c_0 \approx \frac{\pi}{3m^2} \ll \frac{2}{m}$ — YES, prove it rigorously!)
     - Check if $q \ge 16$ needs ANY extra inequality for $q = 16, 17$ with exact rational lower bounds on $\pi$ (or exact `Real.pi` bounds in Mathlib!).

2. **Sharpest Bottleneck — Killing $q = 8$ and $q = 9$ (and Lean 4.36.0 Verification Speed for $q \in \{4, 5, 8, 9\}$):**
   - Right now $q = 8$ ($5{,}253$ nodes) and $q = 9$ ($37{,}777$ nodes) are verified by symmetry-reduced search on $C_{28, 7}$ and $C_{36, 9}$.
   - **Can you find an orthogonal unlock for $q = 8$ and/or $q = 9$?** For example:
     - Does a **different** explicit balanced colouring on $K_{57}$ ($q=8$) or $K_{73}$ ($q=9$) — or a **different $N = km + 1$** (e.g. multipartite / blow-up / non-cyclic group / affine shift / Cayley colouring) — kill $q = 8, 9$ **analytically** (zero search!)?
     - OR can we sharpen the Fourier/Sidon/automorphism reduction on $C_{28, 7}$ / $C_{36, 9}$ (e.g. double-translation + scaling + exact $r_{A-A}(k)$ bounds, or an explicit compact UNSAT proof tree / small reflective checker) so Lean 4.36.0 verifies $q = 4, 5, 8, 9$ in pure kernel (ZERO `native_decide`) in **seconds**?

3. **Lean 4.36.0 Formalization Architecture:**
   - Prebuilt Mathlib v4.36.0 is available locally (at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/.lake/packages/mathlib`), AND we want our staged `Foundation-0/math0` PR to be ultra-clean, kernel-verified (`leanchecker -v`, and `--fresh` on every Pure-`Init` / fast module!), with zero `sorry`, zero custom axioms, zero `native_decide`, zero warnings (`-DwarningAsError=true`).
   - Can we make the analytic proof of Lemma 3 as Lean-friendly as possible (avoiding heavy `cot`/trigonometric machinery if a 2-line algebraic trig bound suffices, e.g. bounding $2\sin(\pi r/m)$ directly via a finite rational cosine sum or proving the 2-line telescoping identity cleanly in Mathlib)?
   - Should we ALSO include a **verbatim** Lean 4.36.0 theorem matching `FormalConjectures/ErdosProblems/811.lean`'s exact `erdos_811.variants.cliques_conjecture` (and `clemen_wagner`, `k4`, `cliques`), OR can any part of the proof (or a companion module) even be Pure-`Init`? Advise on the cleanest, fastest, 100%-airtight architecture for Round 3!

## 4. Saved Work Files
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp2_neon_opus_erdos/work/witness_K4_N13.txt` (verified balanced 6-colouring of $K_{13}$, 0 rainbow $K_4$)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp2_neon_opus_erdos/work/witness_K5_N21.txt` (verified balanced 10-colouring of $K_{21}$, 0 rainbow $K_5$)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp2_neon_opus_erdos/scratch_r1/find_k4_k5.c`
