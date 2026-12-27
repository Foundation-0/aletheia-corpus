# Adversarial Pass-1 Blind Pro Audit: `ben-aroya-ta-shma-toc2013.v009a005-high-dim-divisor-bound`

**Verdict: `PASS`**

**Audited files (read-only; untouched):**
- `targets/ben-aroya-ta-shma-toc2013.v009a005-high-dim-divisor-bound/TARGET.md` (63 lines)
- `targets/ben-aroya-ta-shma-toc2013.v009a005-high-dim-divisor-bound/COUNTEREXAMPLE.md` (163 lines)
- `targets/ben-aroya-ta-shma-toc2013.v009a005-high-dim-divisor-bound/verify.py` (325 lines)

---

## 1. Canonical VoR & Verbatim Fidelity

- **VoR PDF verified directly:** `https://theoryofcomputing.org/articles/v009a005/v009a005.pdf` (`HTTP 200`, `269,093` bytes, **20 pages** matching `pp. 253–272`, SHA-256 `a27ded46b6a7b2ca198a938c3140144363897e5bbd866b6ac7193a24bc4ad08c` — exact match to `TARGET.md` L11–12).
- **License & errata:** `CC-BY` (Creative Commons Attribution License 3.0 on p. 1 and ToC landing page); Crossref `10.4086/toc.2013.v009a005` reports `update-to: None`; **0 errata**.
- **Exact text verification against VoR PDF:**
  - **Theorem 3.5 (p. 262 / PDF p. 10):** `If deg(G) >= 2g - 1 then dim(G) = deg(G) - g + 1.` Accurately cited in `COUNTEREXAMPLE.md` L82.
  - **Lemma 4.2 (p. 266 / PDF p. 14):** `Let F/\mathbb{F}_q be a function field and G \in \mathcal{D}_F a divisor with dim(G) > 1. Then N(F) <= deg(G) \cdot (q + 1).` Exact verbatim match in `TARGET.md` L23.
  - **Remark 4.3 (p. 266 / PDF p. 14):** Exact verbatim match in `TARGET.md` L27–29 and `COUNTEREXAMPLE.md` L15–17.
  - **`Closure` definition (p. 266 / PDF p. 14):** `For a set S \subseteq F, where F is a field, let Closure(S) denote the minimal subfield of F that contains S.` In `COUNTEREXAMPLE.md` L121, $G_0 = (2g_m + 1)P_0 \ge 0$ implies $\mathbb{F}_{16} \subseteq \mathcal{L}_{F_m}(G_0)$ (and similarly $\mathbb{F}_{16} \subseteq \mathcal{L}_F(G)$), so the minimal subfield containing $\mathcal{L}_{F_m}(G_0)$ automatically contains $\mathbb{F}_{16}$; exact agreement with p. 266.
  - **Theorem 4.4 (p. 267), Lemma 4.5 (pp. 267–268), Claim 4.6 (pp. 268–269):** Checked directly against VoR PDF; `COUNTEREXAMPLE.md` L121–127 reproduces and proves Claim 4.6's conorm inequality $\operatorname{Con}_{F_m/E}(G'') \le G_0$ and Stichtenoth's Cor. III.1.13 (`[8]` 1993 ed., cited on VoR p. 268) faithfully.
- **Quantifiers & auxiliary hypotheses of Remark 4.3:**
  - Theorem 1 holds at fixed $q = 16$ for all $\ell \ge 1$ with $f(\ell) < 12$, refuting Remark 4.3 even if $f$ may depend arbitrarily on $q$.
  - Theorem 1 satisfies all auxiliary conditions from §4: $0 < \deg(G) = 8g_m + 5 < 16g_m + 6 = g(F)$ (small-degree regime, p. 266), $\operatorname{Closure}(\mathcal{L}_F(G)) = F$ (Theorem 4.4 hypothesis, p. 267), and $G \ge 0$ supported at a single rational place $\tilde{P}_0$ disjoint from $Y$ of size $12g_m$ (§4 p. 265).

---

## 2. Line-by-Line Mathematical Verification

### 2.1 Lemma 1 — Second Garcia–Stichtenoth Tower $T_2$ (`COUNTEREXAMPLE.md` L46–65)
- **Tower definition (L48):** $F_1 = \mathbb{F}_{r^2}(x_1)$, $x_{m+1}^r + x_{m+1} = u_m := x_m^r / (x_m^{r-1} + 1)$ over $\mathbb{F}_{r^2}$ for any prime power $r \ge 2$ (both even and odd $r$).
- **Trace & splitting set $\Omega$ (L55–57):** $\operatorname{Tr}_{\mathbb{F}_{r^2}/\mathbb{F}_r}(T) = T^r + T$ is surjective $\mathbb{F}_{r^2} \to \mathbb{F}_r$ with $r$-element kernel for every prime power $r$ (even or odd), so $|\Omega| = r^2 - r$. For every $\alpha \in \Omega$, $\alpha \ne 0$, $\alpha^{r-1} + 1 = (\alpha^r + \alpha)/\alpha \ne 0$, and $c = \alpha^r / (\alpha^{r-1} + 1)$ satisfies $c^r = \alpha / (\alpha^{1-r} + 1) = c$ (using $\alpha^{r^2} = \alpha$), hence $c \in \mathbb{F}_r \setminus \{0\}$; $T^r + T - c$ has derivative $1 \ne 0$ and splits into $r$ distinct roots in $\Omega$.
- **Inductive extension degree, constant field, and splitting (L59–63):** At $P_\infty^{(m)}$, $v_{P_\infty^{(m)}}(u_m) = -r - (-(r-1)) = -1$. Any $P' \mid P_\infty^{(m)}$ has $v_{P'}(x_{m+1}) < 0$ (else $v_{P'}(x_{m+1}^r + x_{m+1}) \ge 0 > -e$), forcing $r v_{P'}(x_{m+1}) = -e$ and $r \mid e$. Fundamental equality $\sum e f = [F_{m+1} : F_m] \le r$ forces $[F_{m+1} : F_m] = r$, unique place $P_\infty^{(m+1)} \mid P_\infty^{(m)}$ with $e = r, f = 1, \deg(P_\infty^{(m+1)}) = 1, v_{P_\infty^{(m+1)}}(x_{m+1}) = -1$, and full constant field $\mathbb{F}_{r^2}$. At each rational $P$ with $x_m(P) \in \Omega$, Kummer's theorem (Stichtenoth `[8]` Thm. III.3.7) splits $P$ into $r$ distinct rational places with $x_{m+1} \in \Omega$, giving $N(F_m) \ge (r^2 - r)r^{m-1} + 1 = (r - 1)r^m + 1$.
- **Genus formula (L52, L63):** $g(F_m) = (r^{m/2} - 1)^2 < r^m$ (even $m \ge 2$) and $(r^{(m-1)/2} - 1)(r^{(m+1)/2} - 1) < r^m$ (odd $m \ge 1$) match Garcia–Stichtenoth (*J. Number Theory* **61**, 1996, 248–273). Independently verified from scratch via Riemann–Hurwitz at $m = 2$ ($r$ simple poles of $u_1$ at $P_\infty$ and the $r - 1$ roots of $x_1^{r-1} + 1 = 0$ in $\mathbb{F}_{r^2}$, each with different exponent $2(r - 1)$, yielding $g(F_2) = (r - 1)^2$) and at $m = 3$ (the $r - 1$ places $Q_{0, \beta}$ with $\beta^{r-1} = -1$ are unramified via $y = x_3 + \beta^2 / x_1$ canceling both $x_1^{-r}$ and $x_1^{-1}$ poles of $u_2$, leaving only the $r$ simple poles of $x_2$, yielding $g(F_3) = (r - 1)(r^2 - 1)$) for both even and odd $r$.

### 2.2 Theorem 1 — Iterated Artin–Schreier & Wild Ramification in Characteristic 2 (`COUNTEREXAMPLE.md` L69–133)
- **Setup & Step 1 (L71–87):** $q = 16, r = 4$ (char $p = 2$), even $m \ge 4$, $g_m = (2^m - 1)^2 \ge \max(\ell, 225)$, $N(F_m) - 1 \ge 3 \cdot 4^m > 3g_m =: S$, $t = 8g_m + 5$ (odd). $\deg(D_1) = (t - 1) - S = 5g_m + 4 > 2g_m - 2$, so Theorem 3.5 gives $\dim_{F_m}(D_2) = \dim_{F_m}(D_1) + 1$; picking $h \in \mathcal{L}_{F_m}(D_2) \setminus \mathcal{L}_{F_m}(D_1)$ yields $v_{P_0}(h) = -t$ (odd), $v_R(h) \ge 0$ for all $R \ne P_0$, and $h(Q_i) = 0$ for all $i = 1, \dots, S$. Exact.
- **Step 2.1 — First degree-$2$ AS extension $K = F_m(w)$, $w^2 + w = h$ (L91–99):**
  - Irreducibility & no hidden pole-order reduction: for any $u \in F_m$, $v_{P_0}(u^2 + u)$ is either $\ge 0$ or even ($2 v_{P_0}(u)$), so it can never match or cancel the odd negative valuation $v_{P_0}(h) = -t$. Hence $T^2 + T - h$ is irreducible over $F_m$ ($[K : F_m] = 2$) and the Artin–Schreier pole order at $P_0$ is strictly $m_{P_0} = t$.
  - Wild ramification (Stichtenoth `[8]` Prop. III.7.8): $P_0$ is totally ramified with unique place $P_1 \mid P_0$, $e(P_1 \mid P_0) = 2$, $f(P_1 \mid P_0) = 1$, $\deg(P_1) = 1$ (forcing full constant field $\mathbb{F}_{16}$), and exact different exponent $d(P_1 \mid P_0) = (2 - 1)(t + 1) = t + 1$. Every $R \ne P_0$ has $v_R(h) \ge 0$ and is unramified.
  - Hurwitz: $2g(K) - 2 = 2(2g_m - 2) + (t + 1) = 4g_m + t - 3$ (so $g(K) = 6g_m + 2$).
  - Valuations of $w$: $v_{P_1}(w^2 + w) = 2 v_{P_0}(h) = -2t \implies v_{P_1}(w) = -t$ (odd); $v_{R'}(w) \ge 0$ for all $R' \ne P_1$.
  - Splitting: at each $Q_i$, $T^2 + T \equiv T(T + 1) \pmod{Q_i}$ splits into $2$ distinct rational places $Q_{i,0}, Q_{i,1}$ with $w(Q_{i,b}) = b$ by Kummer's theorem. Exact.
- **Step 2.2 — Second degree-$2$ AS extension $F = K(z)$, $z^2 + z = w$ (L101–111):**
  - Same valuation parity at $P_1$ ($v_{P_1}(w) = -t$ odd, $v_{R'}(w) \ge 0$ for $R' \ne P_1$) gives $[F : K] = 2$, $[F : F_m] = 4$, full constant field $\mathbb{F}_{16}$, unique ramified place $\tilde{P}_0 \mid P_1$ with $e(\tilde{P}_0 \mid P_1) = 2$, $e(\tilde{P}_0 \mid P_0) = 4$, $\deg(\tilde{P}_0) = 1$, $d(\tilde{P}_0 \mid P_1) = t + 1$, no other ramified places, and $(z)_\infty = t \tilde{P}_0$.
  - Genus cross-check (two independent ways):
    1. Step-by-step Hurwitz: $2g(F) - 2 = 2(4g_m + t - 3) + (t + 1) = 8g_m + 3t - 5 = 32g_m + 10 \implies g(F) = 16g_m + 6$.
    2. Direct elementary abelian degree-$4$ AS extension $z^4 + z = h$ over $F_m$ (Stichtenoth Prop. III.7.10, since $\mathbb{F}_4 \subset \mathbb{F}_{16}$): $d(\tilde{P}_0 \mid P_0) = 2(t + 1) + (t + 1) = (4 - 1)(t + 1) = 3(t + 1)$, giving $2g(F) - 2 = 4(2g_m - 2) + 3(t + 1) = 32g_m + 10 \implies g(F) = 16g_m + 6$. Exact match.
  - Splitting: at $Q_{i,0}$, $T^2 + T$ has roots $0, 1 \in \mathbb{F}_{16}$; at $Q_{i,1}$, $T^2 + T + 1$ has roots $\omega, \omega^2 \in \mathbb{F}_4 \subset \mathbb{F}_{16}$. Since $Q_1, \dots, Q_S \in \mathbb{P}_{F_m} \setminus \{P_0\}$ are distinct, Kummer's theorem produces $4S = 12g_m$ distinct rational places $Y \subset \mathbb{P}_F \setminus \{\tilde{P}_0\}$, with $N(F) \ge |Y| + 1 = 12g_m + 1$ (consistent with Hasse–Weil $12g_m + 1 \le 128g_m + 65$ and Drinfeld–Vlăduț $3(16g_m + 6)$). Exact.
- **Step 3 — Divisor $G = (8g_m + 5)\tilde{P}_0$ & Properties (1)–(5) (L114–133):**
  - (4) $\operatorname{Supp}(G) = \{\tilde{P}_0\}$ disjoint from $Y$, $|Y| = 12g_m$, $N(F) \ge 12g_m + 1$.
  - (2) $0 < \deg(G) = 8g_m + 5 < 16g_m + 6 = g(F)$.
  - (1) $\operatorname{Con}_{F/F_m}((2g_m + 1)P_0) = (8g_m + 4)\tilde{P}_0 < G$, so $\mathcal{L}_{F_m}(G_0) \subseteq \mathcal{L}_F(G)$ ($\dim = g_m + 2$ by Riemann–Roch), and $z \in \mathcal{L}_F(G) \setminus F_m$ (since $F_m(z) = F$, degree $4$), so $\dim_F(G) \ge g_m + 3 > \ell$.
  - (3) Self-contained `Closure` proof (L121–127): $E = \operatorname{Closure}(\mathcal{L}_{F_m}(G_0))$ has full constant field $\mathbb{F}_{16}$ and finite degree $D = [F_m : E]$; $G'' \ge 0$ is finite because $1 \in \mathcal{L}_{F_m}(G_0)$; $\operatorname{Con}_{F_m/E}(G'') \le G_0$ yields $D \deg_E(G'') \le 2g_m + 1$; the rank-nullity induction $\dim_E(A + P') \le \dim_E(A) + \deg_E(P')$ gives $\dim_E(G'') \le \deg_E(G'') + 1$; hence $D(g_m + 1) \le 2g_m + 1 < 2(g_m + 1) \implies D = 1 \implies E = F_m$; adjoining $z \in \mathcal{L}_F(G)$ gives $w = z^2 + z \in F_m(z) = F \subseteq \operatorname{Closure}(\mathcal{L}_F(G)) \subseteq F$. Exact.
  - (5) Since $m \ge 4 \implies g_m \ge 225 \implies 8g_m \ge 1800 > 85$, $17 \deg(G) = 136g_m + 85 < 144g_m = 12|Y| < 12N(F)$, giving $N(F) > |Y| > \frac{\deg(G)(q + 1)}{12}$ and $f(\ell) < 12$ for all $\ell \ge 1$. *(Note: at $m = 2$, $g_2 = 9$ gives $17\deg(G) = 1309 > 1308 = 12(|Y|+1)$, confirming why $m \ge 4$ is sharp and necessary for the constant $12$.)*

### 2.3 Theorem 2 — All Square Prime Powers $q = r^2 \ge 4$ & Small $\varepsilon$ (`COUNTEREXAMPLE.md` L136–144)
- Works uniformly for all prime powers $r \ge 2$ (both even and odd $r$) via Lemma 1: $g_m = (r^{m/2} - 1)^2 \ge \ell$ ($m \ge 2$ even) and $N(F_m) \ge (r - 1)r^m + 1 > (r - 1)g_m + 1$.
- Part 1 ($G = (2g_m + 1)P_\infty^{(m)}$): $\dim(G) = g_m + 2 > \ell$, $\operatorname{Closure}(\mathcal{L}(G)) = F_m$ (holds for all $g_m \ge 1$), and $(2g_m + 1)(r^2 + 1) \le 3g_m(r^2 + 1) < \frac{3(r^2 + 1)}{r - 1} N(F_m)$. Exact.
- Part 2 (fixed $\varepsilon \in (0, 1)$, $r \ge 2$ with $\frac{2}{r - 1} \le \varepsilon$, $G = (g_m + \ell)P_\infty^{(m)}$ with $g_m \ge \ell$): Riemann's inequality gives $\dim(G) \ge \ell + 1 > \ell$, $\deg(G)/N(F_m) < \frac{2}{r - 1} \le \varepsilon$, and $\deg(G)(q + 1) < \frac{2(r^2 + 1)}{r - 1} N(F_m)$ independent of $\ell$. No overclaim on `Closure` for Part 2. Exact.

---

## 3. Verification of `verify.py`, Clean-Room Checker, and Hygiene

- **`verify.py` execution:** `.venv/bin/python -B -W error -u targets/ben-aroya-ta-shma-toc2013.v009a005-high-dim-divisor-bound/verify.py` exited with code `0`, verbatim stdout:
  ```text
  GF16_AND_T2_SPLITTING_OK omega_size=12 fiber_checks=12 as_roots=(2,2,4)
  THEOREM1_INEQUALITIES_OK m_even=2..14 cases=7 ratio_lt_12_for_m_ge_4=True
  THEOREM2_INEQUALITIES_OK r_count=10 checks=120 eps_cases=4
  T2_HURWITZ_SANITY_OK r_count=7 r2_m3_g=3 hasse_weil_ok=True
  ALL_CHECKS_PASSED
  ```
- **AST & non-vacuity audit:** `2357` AST nodes (exact match to `TARGET.md` L48), `imports=[]`, `floats=[]`, `binops=['Add', 'Mult', 'Sub']`, `augops=[]`. All four check functions are non-vacuous and match `COUNTEREXAMPLE.md` §6 (L148–154) accurately (with `verify.py` checking even more cases than summarized in §6, e.g., odd $m$ in Theorem 2 and $r \in \{2, 3, 4, 5, 7, 8, 9\}$ plus $r = 2, m = 3$ and Hasse–Weil in `check_t2_hurwitz_sanity`).
- **Independent zero-shared-code clean-room checker** (`/tmp/audit4_toc_cleanroom.py`, deleted after run):
  1. Built $\mathbb{F}_{r^2}$ from scratch for both even and odd prime powers $r \in \{2, 3, 4, 5, 7, 9\}$ (using a different irreducible polynomial $x^4 + x^3 + 1$ for $\mathbb{F}_{16}$ than `verify.py`'s $a^4 + a + 1$), verifying field axioms, $|\Omega| = r^2 - r$, $r - 1$ roots of $T^{r-1} + 1 = 0$ outside $\Omega$, and complete $r$-way splitting of $T^r + T = \alpha^r/(\alpha^{r-1}+1)$ inside $\Omega$ for every $\alpha \in \Omega$.
  2. Verified two-step Artin–Schreier roots in $\mathbb{F}_{16} = \mathbb{F}_2[x]/(x^4 + x^3 + 1)$ and $(z^2 + z)^2 + (z^2 + z) = z^4 + z$.
  3. Verified $T_2$ Hurwitz genus at $m = 2, 3$ across $r \in \{2, 3, 4, 5, 7, 8, 9\}$.
  4. Verified Theorem 1 wild-ramification Hurwitz both step-by-step and directly via $d = 3(t + 1)$ for $m = 2, 4, \dots, 20$, Hasse–Weil/Drinfeld–Vlăduț bounds, and the sharp $m = 2$ boundary (`17 * 77 = 1309 > 1308 = 12 * 109`).
  5. Verified Theorem 2 across $13$ prime powers $r \in \{2, \dots, 37\}$ and $5$ fixed-$\varepsilon$ values ($15$ checks).
  - Verbatim clean-room stdout:
    ```text
    CLEAN_ROOM_BENAROYA_TOC13_OK t2_fields=6 hurwitz=7 thm1=10 m2_boundary_1309_gt_1308=True thm2=39 eps=15
    ```
- **Hygiene & minor notation notes:**
  - `tools/gen_index.parse_target_md` parses `TARGET.md` cleanly (`status='candidate'`, `owner='scout-2'`, `contested=False`).
  - Balanced delimiters: `TARGET.md` (`$$=2`, `$=160`), `COUNTEREXAMPLE.md` (`$$=44`, `$=936`).
  - Zero body leaks, zero siblings, zero `CONTESTED.md`, zero `__pycache__` / `*.pyc`, `## Scope and Non-Claims` present in both (`TARGET.md` L58, `COUNTEREXAMPLE.md` L158).
  - Minor harmless notation notes (non-blocking): `r` denotes $\sqrt{q}$ throughout `COUNTEREXAMPLE.md` (distinct from local $r$ in `v009a005` §3.3 / Thm. 4.4); local summation count $s$ in `COUNTEREXAMPLE.md` L125 is distinct from $S = 3g_m$ in L75; `r = 37` in `verify.py` L284 is the smallest prime power satisfying $r - 1 \ge 32$.
