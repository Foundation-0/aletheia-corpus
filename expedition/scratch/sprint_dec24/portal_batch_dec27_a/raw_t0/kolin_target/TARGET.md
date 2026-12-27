---
slug: ben-aroya-ta-shma-toc2013.v009a005-high-dim-divisor-bound
title: "Disproof of High-Dimension Divisor Bound on Rational Places (Ben-Aroya–Ta-Shma, ToC 2013, Remark 4.3)"
source: "Avraham Ben-Aroya and Amnon Ta-Shma, Constructing Small-Bias Sets from Algebraic-Geometric Codes, Theory of Computing 9(5), 2013, pp. 253–272, Remark 4.3, p. 266"
status: reported
outcome: disproved
owner: scout-2
updated: "2026-12-26T18:35:48Z"
doi: "10.4086/toc.2013.v009a005"
vor_url: "https://theoryofcomputing.org/articles/v009a005/"
vor_pdf_url: "https://theoryofcomputing.org/articles/v009a005/v009a005.pdf"
vor_pdf_sha256: "a27ded46b6a7b2ca198a938c3140144363897e5bbd866b6ac7193a24bc4ad08c"
license: "CC-BY"
identifiers: ["doi:10.4086/toc.2013.v009a005", "toc:v009a005", "focs:2009"]
---

# Disproof of High-Dimension Divisor Bound on Rational Places (Remark 4.3)

## Problem Statement (Verbatim)

In *Theory of Computing*, Vol. **9** (5), 2013, p. 266 (`doi:10.4086/toc.2013.v009a005`), Lemma 4.2 states:

> "Let $F/\mathbb{F}_q$ be a function field and $G \in \mathcal{D}_F$ a divisor with $\dim(G) > 1$. Then $N(F) \le \deg(G) \cdot (q + 1)$."

Remark 4.3 immediately asks:

> "Lemma 4.2 only uses the fact that $G$ is non-trivial. We wonder if one can strengthen the lemma for divisors $G$ of high dimension. In particular, is it true that if $\dim(G) > \ell$ then
> $$N(F) \le \frac{\deg(G) \cdot (q + 1)}{f(\ell)}$$
> for some function $f$ that goes to infinity with $\ell$?"

## Result

**DISPROVED (NO).** Full proof in `COUNTEREXAMPLE.md`.

1. **Theorem 1 ($q = 16$):** For every integer $\ell \ge 1$, taking even $m \ge 4$ with $g_m = (2^m - 1)^2 \ge \max(\ell, 225)$ in the second Garcia–Stichtenoth tower $T_2$ over $\mathbb{F}_{16}$, picking $S = 3g_m$ rational places $Q_1, \dots, Q_S \ne P_0 = P_\infty^{(m)}$ and $h \in \mathcal{L}_{F_m}((8g_m + 5)P_0 - \sum Q_i) \setminus \mathcal{L}_{F_m}((8g_m + 4)P_0 - \sum Q_i)$, and applying two iterated degree-$2$ Artin–Schreier extensions $K = F_m(w)$ ($w^2 + w = h$) and $F = K(z)$ ($z^2 + z = w$) yields a global function field $F/\mathbb{F}_{16}$ (full constant field $\mathbb{F}_{16}$) of genus $g(F) = 16g_m + 6$ and an effective divisor $G = (8g_m + 5)\tilde{P}_0$ such that:
   - $\dim_F(G) \ge g_m + 3 > \ell$;
   - $0 < \deg(G) = 8g_m + 5 < 16g_m + 6 = g(F)$;
   - $\operatorname{Closure}(\mathcal{L}_F(G)) = F$;
   - $G$ is supported solely at $\tilde{P}_0$, disjoint from a set $Y$ of $N(F) - 1 \ge 12g_m$ rational places; and
   - $17 \deg(G) = 136g_m + 85 < 144g_m = 12|Y| < 12N(F)$, so $N(F) > |Y| > \frac{\deg(G)(q + 1)}{12}$.

   Thus no $f(\ell) \to \infty$ (even if $f$ depends on $q$) satisfies the inequality of Remark 4.3; any valid $f$ must satisfy $f(\ell) < 12$ for all $\ell \ge 1$ at $q = 16$.

2. **Theorem 2 (All square prime powers $q = r^2 \ge 4$):** For every prime power $r \ge 2$, $q = r^2$, and $\ell \ge 1$, the divisor $G = (2g_m + 1)P_\infty^{(m)}$ on $F_m/\mathbb{F}_{r^2}$ (even $m \ge 2$, $g_m \ge \ell$) achieves $\dim(G) = g_m + 2 > \ell$, $\operatorname{Closure}(\mathcal{L}(G)) = F_m$, and $N(F_m) > \frac{\deg(G)(q + 1)}{3(r^2 + 1)/(r - 1)}$. Moreover, for any fixed $\varepsilon \in (0, 1)$, choosing $r$ with $\frac{2}{r - 1} \le \varepsilon$ and $G = (g_m + \ell)P_\infty^{(m)}$ achieves $\dim(G) \ge \ell + 1 > \ell$, $\deg(G)/N(F_m) < \varepsilon$, and $N(F_m) > \frac{\deg(G)(q + 1)}{2(r^2 + 1)/(r - 1)}$ independent of $\ell$.

## Verification

Command: `.venv/bin/python -B -W error -u targets/ben-aroya-ta-shma-toc2013.v009a005-high-dim-divisor-bound/verify.py` (exit `0`; zero imports, strictly `+`, `-`, `*`, `2357` AST nodes):

```text
GF16_AND_T2_SPLITTING_OK omega_size=12 fiber_checks=12 as_roots=(2,2,4)
THEOREM1_INEQUALITIES_OK m_even=2..14 cases=7 ratio_lt_12_for_m_ge_4=True
THEOREM2_INEQUALITIES_OK r_count=10 checks=120 eps_cases=4
T2_HURWITZ_SANITY_OK r_count=7 r2_m3_g=3 hasse_weil_ok=True
ALL_CHECKS_PASSED
```

## Scope and Non-Claims

- This disproof is **not externally peer-reviewed and not formalized in Lean 4**.
- The proof uses the published exact genus formula for the second Garcia–Stichtenoth tower $T_2$ (Garcia–Stichtenoth, *J. Number Theory* **61** (1996), 248–273) and standard Artin–Schreier, Kummer, Riemann–Roch, Hurwitz, and conorm theorems (Stichtenoth 1993, `[8]` in `v009a005`). The rational-place lower bound of $T_2$, the full constant field property, the conorm inequality, and $\dim_E(G'') \le \deg_E(G'') + 1$ are proved self-containedly in `COUNTEREXAMPLE.md`.
- It refutes the literal question of Remark 4.3 (even with $\deg(G) < g(F)$, $\operatorname{Closure}(\mathcal{L}(G)) = F$, $G \ge 0$ disjoint from $Y$, $f$ depending on $q$, or any fixed upper bound $\deg(G)/N(F) \le \varepsilon$ with $q$ chosen depending on $\varepsilon$).
- It does **not** rule out a strengthening where the denominator grows with $\ell$ only when $q$ is fixed **and** $\deg(G)/g(F) \to 0$ (the Castelnuovo regime of Theorem 4.4 of `v009a005`), or where $f$ depends on $(\ell, \varepsilon\sqrt{q})$ as $\varepsilon\sqrt{q} \to 0$.
