# Palomar Submission #9 Readiness Spec — All-$r$ Genus-1 CM Modular ASD for the Bala Sums

**Status:** `PREP / PRE-FORMALIZATION` (2026-12-15, honest gate — **NOT yet ready for live Palomar form submission**)

## 1. Target Results
- **Theorem 1 (all-$r$ genus-1 CM ASD):** For $c=-4$, every $m\in\mathbb{Z}$, $n\ge1$, prime $p\ge5$, $r\ge2$:
  $$(Q_a\Delta)_r\in p^{2r-1}\mathbb{Z}_p,\qquad Q_a=1-paL+p^3L^2,$$
  for $s=3$ with $a=a_p(y^2=x^3+1)$ and $s=4$ with $a=a_p(y^2=x^3-x)$. Sharp at $p=m=13$, $n=5$ (orders exactly $[3,5,7,9]$ at $r=2..5$).
- **Theorem 2 ($s=6$ split Jacobian):** $J(W^2=u^6-1)\sim E_3(+1)\times E_3(-1)$ over $\mathbb{Q}$; with $b=(\frac{-1}{p})a$: equal traces give $2r-1$; always $(Q_aQ_b\Delta)_r\in p^{2r-2}\mathbb{Z}_p$ for $r\ge4$, sharp at $p=7$, $m=-1$, $n=1$ (orders 6, 8 at $r=4,5$); no single integer trace unifies the eigenspaces ($10\not\equiv 38 \pmod{49}$).
- **Theorem 3 (exact $p=5$ locus):** the $5^{3r}$ tower through depth $R$ holds exactly on $\bigcup_{b\in B_s^*}(b+5^{R+2}\mathbb{Z}_5)$, $B_s^*=\{0,-4\}$ for $s=1,2$ and $\{0\}$ for $s\ge3$.
- **Canonical repository:** `Foundation-0/math0` Draft PR [#114](https://github.com/Foundation-0/math0/pull/114), branch `feat/bala-cm-asd-genus1`, commit `b2597887a7a8beb76bd33f3f1b6736aa5a1eec23`, directory `results/bala-cm-asd-genus1/`.

## 2. Verification State (strict boundary)

| Layer | Status |
|---|---|
| Lean 4.36.0, pure `Init` (`bala_full_lean`) | **Certified.** `Bala.fiveAdicLocus` / `Bala.fiveAdicLocusQ` plus `Bala.rationalClassification` / `Bala.integerClassification`: 274 theorems, `11 [] + 263 [propext]`, `leanchecker --fresh` RC=0, zero Mathlib, zero sorry |
| Lean 4.36.0, pure `Init` (`CmAsdCore.lean`, in PR #114) | **Certified algebraic core only:** 12 identities, `7 [] + 5 [propext]` (e.g. `poisson` constant-mode numerator identity — not the full formal-series $PF=-4y$) |
| Theorems 1 & 2 | Written all-$r$ proofs (`FINDINGS.md` §§1–4) + 2,090 exact checks + independent blinded replay 13/13 PASS; analytic steps prose-only |
| Theorem 3 | Written proof + `verify_locus.py` (40 lifts through $R=5$, 1,620 ball samples, 936 bounds, 3 negative controls) + now also Lean-certified via `Bala.fiveAdicLocus(Q)` |
| Inert staircase $\lfloor5r/2\rfloor-2$ (409/409, $r\le8$) and $Q_a^{(2)}Q_a^{(1)}\Delta_r\ge3r-4$ (268/268), $s=2$ $4r-1$ tower | **Empirically verified conjectures** with an explicit Dwork-crystal / Tate-twist mechanism — NOT proved |

## 3. Exact Missing Lean Lemmas Before Palomar #9 Promotion
1. **$U(h)$ continuity:** the unit ratio $U(h)=W(ph+b)/W(h)$ extends continuously to $\mathbb{Z}_p$ ($U(h+p^d)\equiv U(h)\bmod p^{d+1}$) in the inert case.
2. **Formal-series $PF=-4y$:** the Poisson-kernel factorization in $\mathbb{Z}_p((t))[z,z^{-1}]$ (the Lean `poisson` check covers only the constant-mode numerator identity).
3. **CM formal-group Frobenius:** $p\ell(t)-a_p\ell(t^p)+\ell(t^{p^2})\in pt\mathbb{Z}_p[[t]]$ on the formal groups of $y^2=x^3+1$, $y^2=x^3-x$, together with the Cartier/weight reduction and integration-by-parts infrastructure.
4. Packaging: `Challenge.lean`, pinned toolchain, `leanchecker --fresh` RC=0, CI green, blinded audit PASS.

## 4. Honest Promotion Path
Promote to a live Palomar form only after item 3 is kernel-checked end-to-end; until then Theorems 1–2 stand as written proofs with exhaustive exact verification, and the staircase / Tate-twist tower stay labelled conjectures.
