# Drafts: Erdős #311 (NOT POSTED)

Nothing below has been posted anywhere. Both drafts are for Raz to edit and send himself.

---

## 1. Comment for https://www.erdosproblems.com/forum/thread/311

A small improvement on the upper end of the rate, together with a proof that the method behind it cannot go much further. With $\delta(N)$ the least nonzero $|1-\sum_{n\in A}1/n|$ over $A\subseteq\{1,\ldots,N\}$ and $c_*=\liminf(-\log\delta(N))/N$,

$$c_*<0.81272134509199892,$$

against $(\sqrt{25849}-73)/108=0.8127429817\ldots$ in the fifteen-factor manuscript (isitsolved 2612.01445, 17 December revision), a drop of about $2.164\cdot10^{-5}$. None of this touches convergence, or even whether $c_*>0$.

The starting point is Sawin's product argument (post 7308): at a prime $p\in(N/3,N]$ the pole of the error at $p$ has a half-unit label $2\cdot\mathbf 1_{p\in A}+\mathbf 1_{2p\in A}$, and when labels coincide across records $p$ drops out of a denominator. Fixed products lose information at their ends, because a window sees only part of the label word a prime carries through successive records, and minimising each window separately lets one prime choose incompatible continuations. So the proof follows one prime through one word, from its first appearance until it crosses $3p$, and averages six weighted forms $X,\ X-Y,\ X-Z,\ X-Y+Z,\ X-Y-Z,\ X+Y-Z$ in consecutive record errors over an irregular sequence of records with a shift-invariant weight, so geometric growth of record heights is never assumed. The only distributional input is three crossing counts with leading terms $1,\tfrac12,\tfrac13$ from the prime number theorem. A dynamic programme over the four possible crossing durations gives a closed form, and the bound comes down to the crossing of two rational functions of the record ratio $q$, near $q=1.07608507528125$. The same endpoint also follows from fixed integer exponents, a 655-record product of degree $757976713988725475901370$ whose boundary loss is below $2\cdot10^{-20}$.

The more useful part may be where this stops. Seven label words with exact rational masses satisfy every relaxed inequality at $c=0.8127213450919989$, strictly, for any nonnegative integer combination of the same six forms, and one infinite label continuation avoids all six cancellations modulo every prime above 22. That sits about $2\cdot10^{-17}$ below the endpoint, so more degree, longer records or further cofactor layers will not take this architecture to $0.80$. It is a statement about the relaxation, which throws away exact completion of a common numerator, and not a lower bound on $c_*$; I suspect that discarded completion is where any real progress below $0.8127$ has to come from.

Two smaller things in the same package. The cutoffs with $-\log\delta(n)\ge(1-\alpha)n$ have upper density at most $4\alpha$ for $0\le\alpha<1/6$, so $\delta(n)>e^{-9n/10}$ on a set of lower density at least $3/5$ (the fifteen-factor manuscript has $2900/13279$). In the other direction, $-\log\delta(N)\ge(1-o(1))\,N/b(N)$ with $b(N)$ the first height at which the reciprocal subset sums of $\{1,\ldots,k\}$ take at least $N$ values, by sieving a small positive numerator and finishing the remainder with dyadic denominators; since $b(N)=(\log N)^{1+o(1)}$ this does not force $c_*>0$.

On checking: 72 theorems are formalised in Lean 4.33.1 with Mathlib, no `sorry`, axioms within `propext`, `Classical.choice`, `Quot.sound`, replayed with `leanchecker --fresh`. They cover the finite arithmetic (the gap $1/\operatorname{lcm}(1,\ldots,N)$, Sawin's three-factor product), the endpoint $c<0.81272134509199892$ from limiting crossing counts, the seven-word dual witness and its continuation, and the $4\alpha$ density bound with the two prime number theorem limits as an explicit hypothesis. That actual reciprocal subsets produce those counts (record extraction, the prime number theorem, a shift estimate) is a paper proof and is **not** formalised; neither are the 655-record product, which two independent exact-arithmetic checkers verify, or the converse. The arguments, certificates and original Lean proofs were produced with AI models (OpenAI Codex, `gpt-6.3-astra`) under my direction and audited by another model (Claude Opus 5.5); no human has refereed any of it, which is the main reason for posting here. Corrections very welcome.

- Paper proof and replay material: https://github.com/Foundation-0/math0/pull/185 (`studies/erdos-open-progress/erdos-311/`, see `REPORT.md`, `ideas/DUAL.md`, `NEIGHBORS.md`, `baseline/REPORT.md`)
- Lean package: https://github.com/Foundation-0/math0/tree/palomar/erdos-311-record/studies/erdos-311-record

---

## 2. Short announcement (X / GitHub)

**X (≤280 characters):**

> Erdős #311: liminf −log δ(N)/N < 0.81272134509, down ~2.16e-5 from (√25849−73)/108, plus a dual witness showing the method stops at 0.8127213450919989. Core in Lean 4 + Mathlib, 72 theorems, 0 sorry. Not yet refereed. https://github.com/Foundation-0/math0/pull/185

**GitHub (release note / discussion):**

> **Erdős #311: $c_*<0.81272134509199892$ and the limit of the product method**
>
> For $\delta(N)$ the least nonzero distance from 1 of a reciprocal subset sum over $\{1,\ldots,N\}$, $\liminf(-\log\delta(N))/N<0.81272134509199892$, about $2.164\cdot10^{-5}$ below $(\sqrt{25849}-73)/108$. The proof follows each upper-third prime through one label word across an irregular sequence of records and averages six integer forms, rather than minimising fixed windows that let a prime choose incompatible continuations. A seven-word dual witness shows the same architecture cannot pass $0.8127213450919989$, $2\cdot10^{-17}$ below the endpoint. Also: $\delta(n)>e^{-9n/10}$ on a set of lower density at least $3/5$, and $-\log\delta(N)\ge(1-o(1))N/b(N)$.
>
> The finite arithmetic, the endpoint from limiting crossing counts, the dual witness and the density bound are checked in Lean 4.33.1 with Mathlib (72 theorems, no `sorry`, standard axioms, `leanchecker --fresh`); the reduction from reciprocal subsets to those counts is written and not formalised. Produced with AI models under human direction, AI-audited, not yet refereed by a human. Convergence, and positivity of $c_*$, stay open.
>
> Proof: [Foundation-0/math0#185](https://github.com/Foundation-0/math0/pull/185) · Lean: [`palomar/erdos-311-record`](https://github.com/Foundation-0/math0/tree/palomar/erdos-311-record/studies/erdos-311-record)

---

### Notes for Raz before posting

- The forum comment speaks in the first person ("under my direction", "I suspect"). Edit if you want "we". The "I suspect" sentence about exact completion is an interpretation, not a result; cut it if you'd rather not speculate on the thread.
- The #317 density bound ($6\alpha$, lcm-threshold variant) is deliberately absent. It is already in open PR #165, and the Lean package mentions it only as a disclaimer.
- The X post rounds the bound to 0.81272134509 so it fits in 280 characters. The exact strict constant is 0.81272134509199892.
- The comparison is with an unrefereed manuscript that was not independently audited. The forum comment names it as a manuscript so nobody reads it as a published record.
