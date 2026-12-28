# Codex Cloud Wave-2 Strike #14: Complete Classification of Sadhu (2027) Conjecture 9.1 Counterexamples & New Exact Infinite Zarankiewicz Families (`arXiv:2608.07607v2`)

## Context (PROVEN BREAKTHROUGH FROM WAVE 1!)
In Wave 1, you disproved **Conjecture 9.1 of Ankan Sadhu** (*A congruence obstruction to Roman's bound for Zarankiewicz numbers*, *Discrete Mathematics* **350**, 2027, `arXiv:2608.07607v2`, Nov 19, 2026) by proving:
$$z(10, 61; 3, 6) = 301 \quad (\text{Conjecture 9.1 predicts } 302)$$
and the exact infinite family $z(10, 61 + 36j; 3, 6 + 3j) = 301 + 180j$ ($\forall j \in \mathbb{N}$) in `Init`-only Lean 4.37.1!

## Wave-2 Mission: Turn One Counterexample Family into a Landmark Complete Classification Theorem!
Go strictly beyond $m=10, s=3, c=89$:
1. **Sweep ALL other parameter families of Sadhu's Conjecture 9.1 (`arXiv:2608.07607v2`):**
   - Check $m = 10, s = 3$ for OTHER $c \equiv 2 \pmod 3$ in $1 \le c \le 3T/5$ (e.g. $c = 86, 83, 80, \dots$ and other $\lambda = t - 1$: $\lambda \in \{1, 2, 3, 4, 5, 6, 7, 8\}$!): **WHERE EXACTLY does Conjecture 9.1 first fail, and how large can the defect $\operatorname{Rom}(m, T-c) - 1 - z(m, T-c; s, t)$ grow?!** Can you prove an **unbounded defect** or an exact **2-parameter infinite counterexample family**?
   - Check larger $m \in \{11, 12, 13, 14, 16, \dots\}$ for $s = 3$ (e.g., Steiner quadruple systems $3$-$(10,4,1)$, $3$-$(14,4,1)$, $3$-$(16,4,1)$, and general $3$-$(m, 4, \lambda)$ designs!) AND check **$s = 5$** (e.g., $5$-$(12, 6, 1)$ Witt design $W_{12}$!! Wait: $m=12, s=5, \lambda=1$ has the classical Mathieu $M_{12}$ Steiner system $S(5,6,12)$ with $T = 132$ blocks! Does Sadhu's Conjecture 9.1 FAIL on the Witt design $S(5,6,12)$ too?!).
2. **Prove a General Structural Obstruction Theorem (NOT just one matrix!):**
   - Identify the **EXACT general combinatorial/integer-programming obstruction** that forces $z(m, T-c; s, t) \le \operatorname{Rom}(m, T-c) - 2$ (or $-k$!) whenever the column-weight linear constraint from Roman's bound has no realizable simple $s$-packing / degree-regular incidence matrix!
   - Formalize BOTH the **general universal obstruction theorem** AND **new exact infinite families / new counterexamples** (e.g., $s=3$ other $(m,c,\lambda)$ AND/OR $s=5$ Witt design $S(5,6,12)$!) in **`Lean 4.37.1` (`import Init` ONLY, 0 `sorry`, 0 `axiom`, 0 `native_decide`)**!
3. **Zero-Shared-Code Exact Verification:** Independently verify every construction, triple/5-tuple histogram, and upper-bound exclusion in exact integer Python (`int` / `fractions.Fraction`, zero floats, zero bare `assert`s).
4. **CRITICAL TIMING RULE (Avoid 18m Cloud Stream Disconnect!):** Target **12–15 minutes** total runtime so your complete markdown deliverable streams cleanly in one shot without timing out! Include exact theorems, exact counterexample tables, complete `Lean 4.37.1` source, complete Python verifier source, and 3-layer Why-Peel!
