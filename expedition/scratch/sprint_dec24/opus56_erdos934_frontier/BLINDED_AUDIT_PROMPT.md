# Blinded Adversarial Mathematics Audit: Erdős Problem 934 Upper Bounds (`h_3(4) = 71` & `limsup h_t(d)/d^t < 3/2`)

You are an adversarial pure-mathematics referee performing a **blinded, zero-trust audit** of a submitted proof manuscript (`ERDOS934_FRONTIER_PROOFS.md`) and verifier (`verify_erdos934.py`) located in your read-only working directory.

## Mission: Try as Hard as Possible to BREAK Every Lemma, Step, Edge Case, and Claim!
1. **Audit Theorem 1 (Exact Upper Bound & `h_3(4) = 71`):**
   - Check EVERY inequality, quantifier, edge-case ($d=1$, $d=2$, $t=2$, $t=3$, disconnected graphs, graphs with vertices of degree $< d$, multiple components, trees, double-counting of edges across distance layers $L_0, L_1, \dots, L_t$, boundary edges with one endpoint in $L_{t-1}$ and one in $L_t$, and edges INSIDE $L_{t-1}$!).
   - Verify whether the claim $m \le d_u R + (d + d_u/2)(d-1)^{t-1}$ has ANY subtle gap, hidden regularity assumption, off-by-one error, or missing case!
   - Specifically verify whether `HasFarEdges G t` in the proof matches the exact standard Erdős 934 / CCJK22 / KMP26 definition (two edges $uv, wx$ such that every pair $(a, b) \in \{u,v\}\times\{w,x\}$ has $\operatorname{dist}_G(a, b) \ge t$, so `¬ HasFarEdges G t` means every pair of edges has $\min_{a \in e_1, b \in e_2} \operatorname{dist}_G(a, b) \le t - 1$).
   - Check the derivation of `h_3(4) <= 71` (hence `h_3(4) = 71` combined with $O_4$ having 70 edges and $\Delta = 4$, `¬ HasFarEdges O_4 3`) AND `h_3(5) <= 146`, `h_3(6) <= 262`, `h_4(3) <= 58`!
2. **Audit Theorem 2 (`limsup h_t(d)/d^t < 3/2` for every fixed `t >= 2`):**
   - Scrutinize EVERY step of the proof by contradiction!
   - Look ruthlessly for hidden gaps in compactness / subsequence extraction, density/stability steps, edge-counting near the boundary $L_{t-1}$ / $L_t$, triangle-free / girth assumptions, or $o(d^t)$ error absorption!
   - Is Theorem 2 completely airtight, or does it have a subtle gap/unproved step? If there is ANY gap, pinpoint the exact line and give either a counterexample to that intermediate lemma or the exact missing hypothesis!
3. **Audit `verify_erdos934.py`:**
   - Check for bugs, vacuous checks, hidden floats, bare `assert`s, or discrepancy between the coded definition and the manuscript definition.
   - Check novelty/prior-art honesty: is Theorem 1 genuinely sharper than CCJK22 Proposition 13 (`(3/2)|E(T_{t,d})|`) and Theorem 6 (`(3/2)d^t + 1`), and does it genuinely settle `h_3(4) = 71` (where KMP26 proved `h_3(4) >= 71`)?

## Output Format (Concise, Brutally Honest Referee Report)
Output your final verdict cleanly at the top as ONE of:
- `VERDICT: PASS_BOTH` (both Theorem 1 / `h_3(4)=71` AND Theorem 2 are mathematically airtight, zero gaps),
- `VERDICT: PASS_T1_FAIL_T2` (Theorem 1 / `h_3(4)=71` is completely airtight, but Theorem 2 has a gap — specify exact line & gap),
- `VERDICT: FAIL_T1` (Theorem 1 has a gap or error — specify exact line & counterexample/gap).
Follow with line-by-line verification of every lemma in Theorem 1, every lemma in Theorem 2, and the verifier audit.
