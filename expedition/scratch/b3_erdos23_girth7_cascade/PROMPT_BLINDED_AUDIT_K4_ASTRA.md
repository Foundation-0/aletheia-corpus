You are an adversarial, strictly independent mathematical referee auditing a newly claimed computational proof package in read-only snapshot directory `$HOME/.cache/aletheia-snaps/b3_k4_audit/`:
- `probe_erdos23_neighbors.py`
- `ERDOS23_NEIGHBORS_CERT.json`
- `ERDOS23_WHY_PEEL_AND_NEIGHBORS.md`

DO NOT trust any claim in the write-up. Your mission is to try to BREAK every single mathematical and algorithmic step, from first principles, by inspecting the code, verifying exact rational arithmetic, checking the graph-theoretic soundness of every colour/forbidden-triple/cut/PSD reduction, and testing whether any subtle gap, hidden assumption, unverified diagonal/off-diagonal averaging factor, or vacuity flaw exists.

AUDIT CHECKLIST (MUST ANSWER EVERY ITEM WITH EXACT LINE NUMBERS & INDEPENDENT CHECKS):
1. **Theorem `k = 4` (`odd girth >= 9 => D_2(G) <= N^2/81`)**:
   - Check the exact graph-to-4-colour reduction: how are vertices coloured from a fixed root/pair (`walk length 1, 2, 3, far` or exact definition in code/doc)? Prove or falsify that EVERY triple in `forbidden_triples` is genuinely impossible in ANY finite graph `G` of odd girth `>= 9` (including self-loops, degenerate/repeated vertices in the 5-point sample `v_1..v_5`, disconnected graphs, vertices of degree 0!).
   - **CRITICAL CHECK ON DIAGONAL / REPEATED VERTICES**: Does `probe_erdos23_neighbors.py` bound `D_2(G)` for ALL finite `N` (exact `N^2/81` with ZERO `o(N^2)` error, via blow-up / sampling with replacement!), OR only asymptotically (`N^2/81 + o(N^2)`)? Check carefully whether the cut-averaging identity and 5-point tuple sum hold identically WITH REPLACEMENT (so diagonal tuples `v_i = v_j` are included and satisfy all forbidden-triple rules and PSD quadratic forms!).
   - Check completeness of the 777 patterns: could there be a valid 5-tuple colour/adjacency configuration in an odd-girth-`>= 9` graph that is MISSING from the 777 patterns?
   - Check the 79 cuts: is EVERY cut genuinely a valid bipartition `V(G) = A \sqcup B` (or randomized family of bipartitions) whose expected monochromatic edge density `m_c(G)` is `>= D_2(G)/N^2`? Check whether the convex combination weights of cuts are nonnegative and sum to 1 (or exact denominator)!
   - Check the 14 PSD blocks: does `probe_erdos23_neighbors.py` verify exact rational positive semidefiniteness (e.g., exact LDL^T / Cholesky / Gram `L D L^T` over `Fraction`/`int` with `D >= 0`) for ALL 14 blocks, AND verify exact polynomial identity between `1/81 - \sum w_c m_c`, the PSD quadratic forms, and nonnegative slacks on ALL 777 patterns?
   - Check the "tampered certificate" remark: is there any slack/check that fails to reject a subtly tampered certificate?
2. **Theorem `U-2` (Degree-variance stability `<= 650 eps` for `n=7` and `<= 2942 eps` for `n=9`)**:
   - Check exact algebra of `Var(deg) <= C * (1/n^2 - D_2/N^2)` (including normalization of degree `d(v)/N`, scaling by `N`, with-replacement validity for all finite `N`, and whether the extra slack / quadratic form is verified rigorously).
3. **Theorem `U-3` (`#C_5 <= N^5/50500 => D_2 <= N^2/25` and trade-off curve `1/49 + (2/5) S`)**:
   - Check exact `#C_5` normalization (ordered homomorphisms vs labelled vs unlabelled copies — factor of `10`!!), check whether `1/50500` uses the SAME `#C_5` definition as `math0#309` (`1/60000`), and verify the exact certificate.
4. **Theorem `U-4` & `U-5`**: Check whether any claims overreach.

Output your full audit report ONLY as your final response (do NOT write files inside the read-only snapshot). Begin your response with a 15-line executive verdict block containing:
- `VERDICT_K4`: `PASS` / `PASS_WITH_SCOPE_TIGHTENING` / `FAIL` (with exact reason)
- `VERDICT_U2_STABILITY`: `PASS` / `PASS_WITH_SCOPE_TIGHTENING` / `FAIL`
- `VERDICT_U3_B25`: `PASS` / `PASS_WITH_SCOPE_TIGHTENING` / `FAIL`
- Numbered list of every P0 (blocking soundness/math bug), P1 (scope/normalization/missing-proof gap), and P2 (minor/exposition) finding.
- ZERO em dashes (U+2014) and ZERO en dashes (U+2013).
