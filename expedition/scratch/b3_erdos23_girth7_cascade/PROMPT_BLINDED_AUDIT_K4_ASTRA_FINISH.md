You are an adversarial, strictly independent mathematical referee auditing the read-only snapshot in `$HOME/.cache/aletheia-snaps/b3_k4_audit/`:
- `probe_erdos23_neighbors.py`
- `ERDOS23_NEIGHBORS_CERT.json`
- `ERDOS23_WHY_PEEL_AND_NEIGHBORS.md`

TIME BUDGET (CRITICAL — DO NOT TIMEOUT!): You have 300s total. Do NOT spend >150s running slow exhaustive Python loops — run ONLY concise, targeted independent checks (<= 60s total compute), then spend the rest writing your COMPLETE, rigorous final audit report as your final message!

REQUIRED SECTIONS IN YOUR FINAL REPORT:
1. **15-line Executive Verdict Block** at the very top:
   - `VERDICT_K4`: `PASS` / `PASS_WITH_SCOPE_TIGHTENING` / `FAIL` (exact reason)
   - `VERDICT_U2_STABILITY`: `PASS` / `PASS_WITH_SCOPE_TIGHTENING` / `FAIL`
   - `VERDICT_U3_B25`: `PASS` / `PASS_WITH_SCOPE_TIGHTENING` / `FAIL`
   - Exact numbered list of EVERY P0 (blocking soundness/math bug), P1 (scope/normalization/verifier-hardening gap), and P2 (minor/exposition) finding.
2. **Audit of `k = 4` (`odd girth >= 9 => D_2(G) <= N^2/81`)**:
   - Graph-to-4-colour reduction soundness for ALL finite graphs `G` (with-replacement 5-point sampling, repeated vertices, isolates, disconnected graphs).
   - Completeness of the 59,417 labelled patterns / 777 orbits and exact match of the 73 tight orbits to `C_9`.
   - Cut validity (79 cuts, nonnegative weights summing to 1, `>= D_2/N^2`).
   - Exact rational PSD check across all 14 blocks and slack check (distinguishing single-ordering scores vs sum over 120 orderings!).
   - Verifier tamper/parsing hardening findings (e.g., decimal/float JSON parsing risk if replacement payload alters hash, confirming supplied certificates have no decimals).
3. **Audit of `U-2` (Degree-variance stability `650 eps` for `n=7`, `2942 eps` for `n=9`) + Equality Classification**:
   - Exact algebra & finite-`N` with-replacement validity of `Var(deg) <= C * eps`.
   - Separate from the certificate audit, include a crisp, rigorous proof (or obstruction) showing whether exact regularity `d(v) = 2N/n` for odd girth `>= n` (`n = 7` or `n = 9`) forces `G` to be a balanced blow-up of `C_n`! (Check carefully: does `d(v) = 2N/7` with odd girth `>= 7` force balanced `C_7` blow-up for ALL `N`, or could there be a disconnected union or Petersen/other graph?! Verify EVERY step of that short proof adversarially — e.g., what about `N = 0` or `C_7 \sqcup C_7`? Wait: `C_7 \sqcup C_7` has degree `2 = 2(14)/14 = N/7`, NOT `2N/7 = 4`!! Check exact edge/distance-shell counting!).
4. **Audit of `U-3` (`#C_5 <= N^5/50500 => D_2 <= N^2/25` and `1/49 + (2/5) S`)**:
   - Exact `#C_5` normalization comparison against `math0#309` (`1/60000`) and certificate soundness.
5. **Audit of `U-4` & `U-5`**.

STYLE RULES: ZERO em dashes (U+2014) and ZERO en dashes (U+2013). Do NOT modify any file in the snapshot directory.
