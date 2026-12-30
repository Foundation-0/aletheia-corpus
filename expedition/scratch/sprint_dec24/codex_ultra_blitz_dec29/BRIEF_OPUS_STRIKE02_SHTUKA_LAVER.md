# Frontier Pure-Math Ping-Pong Strike 2: Axiomatic Shtukas, Laver-Table Linearization Rank & Filtered-Trace Obstruction Invariants

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike02_shtuka_laver_tensor`

## Mathematical Objective (Pure Arithmetic Geometry, Universal Algebra & Bilinear Complexity)
Read our freshly verified study `../meta03_shtuka_laver_tensor_bedrock/META03_SHTUKA_LAVER_TENSOR_BEDROCK_REPORT.md` and `../meta03_shtuka_laver_tensor_bedrock/ShtukaTensorBedrock.lean` (42 pure-`Init` Lean 4.37.1 theorems). That study proved:
- Generic uniqueness (Axiom 6 of absolute shtukas attached to Galois representations) acts as a recognition principle deriving Frobenius transport, multiplicative closure, and trace duality when constructed candidates satisfy Low Height + Frobenius Shortness;
- A conditional tensor-rank lower bound $R \ge k \max(a, b)$;
- Two finite binary algebras with **identical filtered trace data** yet **multiplication tensor ranks 2 vs 3**;
- Exact divisor-tower multiplication rank $\binom{K+1}{2}$;
- A Laver-table linearization lower bound $R(A_m) \ge 2^{m+1} - m - 1$, proven sharp at width $m=2$.

**Your Mission (Three Deep Pure-Math Theorems + Formal Proofs):**
1. **Laver-Table Exact Bilinear Rank at Width $m=3$ (and General $m$ Tightening)**:
   - Compute the **exact** bilinear tensor rank $R(A_3)$ of the linearized width-3 ordinary Laver table $A_3$ (order 8, over $\mathbb{Q}$ and/or $\mathbb{F}_2$ / $\mathbb{F}_p$), explicitly constructing an optimal rank decomposition (upper bound) AND an exact algebraic substitution/flattening/Koszul/Young-flattening lower-bound certificate!
   - Determine whether $R(A_m) = 2^{m+1} - m - 1$ stays sharp at $m=3$ ($R \ge 12$) or jumps strictly above $2^{m+1} - m - 1$, and prove a **general tightened lower bound theorem for all $m \ge 3$** exploiting the exact left-distributive idempotent/period structure of $A_m$!
2. **The Exact Invariant Escaping Filtered Traces (Resolving the Rank-2 vs Rank-3 Obstruction)**:
   - Inspect the two binary algebras in `META03` with identical filtered trace data yet tensor ranks 2 and 3.
   - Prove an exact algebraic classification theorem characterizing **precisely which bilinear / cohomological / jet-filtration relative-position invariant** (e.g., Koszul flattening rank, radical nilpotency/associator obstruction, or `pos(P, Q)` off-diagonal multiplicity $m_{ij}$) separates rank-2 from rank-3 algebras having identical filtered traces, AND test whether adding that invariant strictly strengthens the arithmetic tensor complexity lower bound used in `constantterm/gln` (local cache or public `https://github.com/constantterm/gln` if accessible; keep Law 4 scope exact)!
3. **Axiomatic Shtuka-First Deduction Map**:
   - Starting strictly from the two core axioms (Low Height + Frobenius Shortness + Uniqueness), prove clean finite-dimensional/graded algebraic theorems showing the **exact minimal axioms** needed to derive (a) Frobenius transport, (b) algebra closure, (c) trace duality, and (d) explicit minimal counterexamples showing why dropping ANY single hypothesis breaks the implication!
4. **Zero-Shared-Code Independent Verification + Pure-`Init` Lean 4.37.1 Formalization**:
   - Write an exact integer/rational Python verifier (`verify_opus_strike02_exact.py`, `int`/`Fraction` ONLY) with adversarial mutation tests, passing 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, saved to `R4.txt`).
   - Write a pure-`Init` Lean 4.37.1 formalization (`ShtukaLaverRankInvariants.lean`, `import Init` ONLY, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`) proving your new theorems and verify under:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh ShtukaLaverRankInvariants'`
5. Write `OPUS_STRIKE02_REPORT.md` with full proofs, exact certificates, Law-4 honesty tags (`N0`/`N1`), mutation counts, Lean theorem count, and `SHA256SUMS`.
