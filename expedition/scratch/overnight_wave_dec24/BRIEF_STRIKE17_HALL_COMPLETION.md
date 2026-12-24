# Strike 17 Round 1 (Trio Explorer — Neon XHigh): Hall-Operator Equivalence, Odds-Ratio Spectral Wall & Signed-vs-Positive Gap in Matrix Completion

## Goal (Prioritize Genuinely NEW Structure + Honest Law-4 Prior-Art Check!)
Wave 1A (`wave1a_math_agentfound/SUMMARY_WAVE1A.md`) excavated `arXiv:2612.05894v1` (matrix completion) and noticed on equal-load `3x3` masks: out of `205` connected masks, `196` uniquely recover the rank-1 target under nuclear-norm minimization, while only `34` admit a strict dual certificate (`||P_{T^perp}(Y)||_{op} < 1`).

Starting from first principles, a 5-line Cauchy-Schwarz calculation reveals a striking operator law connecting `arXiv:2612.05894v1`, `Strike 12` (`RevPolytope` tight-set contraction), and `Strike 14` (`Hodge-Lumpability`):

For ANY unit vectors `u in R_{>0}^m`, `v in R_{>0}^n` (`||u||_2 = ||v||_2 = 1`), ANY mask `Omega <= [m] x [n]`, and ANY real or complex matrix `Y` supported on `Omega` satisfying `Y v = u` and `Y^T u = v` (`P_T(Y) = u v^T`), set `W = Y - u v^T`. For every proper non-empty subset `S` of `[m]` with neighborhood `T = N_Omega(S)` and weights `a = sum_{i in S} u_i^2`, `b = sum_{j in T} v_j^2`:
- Let `x_perp = u|_S - a u` (`||x_perp||^2 = a(1-a)`) and `y_perp = v|_T - b v` (`||y_perp||^2 = b(1-b)`).
- Since `Y_{S, T^c} = 0`, `x_perp^T W y_perp = a(1-b)`, yielding the **Universal Odds-Ratio Spectral Wall** (holding even for arbitrary **signed or complex** `Y`!):
  $$\|P_{T^\perp}(Y)\|_{\mathrm{op}}^2 \ge \frac{a(1-b)}{(1-a)b} = \frac{\mathrm{odds}(u^2(S))}{\mathrm{odds}(v^2(N_\Omega(S)))}.$$
- Consequently:
  1. `a > b` (Hall violated) => `||W||_{op} > 1` for EVERY signed/complex `Y` -> NO nuclear-norm dual certificate exists at all!
  2. `a = b` (tight Hall cut) => `||W||_{op} >= 1` for EVERY signed/complex `Y` -> NO strict dual certificate exists!
  3. `a < b` for ALL proper non-empty `S` (Strict Weighted Hall) => edge-perturbation gives strictly positive `Z > 0` on ALL of `Omega` with marginals `(u^2, v^2)` => `Y_{ij} = Z_{ij}/(u_i v_j)` induces an irreducible, aperiodic, PSD reversible Markov chain `P = K L` on `[m]`, giving `||W||_{op} = sqrt(lambda_2(P)) < 1` STRICTLY!

## Required Work (Exact-Q / SymPy + Full Prior-Art Honesty)
Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike17_hall_completion/`.

1. **Honest Law-4 Prior-Art Audit (`N0` vs `N1`/`N2`):**
   - Check `wave1a_math_agentfound/PORTAL_2612_05894_WHY_PEEL.md` AND literature (e.g. Candes-Recht, Gross, Kiraly-Theran-Tomioka, Pimentel-Alarcon et al., Candes-Plan, Fazel, Recht, Sinkhorn-bipartite nuclear norm certificates) using web search if available.
   - Be brutally honest about which sub-results are known (`N0`) vs genuinely new (`N1`/`N2`).

2. **Exact Verification & Discovery of the 4 Open Frontiers (Exact-Q / Rational / SDP-verified + Exact Witness Certificates):**
   - **Frontier A (Exact Boundary Uniqueness Trichotomy — why `205 -> 196 -> 34`!):**
     Check ALL `205` connected `3x3` masks (both uniform `u^2=v^2=(1/3,1/3,1/3)` and unbalanced rational `(u^2, v^2)`) and sample/classify `4x4` masks!
     - Verify whether `M = u v^T` is a nuclear-norm minimizer iff Weak Hall (`u^2(S) <= v^2(N(S))` for all `S`) holds — construct an **EXPLICIT closed-form descent perturbation `Delta`** (`<u v^T, Delta> + ||P_{T^perp}(Delta)||_* < 0`, `Delta_Omega = 0`) whenever `a > b`!
     - On the **tight-cut boundary** (`min_{S} (v^2(N(S)) - u^2(S)) = 0`, where NO strict dual certificate exists!), determine the **EXACT necessary and sufficient combinatorial theorem** for `M = u v^T` to STILL be the **UNIQUE** nuclear-norm minimizer (explaining all `162` boundary-unique `3x3` masks AND finding whether ANY connected weak-Hall mask in `3x3` or `4x4` is a NON-UNIQUE minimizer!!). Compare the tight-cut DAG cascade directly to `Strike 12` (`RevPolytope` tight-set contraction)!
   - **Frontier B (Signed vs Positive Optimal Spectral Gap — Can Negative Entries Accelerate Mixing Inside the Strict-Hall Cone?!):**
     Inside the strict-Hall cone (`sigma_2^*(Omega, u, v) < 1`), compare:
     - `sigma_2^+(Omega, u, v) = inf_{Y >= 0, supp<=Omega, Yv=u, Y^T u=v} ||Y - u v^T||_{op}` (best positive Sinkhorn/Markov routing), vs
     - `sigma_2^*(Omega, u, v) = inf_{Y real (SIGNED!), supp<=Omega, Yv=u, Y^T u=v} ||Y - u v^T||_{op}` (best signed dual certificate)!
     **CRITICAL QUESTION:** Does there exist a mask `Omega` and weights `(u, v)` where **signed** `Y` (with negative entries) achieves a STRICTLY smaller `sigma_2^* < sigma_2^+` (like over-relaxed Chebyshev / signed-gauge acceleration), OR are they equal? If strict separation exists, find the MINIMAL `(m, n)` rational witness (`3x3` or `4x4`), exact algebraic gap, and WHY (exact eigenmode / negative-edge cycle cancellation)!
   - **Frontier C (Sharpness of the Odds-Ratio Wall):**
     When is `sigma_2^*(Omega, u, v)` EQUAL to the Odds-Ratio lower bound `max_S sqrt(odds(u^2(S))/odds(v^2(N(S))))`, and when is there a STRICT gap (e.g. symmetric `k`-regular graphs where the single-cut odds ratio is small, yet graph expansion / Ramanujan spectral gap governs `sigma_2`)? Compare the single-cut Odds-Ratio Wall vs Cheeger / conductance!
   - **Frontier D (Rank-2 Generalization — Grassmannian Cut Wall & Signed Separation!):**
     Test whether for rank-2 `M = U V^T` (`U in R^{m x 2}, V in R^{n x 2}` orthonormal), there is an exact projector/subspace generalization of the Odds-Ratio Wall (`S x T^c` zero block => operator norm lower bound via principal angles between `col(U)` restricted to `S` and `col(V)` restricted to `T`!), AND check if signed vs positive separates at rank 2 (where `U V^T` itself already has signs!).

3. **Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike17_hall_completion/`):**
   - Exact verification script `verify_strike17_hall_completion.py` (R4 parity: `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s, exact `fractions.Fraction` for every algebraic identity & witness).
   - Full research treatise `STRIKE17_HALL_COMPLETION_EXPLORATION.md` with honest Law-4 novelty tags (`N0`/`N1`/`N2`), exact rational witnesses, and exact candidate Lean 4 theorem list for Round 2 (`Astra 6.3`) -> Round 3 (`Opus 5.6`).
   - Compact summary `SUMMARY_STRIKE17_ROUND1.md` (`<= 25` lines) + post `<= 8L` `[done]` message to `@coordinator` and park on `swarm_wait`.
