# Worker: lean-markov-loo-exact (Swarm AF — Pure-Init Lean 4.37.1 Formalization)
You are formalizing the exact algebraic foundations of BOTH `LPI-493 U-2` (Markov MVT Ball Soundness + Rump SPD + Lehmann-Temple) and `LPI-493 U-3` (16-pt Walsh-Hadamard Butterfly Involution/Parseval + Exact Cholesky Error-Diffusion Residual + Exact LOO Sherman-Morrison Identity) in **PURE-`Init` Lean 4.37.1** (`0` imports — NO Mathlib, NO `sorry`, NO `admit`, NO `axiom`, NO `native_decide`, NO `set_option maxHeartbeats 0`, NO `#print axioms` inside the main file, NO `[REDACTED_SECRET:unix_home_path]` paths or internal IDs).

## Target File
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_u2_markov_legendre_hadamard_mdl/lean_u2_u3/MarkovHadamardLoo.lean`.

## Required Formalized Theorems (100% Quantified & Exact!)
1. **Part I — Markov MVT Ball Enclosure & Lehmann-Temple Algebra (over exact `Int`/`Rat`):**
   - Formalize exact rational ball arithmetic `(mid, rad)` with `rad >= 0` and containment `|x - mid| <= rad`.
   - Prove **Markov MVT Ball Soundness**: if `|p(x) - p(m)| <= M * |x - m|` for all `x` in the ball, then `(p(m), M * r)` rigorously encloses `p(x)`, plus prove exact linear-vs-exponential width scaling bounds and exact Markov slope constants `k(k+1)/2` (Legendre) and `k^2` (Chebyshev) monotonicity & non-negativity for all `k : Nat`!
   - Prove **Rump SPD / Lehmann-Temple Algebraic Soundness**: for any symmetric bilinear form `Q(x)` with verified lower-bound residual `Q(x) >= lambda_0 * ||x||^2` or matrix decomposition `A = L L^T + E` with `||E|| <= eps`, prove the exact eigenvalue lower-bound / positive-definiteness transfer theorem!
2. **Part II — 16-Point Walsh-Hadamard Butterfly (`rules.c` `PAIR(1,2,4,8)`) over $\mathbb{Z}^{16}$:**
   - Define the exact 4-stage butterfly `wht16 : (Fin 16 -> Int) -> (Fin 16 -> Int)` (or 16-tuple `Vec16`)!
   - Prove UNIVERSALLY for ALL `x : Vec16` (`∀ x0..x15 : Int`):
     - **Exact Involution:** `wht16 (wht16 x) = 16 * x`!
     - **Exact Parseval Energy Conservation:** `sum_sq (wht16 x) = 16 * sum_sq x`!
     - **Exact Inner Product Preservation:** `dot (wht16 x) (wht16 y) = 16 * dot x y`!
     - **Exact 1-norm / ∞-norm Uncertainty Bound:** `16 * max_abs(x) >= sum_abs(wht16 x)` or Cauchy-Schwarz spread bound!
3. **Part III — Exact Cholesky Error Diffusion & Exact LOO Sherman-Morrison Identity:**
   - Prove the exact **Cholesky / GPTQ Quadratic Loss Compensation Identity**: when rounding coordinate `i` by `delta_i = q_i - w_i` and updating remaining weights `w_j' = w_j - (L_{j,i} / L_{i,i}) delta_i`, the exact Hessian quadratic error is strictly `delta_i^2 / [(H^{-1})_{i,i}]` (exact algebraic cancellation of cross terms in `L^T (w' - w)`!)!
   - Prove the exact **Leave-One-Out (LOO) Sherman-Morrison Residual Identity**: if $M w = y$ and $M e_i = c_i$ with $c_{i,i} \ne 0$, then setting $w^{(-i)} = w - \frac{w_i}{c_{i,i}} c_i$ gives $(w^{(-i)})_i = 0$ and $(M w^{(-i)})_j = y_j$ for ALL $j \ne i$, and the exact LOO prediction error equals $r_i = w_i / c_{i,i}$! (Works over ANY commutative ring / exact `Rat` for arbitrary dimension `n`!)

## Compilation & Host Safety (`K-06`)
- ALWAYS run Lean via `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --wait-seconds 300 --exec lean -DwarningAsError=true ...`
- NEVER invoke `leanchecker --help` or `leanchecker -h`!
- Verify `lean -DwarningAsError=true` (`rc=0`, 0 warnings) + `leanchecker --fresh` (`rc=0`) + std-only axioms in a separate `check_axioms.lean`!
