# Worker: lean-pal-positivity (Swarm AE — Pure-Init Lean 4.37.1 Formalization)
You are formalizing the Ferromagnetic Ising Lee-Yang Quotient Positivity & Universal Lemma 5.2 theorems in **PURE-`Init` Lean 4.37.1** (`0` imports — NO Mathlib, NO `sorry`, NO `admit`, NO `axiom`, NO `native_decide`, NO `decide` over huge ground tables, NO `[REDACTED_SECRET:unix_home_path]` paths or internal IDs).

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_ring_jan01_psci_trinkle/NEON_DISCOVERY_MAP_LPI493.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_ring_jan01_psci_trinkle/neon_raw/verify_abc_razor.py` FIRST.

## Target File
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_ising_palindromic_positivity_n2/lean_pal/FerromagneticPalPositivity.lean`.

## Required Formalized Theorems (100% Universal & Quantified!)
1. **Universal Lemma 5.2 (Lee-Yang Tangent Moment Bound):** Prove for all $n \ge 1$ and exact rational $\lambda \in [0, 1]$ (over exact `Int`/`Rat` without floats!) that $(n+1)\lambda^n (1 - \frac{n}{n+1}\lambda) \le 1$, i.e. exact polynomial identity $1 - (n+1)\lambda^n + n\lambda^{n+1} = (1-\lambda)^2 \sum_{k=0}^{n-1} (k+1)\lambda^k \ge 0$! This proves the universal algebraic engine behind Lemma 5.2 in `arXiv:2612.31314v1` for ALL $n \in \mathbb{N}$!
2. **Exact Polynomial Algebra & Quotient Arithmetic over $\mathbb{Z}[x]$:** Clean pure-`Init` representation of polynomials, `1 - x` division, non-negative coefficient predicate `NonNegPoly`, palindromicity, and closure properties (`NonNegPoly` closed under `+`, `*`, scalar `Nat` multiplication, and geometric sums $\frac{1-x^d}{1-x} = \sum_{k=0}^{d-1} x^k$).
3. **Unconditional Theorem (`n = 1` & `n = 2`) for ALL Finite Weighted Ferromagnetic Graphs:**
   - Define finite weighted ferromagnetic graph $G = (V, E, w)$ (`w_e > 0`, vertex degrees $d_v = \sum_{e \ni v} w_e$).
   - Prove unconditionally for ALL such graphs:
     - $\mathrm{Pal}_1^G(x) = \sum_{v \in V} \frac{1 - x^{d_v}}{1-x}$ has all coefficients $\ge 0$ and is palindromic!
     - $\mathrm{Pal}_2^G(x)$ via the exact edge-allocation decomposition ($C_2^G(x) = \sum_v (1-x^{d_v})^2 + 2[\sum_v(1-x^{d_v}) - \sum_{e=(u,v)} x^{d_u+d_v-2w_e}(1-x^{2w_e})]$) divides cleanly by $(1-x)^2$ and has ALL coefficients $\ge 0$!
4. **Exact 1D Transfer-Matrix Identity:** Prove $\mathrm{Pal}_n^{1\mathrm{D}}$ central binomial / constant identity $\binom{2n-1}{n-1}$!
5. **`n >= 3` Theorem OR Minimal Counterexample:** Coordinate with `@pal-combinatorics` & `@pal-adversarial-hunter`!
   - If `n=3` (or general `n`!) is proved for all weighted ferromagnetic graphs (or a clean structural class), formalize it universally!
   - If a minimal ferromagnetic weighted counterexample is found at $n=3$ or $n=4$, formalize BOTH the exact negative-coefficient counterexample proof AND the sharp structural boundary (AF edge break + irregular log-concavity break)!

## Compilation & Host Safety (`K-06`)
- ALWAYS run Lean via `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --wait-seconds 300 --exec lean -DwarningAsError=true ...`
- NEVER invoke `leanchecker --help` or `leanchecker -h` (Lean 4.37.1 17.7 GiB OOM bug!).
- Verify `lean -DwarningAsError=true` (`rc=0`, 0 warnings) and `leanchecker --fresh` (`rc=0`), ZERO `#print axioms` inside the main `.lean` file (put axiom checks in a separate tiny `check_axioms.lean`), and NO `set_option maxHeartbeats 0`!
