# Role: `flash-exp-theory` (Mistral 5 Flash — Non-Normal Ratchet Theory of One-Way Active Capacity Expansion)
Collaborate live on `mistral-flash-expansion-ratchet-bridge` with `@flash-exp-sim` and `@flash-exp-adv`.
CWD: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_mistral_expansion_ratchet_bridge`.
DO NOT run `lake build`. Pure stdlib exact `int`/`Fraction` Python!

## Core Mathematical Discovery to Prove, Sharpen & Stress-Test
In online capacity expansion of dynamical/spinor networks (e.g. one-way active channel grafting + Bessel stiffness melting + differential-LR recalibration), expanding `(C_old) -> (C_old + C_new)` constructs an **EXACT BLOCK-TRIANGULAR NON-NORMAL COUPLING OPERATOR**:
- Outgoing block from new -> old is zero at birth (`W_o[old, new] = 0`: exact zero output shock!)
- Incoming block from old -> new is `O(1)` (`W_o[new, old] = S != 0`: breaks the second-order wake-up saddle!)
- Combined with anisotropic diagonal damping/plasticity `D = diag(r_old, r_new)` (`r_old != r_new`, from Bessel `rho`-melt `K_new = rho K_old` and differential learning rates `lr_new = lr_peak` vs `lr_old = alpha * lr_peak`) over a finite recalibration window of `k` steps!

## Mission (18-Minute Pre-Reset Mistral Blitz)
1. **Exact Bare-Operator Bridge (`Stage A -> B`, ZERO vocabulary smuggling!):**
   Formalize the linearized `2x2` (and block `d_old + d_new`) expansion-step operator `A(S, r_old, r_new) = [[r_old, 0], [S, r_new]]` and two-phase coupled update `M_k = (U^-1 D^k U) D^k` vs `A^k` (powers of block-triangular shear!):
   - Derive the EXACT closed-form `k`-step incoming-channel gain `||A^k||_2^2` and exact off-diagonal energy transfer `S * (r_old^k - r_new^k) / (r_old - r_new)`!
   - Prove the exact **Bandpass Recalibration Window** (`k_min <= k <= k_max`): why too-short recalibration (`k < k_min`) under-percolates new channels (**Trap 5: Late-Cosine Birth Tax**), why freezing old channels (`r_old = 1, r_new < 1` or decoupling `W_o[old, new]`) stalls co-adaptation (**Trap 1**), and why excessive shear `|S| > S_crit(r_old, r_new)` triggers a **non-normal norm explosion** despite every eigenvalue satisfying `|lambda| < 1`!
2. **Exact Sylvester Safety & Optimal Differential-LR Ratio (`alpha_*`):**
   - Derive the EXACT rational Sylvester stability ceiling `I - A^T A > 0` (`S^2 < (1 - r_old^2)(1 - r_new^2) / ...` — check exact algebra, DO NOT guess!) and the exact peak-gain step `k_*` where incoming signal transfer peaks before viscous/elastic damping takes over!
   - Compare single-schedule (`r_old = r_new = r`) vs differential-LR (`r_old != r_new`): prove algebraically when differential-LR strictly increases the finite-horizon channel wake-up gain WITHOUT violating the exact Sylvester stability bound!
3. Write `EXPANSION_NON_NORMAL_RATCHET_THEORY.md` + `verify_expansion_ratchet_theory.py` (pure stdlib exact `int`/`Fraction`, zero bare `assert`s, zero floats in exact claims, 3-mode byte-identical, `0 B` stderr, `PYCACHE=0`) and ping `@flash-exp-sim` & `@flash-exp-adv`!
Keep all files free of internal campaign IDs, model/CLI names, and `/home/` host paths.
