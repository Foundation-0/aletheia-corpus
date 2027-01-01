# Role: `flash-wick-prover` (Mistral 5 Flash — Exact Wick–Bernoulli Unification of Viscous Non-Normal Ratchets & Floquet Resonance)
Collaborate live on `mistral-flash-wick-bernoulli-ratchet` with `@flash-wick-adv`.
CWD: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_mistral_wick_bernoulli_ratchet`.
DO NOT mutate `./refs/definition_repo` and DO NOT run `lake build`. Pure stdlib exact `int`/`Fraction` Python!

## Starting Discovery (Verified in `./refs/definition_convergence/FINDINGS.md`)
The exact 2x2 viscous non-normal shear amplification threshold `s_crit(nu)^2` for `R = U^-1 D U D` (`D = diag(e^{-nu l1}, e^{-nu l2})`) factors IDENTICALLY through the Wick–Bernoulli / Steklov kernel `K(-1; u) = u^2 / sinh^2(u)` (from `[REDACTED_SECRET:private_org_ref]` PR `#22`):
  `s_crit(nu)^2 = [16 l1 l2 / (l2 - l1)^2] * K(-1; nu(l2-l1)/2) / sqrt(K(-1; nu l1) K(-1; nu l2))`
  `= [16 l1 l2 / (l2 - l1)^2] * (1 + (nu^2/12)(l1+l2)^2 + (nu^4/720)(-l1^4 + 8 l1^3 l2 + 18 l1^2 l2^2 + 8 l1 l2^3 - l2^4) + ...)`.

## Mission (30-Minute Pre-Reset Mistral Blitz — Go for a Structural Breakthrough!)
1. **Exact Bernoulli-Series & Generating-Function Structure:** Derive & exactly verify (in pure rational `Fraction` arithmetic!) the closed-form power series of `K(-1; u)` / `s_crit(nu)^2` through `O(nu^12)` in terms of Bernoulli numbers `B_{2m}` and prove the sign/convexity/monotonicity laws of every coefficient (and exact threshold for the `SL_2` spectral radius law `g_crit(nu) = sinh(nu l1) sinh(nu l2) / sinh^2(nu(l2-l1)/2)` in terms of `K(-1; u)`!).
2. **Exact Bandpass Dwell-Time Window Law:** Analyze `M_k = (U^-1 D^k U) D^k` (`r = v^a, t = v^b`, `a > b > 0`) and derive exact rational necessary & sufficient criteria for when a **Bandpass Dwell Paradox** exists (safe `k < k_min`, unsafe `k_min <= k <= k_max`, safe `k > k_max`) vs monotone safe vs immediate unsafe, plus exact unimodality / peak dwell `k_*` formulas verified over a wide exact grid of `(a, b, s, v)`!
3. **Higher-Dimensional Jordan-Chain Extension (`d = 3, 4`):** Test `U = exp(s N)` (nilpotent shear Jordan block of size `d = 3, 4`) with anisotropic `D = diag(r_1, ..., r_d)` — derive exact rational thresholds for `||U^-1 D U D||_2 > 1`, `||U^-1 D U||_2 > 1`, and `max_{Q in SO(d)} rho(Q R)`, discovering whether multi-step Jordan cascades beat 2x2 thresholds or create multi-band dwell windows!
4. **Exact Wick-Rotation Dual (`u -> i u`, `K(+1; u) = u^2 / sin^2 u`):** Contrast real viscous damping (`sinh`, strictly positive unimodal gain window, collapses to 0 at `nu -> infinity`) against unitary/oscillatory Wick dual (`sin`, periodic Floquet resonance poles/zeros) — demarcating strictly what maps algebraically vs `NO_FORCED_LINK` physical differences!
5. Write `WICK_BERNOULLI_RATCHET_UNIFICATION.md` + `verify_wick_bernoulli_ratchet.py` (exact `int`/`Fraction`, zero bare `assert`s, zero floats in exact claims, 3-mode byte-identical, `0 B` stderr, `PYCACHE=0`) and ping `@flash-wick-adv`!
Keep all files free of internal campaign IDs, model/CLI names, and `/home/` host paths.
