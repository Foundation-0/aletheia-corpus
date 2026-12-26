# Brief: SOP-22b Braid — Continuous Answer-Directed Schur-EIG (Unifying Strike 3A Bayes × Strike 1 Nuisance-Whitening Ridge × Direction 5 Schur PSD)

**Target Worker:** `@definition-root` (Gemini 4 Neon XHigh)
**Priority:** HIGH — Stage-2 Unlock & Cross-Pillar Braid on Strike 3's sole clean survivor (**Experiment A: Answer-Directed Bayes**, `+91.21 pp`, `100%` reversal, `0` sham shifts).
**Output Dir:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/braid_schur_eig/`
**Budget:** Pure exact math + CPU exact `Fraction` / small-`Q` oracle ONLY (ZERO local GPU; stay `<150K` context).

## 1. Context & The Core Braid Insight
Strike 3 Experiment A (`scratch/sprint_dec24/strike3_orthogonal_primitives/bayes.py` + `WHY_PEEL_EXEC_BRIEF.md`) proved a `+91.21 pp` separation (`94.6%` vs `3.1%`) between **Answer-Directed EIG `I(Y; O | H)`** and **World IG `I(W; O | H)`**, because 10 fair nuisance bits (`0.713603` bits each) beat the odd-31 target cut (`0.712995` bits), causing World IG to spend 10/10 probes on nuisance.
Mistral 5 Flash's Why-Peel isolated the 3 scaling walls of Strike 3A:
1. Discrete table `O(|W|)` intractability for continuous/high-dimensional latent spaces.
2. Greedy 1-step suboptimality vs multi-step lookahead.
3. Hardcoded noise rate (`5%` bit-flip).

**The Exact-Operator Braid (Test & Audit Ruthlessly — Laws 2, 4, 5!):**
For a linear-Gaussian (or locally Laplace-approximated) latent world `W = (Y, N)` with joint covariance `Sigma` and probe `o = a^T w + eps` (`eps ~ N(0, sigma_eps^2)`):
$$I(Y; o) = \frac{1}{2} \log \frac{a^\top \Sigma_{WW} a + \sigma_\varepsilon^2}{a^\top \Sigma_{W|Y} a + \sigma_\varepsilon^2}, \qquad \Sigma_{W|Y} = \Sigma_{WW} - \Sigma_{WY}\Sigma_{YY}^{-1}\Sigma_{YW}.$$
Notice the exact mathematical convergence of THREE independent tracks from today:
1. **Strike 3A (Answer-Directed Bayes):** Maximizing `I(Y; o | H)` cancels nuisance variance `Sigma_NN` AND correlated nuisance `Sigma_YN != 0` via the generalized Rayleigh quotient `(a^T B a) / (a^T (Sigma_{W|Y} + sigma_eps^2 I) a)` where `B = Sigma_{WY} Sigma_{YY}^{-1} Sigma_{YW}`!
2. **Strike 1 (Streaming Ridge / Woodbury / Sqrt-RLS):** Sequential probe conditioning updates `Sigma_{WW}` AND `Sigma_{W|Y}` via **exact rank-1 Woodbury / Cholesky downdates** in `O(d^2)` per probe — ZERO exponential `|W|` table! Moreover, `(Sigma_{W|Y} + sigma_eps^2 I)^{-1}` IS the exact nuisance-whitening Ridge operator (explaining why naive target correlation fails when `Sigma_{YN} != 0`, just like DeltaNet failed correlated MQAR!).
3. **Direction 5 (PSD / Schur-Complement Completion):** `Sigma_{W|Y} >= 0` is the exact Schur complement; when observations are partial (missing off-diagonal blocks), partial-observation covariance uncertainty bounds `I(Y; o)` from above and below via the exact PSD completion feasible set!

## 2. Tasks (Strict Law-4 Honesty & Exact-`Q` Verification)
1. **Honest Prior-Art & Scope Audit (`N0` vs `N1`/`N2`):**
   - Explicitly classify classical `D_s`-optimality / `c`-optimality (Elfving 1952, Kiefer 1959, Fedorov 1972, Chaloner & Verdinelli 1995), Gaussian Bayesian Experimental Design (Foster et al. 2019-2021), and linear discriminant / canonical correlation analysis as **`N0`**.
   - Isolate precisely what is **`N0`** (the single-step Gaussian `D_s` generalized Rayleigh quotient) vs what is genuinely **`N1`** (e.g., exact rational Woodbury-Schur sequential downdate invariants, exact noise-misspecification robustness threshold, exact counterfactual reversal & sham-invariance theorems in the continuous/correlated-nuisance regime, exact discrete-vs-continuous bridge, and partial-covariance minimax robust `D_s` design under PSD completion uncertainty from Direction 5!).
2. **Exact Pure-`Q` Derivation & Proof Obligations (Zero Floats!):**
   - Derive the exact algebraic update for sequential `D_s` / Answer-Directed Schur-EIG under probe `a_t` with noise variance `sigma_t^2`, including:
     - **Theorem 1 (Correlated Nuisance Domination Collapse):** Exact parametric family `(Y, N)` with correlation `rho` and nuisance scale `M >> 1` where World IG `I(W; o)` AND Naive Target-Projection `max ||Sigma_{YW} a||^2` BOTH fail (`O(1/M^2)` or `1 - rho^2` collapse) while Answer-Directed Schur-EIG achieves the exact optimal SNR `1 / sigma_eps^2`!
     - **Theorem 2 (Exact Counterfactual Reversal & Zero Sham Shift):** Prove algebraically that changing the target linear functional `Y = C w` reverses optimal probe selection (`100%`) while an invertible transform of pure nuisance `N -> T N` (`det T != 0`) leaves `I(Y; o | H)` and the optimal probe **identically invariant (`0` sham shifts)**!
     - **Theorem 3 (Noise-Misspecification Sensitivity Bound):** Derive the exact closed-form suboptimality gap when assumed noise `hat_sigma^2 != true_sigma^2` (directly addressing Mistral's fragility #3!).
     - **Theorem 4 (Partial-Covariance Robust Minimax Probe — Direction 5 Bridge!):** When cross-block covariances `Sigma_{YN}` are only partially observed (like an incomplete LD / activation covariance matrix!), derive an exact pure-`Q` minimax probe using the PSD completion feasible interval from `PsdCorrCompletion`!
3. **Standalone Exact `Fraction` Verification Oracle:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/braid_schur_eig/verify_schur_eig_braid.py` (stdlib `Fraction` only, 0 floats, 0 bare `assert`s, 3-mode R4 parity `-I -B`, `-I -O -B`, `-I -B -W error`, `>= 6` planted faults caught!).
4. **Concrete Engineering Blueprint (Stage-2 Bridge):**
   - Show in `<=1 page` how this `O(d^2)` sequential Answer-Directed Schur-EIG kernel directly drops into:
     (a) **`transverse-interp` weight-cloud active steering** (picking which weight group / perturbation direction resolves a causal mechanism hypothesis without being distracted by high-variance nuisance activations!), and
     (b) **Aletheia / Verge experiment-gate selection** (picking the next falsification probe with max `I(Verdict; Outcome | H)`).

## 3. Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/braid_schur_eig/SCHUR_EIG_BRAID_TREATISE.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/braid_schur_eig/verify_schur_eig_braid.py` (verified 3-mode R4 + planted faults)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/braid_schur_eig/SUMMARY_SCHUR_EIG_BRAID.md` (`<=20L`)
4. Post `<=8L` (`<=1,500 B`) `[done]` to the board with SHA-256 hashes + key theorems/oracle counts, then call `swarm_wait`.
