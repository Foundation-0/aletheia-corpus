Design, build, and execute a self-contained, exact-`ℤ`/`ℚ` (Python stdlib ONLY: `fractions.Fraction`, `math`, `json`, `hashlib`, `pathlib`, `itertools` — ZERO floats in exact assertions, ZERO third-party packages, ZERO bare `assert`s) Stage-1 scientific discovery & falsification suite in `$HOME/Projects/expedition/scratch/hwi603_quasicrystal_invariants/` testing **Exact Non-Smooth, Quasicrystal (Fricke–Vogt / Pisot), & Scale-Invariant Ratio Operators vs Linear Spectral / Smooth Baselines**.

### Scientific Objective & Hypotheses (Exact-Operator Formulation, Zero Metaphor)
Standard linear Fourier/polynomial filters capture smooth periodic structure cleanly, yet fail or suffer non-vanishing Diophantine spectral leakage on aperiodic quasicrystalline, phase-locked multi-clock, and multiplicatively scale-warped signals (the exact mathematical class behind Weber–Fechner / Stevens sensory invariance and aperiodic biological/physical rhythms). Build an exact-`ℚ` computational tomography (`verify_hwi603_invariants.py`) writing deterministic sorted JSON `HWI603_QUASICRYSTAL_INVARIANTS_CERT.json` across 5 rigorous suites:

1. **Suite A — Exact Fricke–Vogt Trace-Map Invariant for Fibonacci Quasicrystals (`SL₂(ℤ)` Transfer Matrices):**
   - For the 1D Fibonacci substitution $A \mapsto AB, B \mapsto A$ with exact transfer matrices $T_0, T_1 \in SL_2(\mathbb{Q})$ at coupling $c \in \mathbb{Q}$ (e.g., $T_0 = \begin{pmatrix}E & -1\\ 1 & 0\end{pmatrix}, T_1 = \begin{pmatrix}E - c & -1\\ 1 & 0\end{pmatrix}$ so $\det T_0 = \det T_1 = 1$), define $x_n = \operatorname{tr}(M_n)$ where $M_{n+1} = M_n M_{n-1}$.
   - Verify **exact trace-map recursion** $x_{n+1} = x_n x_{n-1} - x_{n-2}$ and **exact Fricke–Vogt invariant** $I(x_{n}, x_{n-1}, x_{n-2}) = x_n^2 + x_{n-1}^2 + x_{n-2}^2 - x_n x_{n-1} x_{n-2} - 4 = c^2$ across $n = 0 \dots 12$ for multiple exact rational $(E, c)$ pairs (including $c = 0$ periodic, $c = 1/2, 1, 3/2, 2$ aperiodic), proving **0/1 exact drift** across all substitution generations!
   - **Adversarial Perturbation Kills:** Perturb any single trace value or break $\det = 1$ (non-unimodular / noisy substitution) or scramble generation order -> verify $I$ jumps off $c^2$ (`100%` kill rate)!
   - **Exact Escape-to-Infinity (Cantor Spectrum Gap) Witness:** Verify Kohmoto–Kadanoff–Tang escape criterion: if $|x_n| > 2$, $|x_{n+1}| > 2$, and $|x_{n} x_{n+1} - x_{n-1}| > 2$, then $|x_k|$ grows strictly monotonically without bound (proving $E$ lies strictly in a spectral gap of the Fibonacci quasicrystal!), contrasting with exact bounded-orbit energies (e.g., $E = c/2$ or $c = 0, |E| \le 2$).

2. **Suite B — Exact Pisot–Fibonacci Inflation vs Periodic Linear DFT Leakage Wall:**
   - Construct exact rational Fibonacci Sturmian words $w_n \in \{0, 1\}^{F_n}$ for $F_n \in \{13, 21, 34, 55, 89\}$.
   - Prove exact **Cassini identity** $F_{n+1} F_{n-1} - F_n^2 = (-1)^n$ and **exact balance property** (every two equal-length factors of $w_n$ differ in number of `1`s by at most `1`, i.e., Sturmian discrepancy $\le 1$!).
   - Compare exact integer/rational **periodic autocorrelation / exact DFT energy concentration** (using exact rational cosine/sine or exact circular-shift autocorrelation $R(k) = \frac{1}{N}\sum_{t} \tilde{w}_t \tilde{w}_{t+k}$ over $\mathbb{Q}$, avoiding floats!) on:
     (i) a strictly periodic crystal of equal density, vs
     (ii) the Fibonacci quasicrystal $w_n$ (showing exact nonzero lag-$k$ defect across EVERY nontrivial period $1 \le k < F_n$, with exact minimal defect occurring strictly at Fibonacci lags $k = F_m$ where the defect decays algebraically by Cassini/Pisot contraction, NOT vanishing at any integer period!).
   - Compare against **matched random permutation nulls** (exact deterministic PRNG seeded permutations preserving exact count of `1`s): show the Fibonacci quasicrystal has **strictly smaller** factor-balance discrepancy (`<= 1` vs `>= 3` on nulls) AND strictly sharper Fibonacci-lag autocorrelation concentration than `100%` of matched density-preserving permutations!

3. **Suite C — Exact Weber–Fechner / Stevens Multiplicative Scale & Cross-Ratio Invariants vs Additive Linear Operators:**
   - Given positive rational stimulus sequences $x = (x_0, \dots, x_{m-1}) \in \mathbb{Q}_{>0}^m$ subjected to:
     (a) multiplicative rescaling $x \mapsto \lambda x$ ($\lambda \in \mathbb{Q}_{>0}$),
     (b) Stevens power-law warping $x \mapsto \lambda x^p$ ($p \in \{1, 2, 3\}$), and
     (c) projective Möbius reparameterization $x \mapsto \frac{a x + b}{c x + d}$ ($ad - bc \ne 0$).
   - Prove exact-$\mathbb{Q}$ invariance (`0/1` residual) of:
     - Weber ratio operator $W_t(x) = \frac{x_{t+1} - x_t}{x_t}$ under ALL $\lambda > 0$ (while additive linear $\Delta x_t = x_{t+1} - x_t$ drifts by $(\lambda - 1)\Delta x_t \ne 0$),
     - Stevens second-order ratio-of-ratios / multiplicative curvature $S_t(x) = \frac{x_{t+2} x_t}{x_{t+1}^2}$ (invariant under ALL exponential trends $x_t = A r^t$, annihilating geometric growth to `1` exactly — the exact multiplicative twin of $\Delta^2$!),
     - Exact projective cross-ratio $\mathrm{CR}(x_0, x_1, x_2, x_3) = \frac{(x_0 - x_2)(x_1 - x_3)}{(x_0 - x_3)(x_1 - x_2)}$ under ALL non-degenerate Möbius maps ($ad - bc \ne 0$) — while BOTH additive $\Delta$ and Weber $W_t$ break!
   - **Matched Negative Controls:** Verify all three invariants immediately detect non-invariant distortions (additive offset breaks $W_t$ and $S_t$ while preserving $\Delta$ and $\mathrm{CR}$; quadratic nonlinear warp breaks $\mathrm{CR}$).

4. **Suite D — Exact Farey / Stern–Brocot Coupled Multi-Clock Phase-Locking & Arnold-Tongue Separation:**
   - Model two coupled exact-rational clocks at frequency ratio $\rho = p/q \in \mathbb{Q}$ vs Fibonacci convergent approximants $F_k/F_{k+1}$ approximating $1/\varphi$.
   - Verify exact Farey-mediant adjacency $|p_1 q_2 - p_2 q_1| = 1$, exact integer beat period $q$, and exact Diophantine separation gap $|\rho - p/q| \ge \frac{1}{q(q + \dots)}$ proving Fibonacci convergents maximize worst-case distance from ALL low-order rational resonances $p/q$ ($q < F_k$) — explaining mathematically why biological/mechanical multi-clock avoidance of destructive harmonic locking converges to Fibonacci/noble ratios!

5. **Suite E — Honest Scope & Falsification Boundary (Where Linear/Smooth Operators Win!):**
   - Test a pure periodic rational triangle/square harmonic wave and a smooth quadratic polynomial $p(t) = a t^2 + b t + c$ (zero multiplicative scale warp, exact period $P$): verify exact periodic circular autocorrelation hits exact `1` at lag $P$ and $\Delta^3 p(t) \equiv 0$, whereas the multiplicative Stevens curvature $S_t$ is non-constant (`≠ 1`) and the Fibonacci lag structure has no special advantage! Explicitly report this honest boundary in `honest_scope_boundaries`.

### Strict Verification & Hygiene Requirements
1. Write ONLY inside `$HOME/Projects/expedition/scratch/hwi603_quasicrystal_invariants/`:
   - `verify_hwi603_invariants.py` (ZERO bare `assert`s! Collect structured check dicts `{name, passed, detail}` and exit nonzero if `failures > 0`!)
   - `HWI603_QUASICRYSTAL_INVARIANTS_CERT.json` (deterministic `sort_keys=True`, NO timestamps/host paths!)
2. Run `3× -I` parity verification:
   - `python3 -I -B verify_hwi603_invariants.py`
   - `python3 -I -O -B verify_hwi603_invariants.py`
   - `python3 -I -B -W error verify_hwi603_invariants.py`
   Verify ALL 3 exit `0`, `failures=0`, and produce bit-identical `HWI603_QUASICRYSTAL_INVARIANTS_CERT.json` SHA-256!
3. Run `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check "$HOME/Projects/expedition/scratch/hwi603_quasicrystal_invariants"` and verify `PASS` (`0` leaks, `0` bare asserts, `0` pycache).
4. Write a concise key=value receipt to `$HOME/Projects/expedition/scratch/hwi603_quasicrystal_invariants_receipt.txt`:
   `TOTAL_CHECKS=...`, `FAILURES=0`, `CERT_SHA256=...`, `FRICKE_VOGT_DRIFT=0`, `FRICKE_PERTURB_KILLS=...`, `STURMIAN_BALANCE_PASS=...`, `NULL_DOMINANCE=...`, `CROSS_RATIO_MOBIUS_PASS=...`, `HONEST_LINEAR_BOUNDARY=...`, `PY_3X_PARITY=PASS`, `AUDIT_CHECK=PASS`.
