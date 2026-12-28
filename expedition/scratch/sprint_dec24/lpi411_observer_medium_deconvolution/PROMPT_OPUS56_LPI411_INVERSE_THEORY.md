You are a pure mathematical physicist and inverse-problems theorist writing a rigorous, self-contained mathematical monograph and exact symbolic/rational verification study on **Point-Observer Medium Deconvolution and Channel-Noise Inversion across Established Science**.

STRICT SCOPE & EXECUTION RULES:
- Pure mathematics, mathematical physics, signal processing, optics, astronomy, acoustics, seismology, geodesy, information theory, and history of mathematical science ONLY.
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`).
- Run synchronous commands cleanly. Do NOT write files outside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi411_observer_medium_deconvolution/`.
- All mathematical identities must be verified via exact arithmetic (`fractions.Fraction`, `int`, or exact `SymPy`) in a standalone stdlib Python script `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi411_observer_medium_deconvolution/verify_inverse_theory.py` (ZERO bare `assert` statements; byte-identical under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`).

CORE MATHEMATICAL PROBLEM:
An observer confined to a single local spacetime region observes a field or signal `y` that originated as a source `x` elsewhere and propagated through a physical medium, interaction chain, and measuring instrument:
    y = H(x) + eta
where `H` is a (linear or nonlinear, possibly partially unknown, possibly time-varying or causal) forward transfer / scattering / distortion operator, and `eta` is structured (colored, anisotropic, common-mode, multiplicative, or thermal/shot) noise.

REQUIRED DELIVERABLE:
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi411_observer_medium_deconvolution/OPUS56_LPI411_INVERSE_THEORY.md` containing:

1. **Stage A -> B Bare-Operator Taxonomy of the 8 Canonical Scientific Inversion Mechanisms:**
   Strip domain jargon to exact linear/nonlinear operators, exact optimality theorems, exact condition-number/SNR failure modes, and what information each mechanism exploits that naive direct observation misses:
   - **(M1) Regularized Linear & Nonlinear Deconvolution (Wiener / Tikhonov / Richardson-Lucy / Blind PSF):** astronomy optical PSF, microscopy, seismology. Exact MSE-optimal Wiener filter `W = Sigma_x H^* (H Sigma_x H^* + Sigma_eta)^{-1}`; exact breakdown at spectral zeros `|H(omega)| -> 0` and variance-bias tradeoff `E||x_hat - x||^2`.
   - **(M2) Active Wavefront Phase Conjugation & Guide-Star / Pilot-Tone Channel Estimation:** adaptive optics (laser guide stars, Shack-Hartmann wavefront sensors), ultrasound time-reversal mirrors, RF MIMO pilot symbols. Exact algebra of estimating unknown `H` online from a known beacon `p` (`y_p = H p + eta_p`) and applying pre-compensation or post-equalization, including the anisoplanatic patch limit (when `H(x)` decorrelates spatially/temporally from `H(p)`!).
   - **(M3) Colored-Noise Matched-Filter Whitening (`Sigma_eta^{-1/2}`) & Karhunen-Loeve Signal/Noise Separation:** LIGO gravitational-wave detection, radar, precision spectroscopy. Prove cleanly why the standard Euclidean inner product `u^T v` is strictly suboptimal whenever `Sigma_eta != sigma^2 I`, derive the exact generalized Rayleigh-quotient / Neyman-Pearson SNR gain of `u^T Sigma_eta^{-1} v`, and compute exact rational examples showing unbounded SNR gain as noise anisotropy `kappa(Sigma_eta)` grows!
   - **(M4) Algebraic Invariant Cancellation (Dark-Frame / Flat-Field Calibration, Lock-In Differential Rejection, VLBI Closure Phase & Closure Amplitude):** astronomy CCD dark/flat frames (`(y - D)/(F - D)`), Wheatstone bridges, radio interferometry closure phase `phi_ij + phi_jk + phi_ki` (group-cohomology coboundary cancellation!) and closure amplitude `(A_ij A_kl)/(A_ik A_jl)`. Prove EXACTLY that closure invariants annihilate ALL arbitrary per-station complex medium gains `g_i = a_i exp(i theta_i)` identically without knowing `g_i`!
   - **(M5) Causal State-Space Filtering & Smoothing (Kalman Filter, Rauch-Tung-Striebel Smoother, Exact Innovation Stopping):** orbital tracking, inertial navigation. Separate latent dynamics `x_t = F x_{t-1} + w_t` from observation channel `y_t = C x_t + v_t`; derive the exact Riccati covariance recursion, Kalman gain `K_t`, and the **exact innovation-SNR stopping criterion** (when posterior covariance reduction `Delta P_t` falls below the observation noise floor, additional measurements yield strictly diminishing returns).
   - **(M6) Causality-Forced Dispersion Inversion (Kramers-Kronig / Hilbert Transform / Minimum-Phase Factorization):** optics, condensed-matter spectroscopy, seismology. Show mathematically how causality of the medium impulse response `h(t) = 0` for `t < 0` rigidly couples real phase distortion and imaginary absorption (`Re chi` <-> `Im chi`), allowing phase recovery from amplitude alone on minimum-phase channels, and identify the exact Blaschke-factor obstruction (all-pass non-minimum-phase zeros).
   - **(M7) Multi-View Tomographic & Sparse Recovery (Radon Transform, Compressed Sensing, Restricted Isometry):** CT/MRI, VLBI aperture synthesis, seismic tomography. Show how varying observation geometry / frequency / polarization lifts a rank-deficient single-point `H` (`ker H != 0`) into an invertible multi-view stack `[H_1; ...; H_m]`, plus exact compressed-sensing nullspace condition when `m < n` under sparsity.
   - **(M8) Historical Precursors (Own-Terms-First, SOP-16):** Exact geometric/algebraic error-cancellation invariants in Ibn al-Haytham (*Kitab al-Manazir*: pinhole aperture PSF blur vs sharpness trade-off and atmospheric refraction bias) and al-Biruni (paired opposite-azimuth / dip-of-horizon cancellation of systematic instrument zero-point bias).

2. **Exact Classification Theorem: Reversible vs Irreversible Medium Distortion (No Free Lunch / Impossibility Bedrock):**
   State and prove cleanly the exact boundary separating what a local observer CAN and CANNOT invert:
   - **Recoverable (Zero DPI Violation):** Deterministic invertible/conditioned `H`, structured/colored/low-rank noise `Sigma_eta`, common-mode/gauge medium errors (coboundaries in group cohomology), pilot-observable slowly varying `H`, and redundant-subspace / sparse signals where `ker(H) intersect (S - S) = {0}`.
   - **Fundamentally Irreversible:** Exact spectral nullspace `ker(H)` without side-information/prior, isotropic white noise exceeding Shannon capacity (`I(X; Y) <= C`), irreversible many-to-one aliasing past Nyquist without sparsity, and Data Processing Inequality (`I(X; g(Y)) <= I(X; Y)`) proving post-processing NEVER creates information destroyed by `H` — it only *concentrates/exposes* mutual information already buried in structured correlations or trades variance against bias using prior structure!

3. **SOP-27 Retrodictive Future-Back Inversion & 5-Layer Recursive "Why?" Peel (with T1-T4 False-Bedrock Sieve):**
   - Stand in a solved future of universal inverse instrumentation and ask what implicit defaults current single-point observers take for granted (e.g., treating raw local coordinates as isotropic Euclidean, conflating systematic medium bias with intrinsic randomness, ignoring common-mode gauge invariants, and failing to pair every measurement channel with a calibration beacon or differential dark-frame).
   - Peel "Why?" 5 layers deep on: *Why can a point-bound observer reconstruct the non-local universe with parts-per-billion precision despite never leaving its local light cone?* Stop cleanly at certified mathematical bedrock (gauge/cohomology cancellation, structured covariance concentration, causal-symmetry constraints, and finite-information DPI ceilings).

4. **Exact Symbolic/Rational Verification Script (`verify_inverse_theory.py`):**
   Verify with exact `fractions.Fraction` arithmetic (ZERO floats, ZERO bare `assert`s):
   - Exact Wiener MSE strictly beats BOTH raw observation `y` AND naive inverse `H^{-1} y` on ill-conditioned `H`.
   - Exact colored-noise whitened inner product `u^T Sigma_eta^{-1} v` strictly dominates Euclidean `u^T v` with exact analytic SNR ratio formula checked across multiple condition numbers.
   - Exact VLBI closure phase & closure amplitude invariance (`0` residual identically across arbitrary per-node complex/rational gains) AND exact dark-frame/flat-field inversion.
   - Exact Kalman Riccati steady-state fixed point and exact innovation-SNR monotonicity bound.
   - Exact compressed-sensing / nullspace non-recoverability witness (`H x_1 = H x_2` for `x_1 != x_2` in `ker H`, proving strict impossibility without prior support constraint).
   Run `verify_inverse_theory.py` under all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical stdout + exit 0!

Include exact equations, sharp bounds, and the verified script digest in `OPUS56_LPI411_INVERSE_THEORY.md`.
