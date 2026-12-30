# Task: Independent Zero-Shared-Code Numerical & Exact-Algebraic Audit of `Foundation-0/continuum#102` and `#104` (CPU-Only)

You are an independent cross-family verification worker (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, normal speed — zero GPU, zero Lean, zero pushes/commits).

## Raw T⁰ Inputs (READ-ONLY — Do NOT Copy Code From Them; Re-Derive Independently!)
- Excavation report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/PR102_PR104_EXCAVATION_REPORT.md`
- Full raw T⁰ files of `#102` (`23d10fd`) and `#104` (`91db554`):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/heads/`
  (inspect `REPAIRED_WALL.md`, `REPAIRED_WALL_PROOF.md`, `ROTATION.md`, `PARTICLES.md`, `CONNECTIONS.md`, and note the claimed numbers in `inner_horizon.py`, `verify_rotation.py`, `regularity_ladder.py`, `check_connections.py` — then write **zero-shared-code** independent verifiers from scratch!).

## Working Directory & Interpreter
Put all new scripts and outputs in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/audit_pr102_pr104_astra/`
Python interpreter: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (has NumPy 2.5.5, SciPy, SymPy 1.14.0; DO NOT install packages).

## Exact Verification Strikes (Zero-Shared-Code, Falsifiable)
1. **Strike N1 — Multi-Resolution, Multi-Ray & Parameter Sweep of `#102` Repaired Logarithmic Wall & `#104` Saturation-Exponent Master Ladder (`B1`, `B3`, `C10`):**
   - `#104`'s `regularity_ladder.py` ran only at one parameter set (`M=1, beta=0.5, P=4`), one grid spacing (`dx=0.05`), and on the last outgoing ray only!
   - Build a clean, independent characteristic double-null / Ori-type ODE/PDE integrator (test BOTH an explicit RK4 AND an independent higher-order/implicit/SciPy `Radau` or adaptive step solver, at **multiple resolutions** `dx = 0.05, 0.025, 0.0125` + multiple outgoing rays starting strictly inside the trapped region `r_0 > r_-` + multiple parameter sets `(M, beta, P)` and charge `Q`):
     - Test the repaired log wall (`sigma = 1`, `w = e^{-beta H}`): does `M_v -> (kappa r_- / (2 W_-))(r_-^2/beta - 1)` converge under grid refinement, does `M(v)` stay strictly linear in `v` (not exponential mass inflation!), and does the `R_VV` regularity boundary `P` hold across rays & resolutions?
     - Test the soft-wall saturation-exponent family `sigma in {1/4, 1/3, 1/2, 2/3, 1}`: measure fitted exponents for `M ~ v^{1/sigma}` and `R_VV ~ v^{P + (2 - 3 sigma)/sigma}` across multiple rays and grid refinements! Report Richardson extrapolation / convergence order and flag ANY discrepancy, slow convergence, pre-asymptotic bias, or counterexample!
     - Test the `#104` §2.4 exponential-tail bounded window (`gamma/kappa < c/(1+c)` vs `gamma/kappa > 2`, which `#104` explicitly flagged as outside `#102`'s Hypothesis (B)) and §2.5 charged-wall scaling `d ln T / d ln r = 1 - sigma (3 - Q^2 / (2 m r - Q^2))` and `#102` charged threshold `Q^6 > (2187/1024) beta M^4`!
2. **Strike N2 — Independent Exact & Numerical Check of `#102` Rotation No-Go Theorems 3.1–3.4 (`B2`, `C11`):**
   - Independently re-derive (both symbolically with SymPy / exact `Fraction` AND numerically with an independent ODE shooting/Sturm-Liouville solver — NOT copying `#102`'s dual-number engine!) the mode-growth Sturm-Liouville ODE `(P Q')' = lambda S Q` and verify `#102`'s claimed mode-growth factors (`10^{5.2}`, `10^{10.0}`, `10^{19.3}`) across resolutions and tolerances!
   - Explicitly audit the sign and index convention of Theorem 3.4 `(sqrt(B/A) Z r^4 (A/r^2)')' = -2 sqrt(A/B) G^t_t` (`C11`) symbolically from scratch on a general static spherically symmetric metric + `t -> t + v phi` relabelling!
3. **Strike N3 — Exact Symbolic Audit of `#104` §3–§6 Operators (`B4`, `B5`, `B6`, `B7`):**
   - Second de Sitter vacuum `beta lambda*` (compute to 50 digits via exact high-precision `mpmath`/SymPy `nsolve`), verify hilltop `m^2 < 0` for scalar & Ricci modes, and check spin-2 mass `m_2^2 = -2(1 - beta lambda)/beta` on the nontrivial background from first-principles quadratic variation (converting `#104`'s `HAND` claim into a verified calculation or catching a factor/sign error!).
   - Verify `#104`'s Palatini 4x4 reduction (`m=0`) AND test whether `m != 0` still collapses or produces a nontrivial metric-matter coupling.
   - Verify `#104`'s sharper join-partition coarse-graining bound `R mu = pi Phi (Pi_vee mu - Pi mu)`, `||R mu||_1 <= sqrt(2 D(Pi_vee mu || Pi mu))` across 1,000+ randomized + adversarial finite-state Markov/deterministic maps (and test sharpness: how close can `||R mu||_1 / sqrt(2 D(Pi_vee mu || Pi mu))` get to `1`, and what is the distribution of `D(Pi_vee mu || Pi mu) / D(mu || Pi mu)` across structured vs random partitions — testing whether `#104`'s `0.45` mean ratio is distribution-dependent!).

## Mandatory Verification Gates
- Every verification script MUST pass **R4 3/3** under `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical stdout, 0 bare `assert`s, 0 warnings, and 0 `__pycache__`!
- Generate `SHA256SUMS` covering all scripts and JSON receipts and verify `sha256sum -c SHA256SUMS` == 100% OK.
- Strict Law-4 honesty: distinguish exact symbolic proofs, multi-resolution numerical confirmations (with explicit grid-convergence error bars!), and any discrepancies or counterexamples found.

## Required Output Report
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/audit_pr102_pr104_astra/ASTRA_AUDIT_PR102_PR104_REPORT.md` starting with:
`# VERDICT: AUDIT_COMPLETE` (with explicit sub-verdicts per strike: `N1: ... | N2: ... | N3: ...`)
Include:
1. Summary table of EVERY `#102`/`#104` claim tested (CONFIRMED / PARTIAL / DISCREPANCY / FALSIFIED), exact numerical convergence tables across resolutions & rays, and exact symbolic results (including 50-digit `beta lambda*` and first-principles spin-2 mass on the second vacuum!).
2. Any discrepancies, edge cases, or sharper bounds discovered that should go into Commit #5 of `Foundation-0/continuum#103`.
3. R4 3/3 SHA-256 receipts and `sha256sum -c SHA256SUMS` confirmation.
