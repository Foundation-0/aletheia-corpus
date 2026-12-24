# W19-RELAMINARIZATION-DIFFUSION · LPI-233

Fluid relaminarization equations ported to neural networks and diffusion flows.
Strict Aletheia Method: Law 5 (Stage A -> B, own-terms-first, zero vocabulary
smuggling), SOP-27 (T1-T4 false-bedrock peel), Laws 2/3/4 (exact arithmetic,
machine verification, negative controls).

- Verify: `scripts/verify_relaminarization_diffusion_operators.py`
- Result: **73 PASS / 0 FAIL**, 0 floats, 0 bare asserts (AST self-audited),
  3x byte-identical stdout (`-I -B`, `-I -O -B`, `-I -B -W error`),
  SHA-256 `0e3cbd7ef0b2a0a699d9c9f8cefa4974b30bee77d2e92bc215e2c4733088f89f`,
  5858 bytes, exit 0 all three runs (`w19relam_r4/out_{A,B,C}.txt`).
- Zero network calls, zero weight downloads, zero spend, zero writes to /tmp.

---

## 1. Reynolds-Orr energy equation and non-normal bypass transition

**Own terms first (Stage A).** For a perturbation `u'` about a mean flow with
velocity Jacobian `J`, decompose `J = S + Omega` with symmetric strain
`S = (J + J^T)/2` and skew vorticity `Omega = (J - J^T)/2`. The Reynolds-Orr
equation for perturbation kinetic energy `E = (1/2)||u'||^2` is

```
dE/dt = -<u', S u'> - nu ||grad u'||^2
```

The skew part drops out of the energy rate **exactly**: `<u', Omega u'> = 0`
for every `u'` (verified: `r1.reynolds_orr_skew_drops`). Only `S` and the
viscous dissipation term move energy.

**Bypass transition (Stage A).** Eigenvalue stability `Re(lambda(J)) < 0`
governs only asymptotic decay. The numerical abscissa
`alpha(J) = lambda_max(S)` governs instantaneous energy growth. When
`[S, Omega] != 0` (non-normality) and `lambda_max(S) > 0`, the propagator
`exp(tJ)` amplifies finite-time energy `||exp(tJ)||_2 >> 1` even though every
eigenvalue is strictly contractive. This is bypass transition: no exponential
instability, yet turbulent energy blowup in finite time.

**Machine-verified port (R1, Stage B).** `J = [[-1, 5], [0, -1]]`:

- `Re(lambda) = -1 < 0` (double eigenvalue, `tr = -2`, `det = 1`, disc = 0).
- `lambda_max(S) = 3/2 > 0`, `Omega != 0`, `[S, Omega] = [[-25/2, 0], [0, 25/2]] != 0`.
- Euler step `h = 1/2`: `|1 + h*lambda| = 1/2 < 1` (spectrally contractive),
  yet from `x0 = (0,1)`: `||x_1||^2 = 13/2 > ||x_0||^2 = 1`. Strict finite-time
  blowup, then decay (`max = 13/2`, 12-step final `< 1`): a pure transient.
- **Negative control (kill gate on the metaphor):** symmetrization alone
  (`Omega = 0`, keep `S`) makes things **worse**: the step matrix
  `I + hS` has eigenvalue `7/4 > 1` and diverges (`||Ms x0||^2 = 29/16 > 1`).
  Curl removal is NOT relaminarization. `FALSE_BEDROCK_SUSPECT`:
  "irrotational implies stable."
- **Relaminarization operator:** `J_r = S - (lambda_max(S) + gamma) I` with
  `gamma = 1/2`. Then `Omega(J_r) = 0`, `lambda_max(J_r) = -gamma = -1/2`,
  eigen `{-1/2, -11/2}`, and `<x, J_r x> <= -gamma ||x||^2` on a 24-point
  rational grid (monotone Reynolds-Orr contraction). Euler `h = 1/4` gives a
  symmetric step matrix with eigen `{7/8, -3/8}`, `rho = 7/8 < 1`,
  `||M_r x||^2 <= (49/64)||x||^2` on the grid, and an 8-step trajectory with
  **strictly decreasing norm at every step**.

**Neural/diffusion reading.** For a neural ODE `dx/dt = v_theta(x, t)` or a
residual block `x -> x + f_theta(x)`, the state-energy rate is
`dE/dt = <x, J x> = <x, S x>` with `J = Dv_theta`. Non-normal transient
amplification appears whenever `lambda_max(S) > 0` while `Re(lambda(J)) < 0`:
deep residual stacks with large skew-symmetric Jacobian components can
amplify activations transiently despite stable spectra. The exact
architectural constraint enforcing monotone Reynolds-Orr contraction is
`lambda_max(S) <= -gamma` (symmetric-part spectral bound), not `Omega = 0`
alone and not eigenvalue stability alone. Enforceable via a symmetric-Jacobian
penalty `E[max(0, lambda_max(S) + gamma)]` or via constructing
`v_theta = -grad Phi_theta - gamma x` (potential flow plus linear damping),
which makes `S = -Hess(Phi) - gamma I` and `Omega = 0` by construction.

## 2. Helmholtz-Hodge decomposition and irrotational probability flows

**Own terms first (Stage A).** Any smooth velocity field decomposes as
`v = -grad phi + curl A + h` (gradient + solenoidal + harmonic). Benamou-Brenier
Wasserstein-2 optimal transport and exact score probability flows
(`v = -grad_x U_t(x)`) are curl-free: `Omega = 0`, all transport action is
potential action. A learned `v_theta(x, t)` generally carries a spurious
solenoidal component `curl A != 0` that consumes ODE integration steps and
inflates truncation error with **zero transport progress**: solenoidal motion
recirculates and does not move mass down the potential gradient.

**Machine-verified port (R2, Stage B).** Exact discrete Helmholtz-Hodge on a
3x3 grid graph (12 directed edges), all arithmetic in Q:

- `g = grad(phi)` exact node-potential gradient; circulation of `g` around all
  4 cells `= 0` (curl-free).
- `c` solenoidal: `div(c) = 0` at all 9 nodes, circulation `= 4 != 0` around
  the center cell.
- `<g, c> = 0` exactly (telescoping around the closed loop).
- Pythagorean action split: `||v||^2 = ||g||^2 + ||c||^2` with `||c||^2 = 4`.
- Curl projection (`v -> g`) **preserves divergence exactly** at every node
  (`div(g) = div(v)` since `div(c) = 0`) and **strictly reduces transport
  action** by exactly `||c||^2 = 4`.
- **Negative control:** removing the gradient instead (keeping only `c`)
  zeroes divergence everywhere while `div(v) != 0` somewhere: the wrong
  projection destroys the transport structure it was meant to preserve.

**Port comparison (three parameterizations, with obstructions):**

| Approach | Exact gain | Obstruction |
|---|---|---|
| (a) Conservative potential flow `v_theta = -grad_x Phi_theta` | `Omega = 0` by construction; action is pure potential action | Restricts the hypothesis class: rotational transport (swirl, wake dynamics) is unrepresentable; score matching must be re-derived through `Phi` |
| (b) Jacobian-symmetry / Hutchinson curl penalty `E[||(J - J^T) z||^2]` | Drives `Omega -> 0` softly; keeps full class | Soft penalty: nonzero residual vorticity at finite weight; Hutchinson estimator variance; and per R1, `Omega = 0` alone does NOT give stability (need `lambda_max(S) <= -gamma` too) |
| (c) Discrete Helmholtz projection / rectified-flow straightening | Exact `div` preservation + strict action reduction (R2) | Projection is a per-step inference-time cost; on learned fields the "divergence to preserve" is itself estimated; straightening trades curvature for step count, not for accuracy |

## 3. Wind-tunnel operators: honeycomb, contraction nozzle, spectral viscosity

**Honeycomb straightener (Stage A).** Anisotropic transverse projection
`P_perp = I - v_hat v_hat^T` damping eddies orthogonal to the local streamline;
the damper `D = I - beta P_perp = (1-beta) I + beta v_hat v_hat^T` preserves the
mean flow exactly (`D v = v`) and scales transverse fluctuations by
`(1 - beta)`.

**Exact duality with RMSNorm (machine-verified, R3).** The RMSNorm radial
annihilator `R = I - x_hat x_hat^T` and the honeycomb `P_perp` share the
**identical rank-(n-1) orthogonal projector algebra**: symmetric, idempotent,
trace `n - 1`, annihilates its distinguished direction, preserves the
orthogonal complement. The duality is exact and structural: RMSNorm's
distinguished direction is the **state-radial** direction (norm), honeycomb's
is the **velocity-streamwise** direction (mean flow). Same operator, swapped
role. Verified with `v = (3,4)`, `v_hat = (3/5, 4/5)` and `x = (5,12)`,
`x_hat = (5/13, 12/13)`, all rational.

**Batchelor-Proudman rapid distortion (contraction nozzle, ratio `c > 1`).**
Accelerating mean flow reshapes the Reynolds stress tensor anisotropically.
Machine-verified with `c = 4` (so `sqrt(c) = 2` is rational), amplitude matrix
`A = diag(1/c, sqrt(c))` acting on covariance `Sigma = [[4,1],[1,9]]`:
longitudinal variance `4 -> 1/4 = 4/c^2` (energy contracted by `1/c^2`),
transverse `9 -> 36 = 9c` (vortex stretching), anisotropy ratio `9/4 -> 144`
(factor `c^3 = 64`). Port to diffusion: step-size / noise-schedule
acceleration is a temporal contraction; anisotropic preconditioning is the
state-space analog. The exact operator is a **diagonal congruence**
`Sigma -> A Sigma A^T`, not a scalar multiply.

**Moretti-Kays acceleration parameter and spectral vanishing viscosity.**
`K = (nu/U^2) dU/dx` measures when acceleration overcomes viscous diffusion
(relaminarization criterion). Scale-selective damping `nu_p (-Delta)^p`
suppresses high-wavenumber modes far harder than low-wavenumber coherent
structure. **Direct comparison to the verified Tweedie/Woodbury-Tikhonov
resolvent** `(Sigma + lambda I)^{-1} Sigma` (W19-DIFFUSION-PORTAL): the
resolvent is isotropic in the eigenbasis of `Sigma` (machine-verified:
`Res` commutes with `Sigma`, gains exactly `sigma/(sigma+lambda) = {3/4, 1/2}`
for eigen `{3,1}` at `lambda = 1`), while the honeycomb damper does **not**
commute with a generic `Sigma` (direction-selective, verified). The two
operator families are complementary: resolvent = scale-selective, honeycomb =
direction-selective.

**Negative control (isotropic over-damping).** Isotropic damping
`(1-beta) I` cuts the laminar mean mode's variance to `(1-beta)^2 = 1/4` of
its value, while the honeycomb preserves the streamwise variance **exactly**
(`v_hat^T Sigma' v_hat = 204/25` unchanged). Isotropic viscosity cannot
distinguish mean from eddy; anisotropic projection can. Machine-verified.

## 4. R4: scale-selective hyperviscosity vs over-damping collapse

Machine-verified on exact rational Hadamard modes (`H H^T = 4I`, signal
`x = (1,2,4,8)`, coefficients `c = H^T x/4` exact):

- Gains at `nu = 1/2`: p=1 (Laplacian) `{2/3, 1/3, 2/11, 1/9}`;
  p=2 (hyperviscosity) `{2/3, 1/9, 2/83, 1/129}` for `k = 1..4`.
- **Equal low-k preservation** (`k=1` gain `2/3` for both), yet p=2 suppresses
  `k=4` by `1/129` vs `1/9`: `43/3` times harder. Selectivity `g(1)/g(4)`:
  `6` (p=1) vs `86` (p=2).
- **Tweedie bridge (exact):** resolvent gain `sigma_k/(sigma_k + nu)` with
  `sigma_k = 1/k^{2p}` **equals** the p-filter gain `1/(1 + nu k^{2p})` for
  `k = 1..4`, both `p = 1` and `p = 2`. The verified Tweedie/Woodbury
  resolvent from W19-DIFFUSION-PORTAL **is** the spectral viscosity filter;
  the exponent `p` selects the assumed spectral decay of the prior
  (`sigma_k ~ k^{-2}` gives Laplacian viscosity, `sigma_k ~ k^{-4}` gives
  hyperviscosity).
- Mode-4 energy scaled by exactly `g_4^2 = 1/16641`; high-k energy fraction
  strictly drops.
- **Negative control (over-damping collapse):** at `nu = 2` the `k=1` gain is
  `1/3 < 1/2`: the laminar signal itself is destroyed. Sharp threshold:
  `1/(1+nu) >= 1/2` iff `nu <= 1` (verified exactly at `nu = 1/2, 1, 2`).
  Operating window at `nu = 1/2`: `k=1` kept (`2/3`), `k=4` annihilated
  (`1/129 <= 1/100`). Gain strictly monotone decreasing in `nu` over the
  sweep `{1/4, 1/2, 1, 2}`.

## 5. Honest Law-5 audit: "electricity = turbulent flow, data = laminar flow"

Stripping labels and examining invariants only:

**What shares an exact operator:**

1. **Spectral impedance / low-pass filtering.** Johnson-Nyquist noise is white
   (flat spectrum); RC/RLC reactance is a per-frequency gain
   `1/(1 + j omega RC)`-type filter. Viscous dissipation is a per-wavenumber
   gain `1/(1 + nu k^2)`. The Tweedie resolvent gain `sigma/(sigma+lambda)`
   has the same functional form (R4 bridge, machine-verified). All three are
   **diagonal gains in a modal basis**: same operator family, exact.
2. **Dissipation-vs-coherence dimensionless ratio.** Reynolds number
   (inertia/viscosity), Moretti-Kays `K`, and RC time constant vs signal
   bandwidth all compare a storage/transport rate against a dissipation rate.
   Same dimensionless-ratio structure, exact.
3. **Fluctuation-dissipation coupling.** Johnson-Nyquist `S_V = 4 k_B T R` ties
   noise power to dissipation; the fluctuation-dissipation theorem ties
   turbulent fluctuation intensity to viscous dissipation; the diffusion
   posterior variance ties denoiser curvature to noise level (verified
   Hellinger = 1/4 Fisher in W19-DIFFUSION-PORTAL). Same structural coupling.

**What is FALSE_BEDROCK_SUSPECT (rejected as loose metaphor):**

1. **"Electricity is turbulent."** Regulated power transmission is not a
   high-Reynolds-number flow: there is no inertial cascade, no vortex
   stretching, no non-normal bypass mechanism in a linear RC/RLC network.
   The Reynolds-Orr production term `-<u', S u'>` has no electrical analog
   because the "mean strain" `S` of a circuit is zero (linear elements have
   symmetric, commuting operators). The turbulence label smuggles in
   nonlinear advection that circuits do not have.
2. **"Data is laminar flow."** Shannon-Landauer bounds are thermodynamic
   limits on computation, not a laminar-flow regime; a "low-entropy channel"
   is a statement about code rate, not about vorticity. No exact operator
   maps channel capacity to `lambda_max(S) <= -gamma`.
3. **"Denoising = relaminarization" as identity.** The exact content is
   narrower and verified: denoising applies a **scale-selective spectral
   gain** (resolvent) and probability flow is **curl-free**. Relaminarization
   additionally requires the **anisotropic, direction-selective** operators
   (honeycomb, nozzle) and the **symmetric-part spectral bound**
   (`lambda_max(S) <= -gamma`), which plain denoising does not impose (R1
   negative control: curl removal alone diverges). The metaphor is valid only
   as the shared spectral-gain operator, not as the full transition physics.

## 6. Braid-ready architecture proposals with Stage-1 kill gates

Derived only from machine-verified operators above. Test beds: NS-64^2 / S^2
flow matching or a small dLLM, per the W19 portal cost model.

1. **Irrotational / curl-penalized flow matching.** Loss
   `L = L_flow + lambda_curl E[||(J - J^T) z||^2]` (Hutchinson) or hard
   parameterization `v_theta = -grad Phi_theta`.
   *Kill gate:* kill if at matched FLOPs the solenoidal energy fraction
   `||c||^2/||v||^2` (R2 metric) drops `< 20%` without `>= 2%` FID improvement,
   or if potential-only parameterization loses `> 5%` FID (class-restriction
   obstruction confirmed).
2. **Reynolds-Orr symmetric-Jacobian guard.** Penalty
   `E[max(0, lambda_max(S) + gamma)]` on the vector-field Jacobian, or
   architecture `v = -grad Phi - gamma x`.
   *Kill gate:* kill if transient amplification factor
   `max_k ||x_k||/||x_0||` along sampling trajectories does not drop
   `>= 30%` at matched steps, or if FID degrades `> 2%` (over-contraction
   destroys mode coverage).
3. **Honeycomb transverse velocity damping in DiT/flow ODE sampling.**
   Per-step `v <- D v` with `D = I - beta(I - v_hat v_hat^T)` about the local
   mean direction, beta scheduled by SNR (paired with the verified PLC
   hysteresis latches: engage only when SNR-normalized evidence crosses
   `theta_set`, release at `theta_reset`, `Delta > 2 delta`).
   *Kill gate:* kill if streamline-preservation error `||D v - v||/||v||`
   exceeds `1%` when it should be exactly 0, or if FID delta `< 2%` at
   matched NFE, or if gates saturate `> 90%` of steps (dwell-time ablation
   required).
4. **Spectral vanishing-viscosity noise schedule.** Per-mode gain
   `1/(1 + nu_t k^{2p})` with `p = 2` in a Hadamard/wavelet modal basis,
   `nu_t` inside the verified operating window (`k=1` gain `>= 1/2`,
   sharp collapse threshold respected), paired with `hone`/`verge` loops
   that raise `nu_t` only on verified high-k energy excess.
   *Kill gate:* kill if low-k signal energy drops `> 10%` (over-damping
   collapse, R4 negative control) or if high-k suppression ratio
   `g(1)/g(4) < 20` (insufficient selectivity vs p=1 baseline 6).

**Cross-cutting obstructions (honest):** hard projection operators are
non-differentiable (inference-only or STE/bilevel, per W19-FLOW receipt);
toy-to-real gap: all R1-R4 results are exact in Q on small systems, no GPU or
scaling claim is made; Hutchinson curl estimators carry variance; the
R1 negative control (symmetrization alone diverges) means any "irrotational
flow" proposal must also certify the symmetric-part bound.

---

## Reproduction

```
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign
python3 -I -B scripts/verify_relaminarization_diffusion_operators.py
python3 -I -O -B scripts/verify_relaminarization_diffusion_operators.py
python3 -I -B -W error scripts/verify_relaminarization_diffusion_operators.py
# all three: 73 PASS / 0 FAIL, byte-identical, SHA-256 0e3cbd7e...88f89f
```

Artifacts: `REPORT_W19_RELAMINARIZATION_DIFFUSION.md` (this file),
`SOP27_WHY_PEEL_W19_RELAMINARIZATION.md`,
`scripts/verify_relaminarization_diffusion_operators.py`,
`w19relam_r4/out_{A,B,C}.txt`, `RECEIPT_W19_RELAMINARIZATION.md`.
