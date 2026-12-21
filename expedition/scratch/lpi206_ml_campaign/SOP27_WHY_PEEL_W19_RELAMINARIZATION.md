# SOP-27 WHY-PEEL: W19-RELAMINARIZATION-DIFFUSION (LPI-233)

Full T1-T4 false-bedrock peel of the claim "diffusion denoising is fluid
relaminarization; port the exact turbulence-to-laminar operators into neural
networks and diffusion models." Method: SOP-27 peel levels T1-T4, Law 5
own-terms-first, zero vocabulary smuggling. All exact claims below are
machine-verified in `scripts/verify_relaminarization_diffusion_operators.py`
(73 PASS / 0 FAIL, 0 floats, 0 bare asserts, 3x byte-identical,
SHA-256 `0e3cbd7ef0b2a0a699d9c9f8cefa4974b30bee77d2e92bc215e2c4733088f89f`).

## T1: Reachability / mechanism repair

**Claim peeled:** "Denoising turns turbulence into laminar flow."

**Peel.** In own terms: denoising applies a posterior-mean shrinkage
(Tweedie), which is a spectral resolvent gain `sigma/(sigma+lambda)` per mode.
Relaminarization in own terms is: (i) symmetric-part spectral bound
`lambda_max(S) <= -gamma` (Reynolds-Orr monotone contraction), (ii) removal of
solenoidal recirculation (Helmholtz projection), (iii) anisotropic
direction-selective damping (honeycomb/nozzle). Denoising verifiably supplies
only the scale-selective spectral gain (R4 Tweedie bridge, exact). It does not
supply (i) or (iii).

**Repair (what actually transfers, machine-verified):**
- R1: the relaminarization operator `J_r = S - (lambda_max(S)+gamma) I`
  restores strict monotone contraction at every Euler step (rho = 7/8,
  8-step strictly decreasing trajectory). This is a portable architectural
  constraint for neural ODEs and residual blocks.
- R2: curl projection preserves divergence exactly and strictly reduces
  transport action by `||c||^2` (exact Pythagorean split). Portable as an
  inference-time projection or a curl penalty.
- R3: honeycomb damper preserves the mean mode exactly where isotropic
  damping destroys it (exact variance identities). Portable as anisotropic
  per-step damping.
- R4: hyperviscosity `p=2` gives selectivity 86 vs 6 at equal low-k
  preservation, with a sharp over-damping collapse threshold `nu = 1`.
  Portable as a modal noise schedule inside the verified operating window.

**T1 verdict:** mechanism repaired. The transferable content is four exact
operator families, not the transition narrative.

## T2: Finite switching / termination discipline

**Claim peeled:** "Apply relaminarization operators during sampling and the
flow settles."

**Peel.** Operator application is a switching decision (when to project,
when to damp, when to raise viscosity). Without hysteresis and dwell time,
per-step decisions chatter: the W19-FLOW-SOP27 peel already machine-verified
that raw thresholds chatter when `sigma_t >= Delta/2` and that local
`Delta > 2 delta` does NOT imply global termination (3-coil ring livelock,
24 switches at K=12). Relaminarization gating inherits both failure modes
exactly: a curl-projection gate keyed on raw vorticity magnitude chatters
under noise; a ring of mutually-triggering dampers can livelock.

**Repair:** SNR-normalized gating evidence (sigma_t-invariant, verified in
W19-FLOW-SOP27 P3), hysteresis `Delta > 2 delta`, TON dwell, priority-DAG
reset ordering (verified termination), and contradiction-reset interlocks.
The R4 operating window (`k=1` gain `>= 1/2`, collapse threshold `nu = 1`
exact) is the dwell-style guard for the viscosity schedule: `nu_t` may only
cross the window boundary through a latched, dwell-timed decision.

**T2 verdict:** bedrock = hybrid switching discipline (hysteresis + dwell +
priority), not "apply the operator and it settles."

## T3: Exact forward invariance

**Claim peeled:** "Projecting the velocity field keeps the transport correct."

**Peel.** Two distinct invariants must be preserved, and different operators
preserve different ones:
- Curl projection preserves **divergence** exactly (`div(g) = div(v)`, R2)
  and strictly reduces action. Verified.
- The honeycomb damper preserves the **streamwise mean mode** exactly
  (`D v = v`, streamwise variance unchanged, R3) while damping transverse
  eddies by `(1-beta)`. Verified.
- Isotropic damping preserves **neither selectively**: it scales the mean
  mode by `(1-beta)^2` (R3 negative control, exact). Verified destruction.
- Gradient removal (the wrong Helmholtz part) zeroes divergence everywhere
  while `div(v) != 0` (R2 negative control). Verified destruction.

**Invariance certificate:** forward invariance of the transport structure
holds only for the projection that matches the invariant you need
(divergence for mass transport, streamwise direction for mean-flow
preservation). No single "relaminarization projection" preserves both
simultaneously in general; the R2/R3 negative controls are the exact
witnesses.

**T3 verdict:** bedrock = invariant-matched projection, certificate = the
exact rational identities in R2/R3.

## T4: FALSE_BEDROCK_SUSPECT list (rejected metaphors and obstructions)

1. **FALSE_BEDROCK_SUSPECT: "Omega = 0 (irrotational) implies stable."**
   Machine-refuted in R1: symmetrizing `J = [[-1,5],[0,-1]]` (keeping `S`
   with `lambda_max(S) = 3/2 > 0`) gives a step eigenvalue `7/4 > 1` and
   diverges; the original non-normal `J` was merely transiently amplifying
   while asymptotically stable. Stability requires `lambda_max(S) <= -gamma`,
   a symmetric-part bound, not curl removal.
2. **FALSE_BEDROCK_SUSPECT: "eigenvalue stability implies no amplification."**
   Machine-refuted in R1: `Re(lambda) = -1 < 0`, `|1+h*lambda| = 1/2 < 1`,
   yet `||x_1||^2 = 13/2 > ||x_0||^2 = 1`. Non-normal bypass is real and
   exact; spectral checks alone are insufficient certificates.
3. **FALSE_BEDROCK_SUSPECT: "electricity = turbulent flow, data = laminar
   flow" as an operator identity.** Linear RC/RLC networks have no inertial
   cascade, no vortex stretching, no Reynolds-Orr production term (mean
   strain `S = 0` for linear elements); Shannon-Landauer bounds are
   thermodynamic computation limits, not a vorticity regime. What IS exact:
   the shared diagonal modal-gain operator (spectral impedance = viscous
   low-pass = Tweedie resolvent gain, R4 bridge) and the
   dissipation-vs-coherence dimensionless ratio. The rest is metaphor.
4. **FALSE_BEDROCK_SUSPECT: "denoising = relaminarization" in full.**
   Denoising verifiably supplies only the scale-selective spectral gain; the
   direction-selective operators (honeycomb, nozzle) and the symmetric-part
   bound are additional structure that plain denoising does not impose.
5. **Obstruction (not metaphor, real):** hard projections are
   non-differentiable (inference-only / STE / bilevel); Hutchinson curl
   penalties are soft with estimator variance; potential-only
   parameterizations restrict the hypothesis class (rotational transport
   unrepresentable); all R1-R4 results are exact in Q on small systems with
   no GPU or scaling claim (toy-to-real gap).

**T4 verdict:** four metaphor identifications rejected with exact
counterexamples; one shared operator family (modal spectral gain) retained
as the only verified bridge between the electrical, fluid, and diffusion
domains.

## Peel summary

| Level | Bedrock found | Machine witness |
|---|---|---|
| T1 | Four portable operator families, not the narrative | R1-R4 PASS |
| T2 | Hysteresis + dwell + priority switching discipline | W19-FLOW-SOP27 P1-P3 + R4 window |
| T3 | Invariant-matched projection (div vs streamwise) | R2/R3 exact identities + negative controls |
| T4 | Modal spectral gain is the only exact cross-domain bridge | R1 divergence control, R4 Tweedie bridge |

Reproduce: `python3 -I -B scripts/verify_relaminarization_diffusion_operators.py`
from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign`.
