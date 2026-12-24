# REPORT W19-FLOW-PLC-FLASH-FRESH (LPI-231)

**Fresh-eyes mathematical design: omnidirectional flow control + PLC logic/gates applied to diffusion & flow-matching architectures.**
Grounding receipts read (only these): `RECEIPT_W18BRIDGE1_MATH_ML.md` (RMSNorm Woodbury–Tikhonov resolvent, ε→0 radial annihilation, Softmax–Hellinger curvature 1/4, Schur/Farkas local duality) and `RECEIPT_W18_TRAIN1_SPEEDRUN.md` (value-residual affine/quadratic interval winners, ReLU² PSD Jacobian). No archaeology folders read; independent convergence left to the parallel excavation worker.
All dynamical claims below are backed by `scripts/verify_flow_plc_diffusion_operators.py`: **31/31 checks PASS, exact ℚ arithmetic, 0 bare asserts, 3× byte-identical stdout** (`-I -B`, `-I -O -B`, `-I -B -W error`), SHA-256 `6a59f6bc9743a051ccc548b70ca34897dd2921bf575c27ab045d6497364a6e84`.

---

## 1. What a PLC + omnidirectional flow control system IS, mathematically

Stripping industrial vocabulary to operators:

**Scan cycle.** A synchronous map on a global state snapshot:
`x^(k+1) = Φ(x^(k))`, `k = 0…K`, where one tick = (i) read *all* sensors simultaneously (full-state observation, no causal prefix), (ii) evaluate deterministic rung logic (a fixed Boolean/arithmetic circuit over the snapshot), (iii) update latches/timers/interlocks (discrete state machine with memory), (iv) actuate continuous proportional valves (smooth control output), (v) repeat. Crucially the state has **two coupled components**: a continuous flow state `x ∈ ℝ^d` and a discrete logic state `ℓ ∈ {0,1}^m` (latches, timers, interlock flags). The full dynamics is a **hybrid (switched) system**:

```
x^(k+1) = f_ℓ(x^(k))          continuous flow, mode-dependent vector field
ℓ^(k+1) = g(x^(k), ℓ^(k))     discrete rung evaluation (guard table)
```

**Omnidirectional proportional flow control.** Flow on a graph/manifold with per-edge (or per-coordinate) throttling `G = diag(g_i)`, `g_i ∈ [0,1]` (valve openings), conservation `∂_t ρ + ∇·(ρv) = 0`, backpressure (downstream congestion feeds back into upstream valve commands), and routing (flow can reverse direction edge-by-edge). Mathematically: a **controlled continuity equation / optimal-transport flow** where the control authority is distributed per-coordinate, not a single global scalar.

**Rung primitives and their exact analogues:**

| PLC primitive | Exact mathematical object | Diffusion/flow analogue |
|---|---|---|
| Scan cycle | synchronous global map `x^(k+1)=Φ(x^(k))` | denoising step `t_K→t_0` (already synchronous!) |
| Proportional valve | per-coordinate gain `g_i(x,t) ∈ [0,1]` | per-coordinate step-size / velocity gate |
| SET/RESET latch (SR flip-flop) | hysteretic relay: set at `θ_set`, reset at `θ_reset < θ_set` | confidence-based commit with **reversible** unlatch |
| Deadband / hysteresis | gap `Δ = θ_set − θ_reset > 0` | anti-chattering margin near decision boundaries |
| Timer `TON/TOF` | dwell-time counter: output only after input stable for `τ` ticks | minimum-dwell-time before commit (dwell-time lemma!) |
| Hard interlock | projection `Π_C` or barrier inequality `h(x) ≥ 0` enforced *inside* every tick | constraint/type/arithmetic invariants as exact projections, not soft losses |
| Backpressure | curvature/congestion feedback into valve command | local curvature / SNR-driven valve throttling |

**The hysteresis anti-Zeno theorem (verified exactly, check family 1).** Let the latch signal satisfy `s_k ∈ [θ−δ, θ+δ]` (bounded perturbation). Over the adversary alphabet `{θ−δ, θ, θ+δ}` exhaustively for `K=8` ticks:
- `Δ = 0`: max switches `= K` (chatters every tick);
- `Δ = 2δ`: still `= K` (endpoints hit both thresholds — the bound is **sharp**, strict inequality required);
- `Δ = 2δ ± 2ε`: `2δ+2ε → 0` switches, `2δ−2ε → K` switches;
- `Δ = 3δ > 2δ`: `0` switches for **all** `3^K` sequences (band strictly inside deadband).

With a slew limit `|s_{k+1}−s_k| ≤ J` instead, each switch costs `≥ ⌈Δ/J⌉` ticks, giving the finite bound `switches ≤ ⌊K·J/Δ⌋ + 1` (verified: 5 ≤ 14 on a max-slew triangle wave). A dedicated amplitude-`1/8` oscillation straddling `θ` gives **21 switches at Δ=0 vs 0 switches at Δ=3/4** — the deadband, not the slew limit, is the anti-chattering mechanism. This is the exact reason naive threshold commit in masked diffusion chatters and hysteretic commit does not.

**Hard interlocks as projections (verified exactly, check family 2).** For a safe set `{x : h(x) ≥ 0}` with `h` affine, `h(x)=a·x−b`, the minimal-norm CBF correction
`v_safe = v − ((a·v + αh(x))/‖a‖²)·a` (applied only when `a·v + αh(x) < 0`)
satisfies `a·v_safe = −αh(x)` **exactly in ℚ**. Verified: at a boundary point (`h=0`), one Euler step with the projected velocity keeps `h = 0` exactly while the raw velocity gives `h = −1/5`; from an interior point (`h=5`, `α=2`), the step `η=1/α` lands exactly on `h=0` (safe) and `η=1/(2α)` at `h=5/2`, while the raw step gives `h=−4`. For the quadratic invariant `‖x‖²=1`, the tangent-cone projector `P = I − xxᵀ` is verified idempotent and symmetric exactly, `x·(Pv)=0` exactly, and the retraction `x' = (x+w)/‖x+w‖` preserves `‖x'‖²=1` **exactly in ℚ** when `‖x+w‖²` is a perfect square (`25/16` instance), while naive Euler (`‖x‖²=13/10`) and un-retracted tangent steps (`25/16`) both break the invariant. **This `I − x̂x̂ᵀ` is literally the Paper-2 v2 radial projection**, and it is the `ε→0` limit of the verified RMSNorm resolvent: Sherman–Morrison gives `(I + xxᵀ/c)⁻¹ = I − xxᵀ/(c+s)` exactly in ℚ (matrix-inverse identity machine-checked), the radial scale factor is `c/(c+s) = dε/(dε+‖x‖²)` (verified monotone `1/31 → 1/3000001` over `ε=10^{-1}…10^{-6}`), and tangential vectors are preserved **exactly** (`Mv = v` when `x·v=0`). Radial annihilation = normally-closed valve on the radial edge; tangential preservation = fully-open valve on tangent edges. The deadband and the resolvent are the same object in different coordinates.

---

## 2. Why autoregressive LLMs structurally block this — and diffusion natively provides it

Exact structural reasons, not vibes:

1. **Irreversible causal commit.** AR decoding applies the map `x_{≤t} → x_{t+1}` where each committed token is a *latch with no RESET coil*: the state `ℓ` (committed prefix) only grows. Formally the AR state machine has `g` monotone in `ℓ` (no transition removes a commit). Any error at position `t` is *unreachable* by all later dynamics — the reachable set from a wrong commit excludes the true continuation. Exposure bias is the statistical shadow of this: training never visits states with errors in the prefix, so the vector field is undefined (untrained) exactly on the states inference actually reaches after its first mistake.
2. **No global scan cycle.** AR reads a *causal prefix*, not a global snapshot; there is no simultaneous all-sensor read, so no rung can evaluate a *global* constraint (e.g. "these 4 tokens must satisfy an arithmetic identity") within one tick. Global constraints can only be enforced left-to-right, one token late, always.
3. **One-way information flow.** Attention is lower-triangular: information flows `i→j` only for `i<j`. Omnidirectional routing (flow reversing along an edge when downstream pressure drops) is *unrepresentable* — the graph is a DAG with fixed edge directions.
4. **Fixed compute per token.** One forward pass per token regardless of convergence state; no per-coordinate valve (`g_i`) exists — every coordinate gets the same compute authority.
5. **Diffusion/flow-matching natively supplies the missing structure.** The denoising loop `t_K → t_0` *is* a synchronous scan cycle over a global canvas: all coordinates updated simultaneously from a full-state read. The vector field `v_θ(x_t, t)` is bidirectional (full attention), iterative error correction is the loop itself, per-coordinate convergence speed varies naturally (different coordinates saturate at different `t`), and test-time scan steps `K` are adaptive (more steps = finer scan clock). What diffusion *lacks* today is only the **discrete logic layer** `ℓ` — latches, hysteresis, interlocks — which is precisely what the PLC half of the intuition adds. The PI's intuition, stripped to operators, is: **AR = open-loop causal pipeline with irreversible latches and no RESET; diffusion = synchronous scan cycle missing only its rung logic.**

---

## 3. Three concrete architecture proposals (exact operators)

### Architecture A — PLC-Latched Masked Diffusion Transformer (discrete dLLM with SR coils, hysteresis, contradiction-reset interlocks)

State per coordinate `i`: continuous belief `p_i^(k) ∈ Δ^{V-1}` (current masked-token posterior) and discrete latch `L_i^(k) ∈ {0,1}` with latched value `ŷ_i`. Scan cycle `k = 0…K−1`:

```
# sensor read (global snapshot, bidirectional attention)
p^(k)   = softmax( z_θ(x^(k)) )                      # full-canvas forward pass
c_i^(k) = max_v p_i^(k)[v]  −  secondmax_v p_i^(k)[v]   # confidence = margin

# SET coil (with hysteresis + TON dwell timer)
if L_i = 0 and c_i^(k) ≥ θ_set and c_i^(j) ≥ θ_set for j = k−τ+1..k:   # stable τ ticks
    L_i ← 1;  ŷ_i ← argmax p_i^(k);  x_i^(k) ← ŷ_i                     # latch = zero-flux valve

# hysteresis RESET coil
if L_i = 1 and c_i^(k) ≤ θ_reset:   L_i ← 0                            # deadband Δ = θ_set−θ_reset

# contradiction-detector interlock rung (the key novelty vs MDLM/LLaDA)
R_c^(k) = | verifier_c(ŷ_latched, p_flow) |   for each constraint c     # residual energy
if max_c R_c^(k) > 0:
    i* ← argmin_{i latched in argmax_c R_c} (c_i^(k) − θ_reset)          # lowest-margin latch
    L_{i*} ← 0;  x_{i*}^(k) ← mask                                       # RESET back to flow

# valve-throttled compute: latched coordinates get g_i = 0 (frozen, skipped
# in the next forward pass's update; attention still reads them)
x^(k+1) = x^(k) + diag(1 − L^(k)) · Δ_θ(x^(k))                          # only unlatched flow
```

The contradiction rung uses exactly the bidirectional attention the AR model lacks: the verifier residual `R_c` is a *global* quantity evaluated on the full snapshot each tick. **Verified toy instance (check family 3):** 4 variables, constraints `x1+x2=x3`, `x2+x3=x4`, true solution `(1,2,3,5)`, deterministic noisy proposals where `x3` looks most confident (`9/10`) with the *wrong* value `4` at `k=0`. Naive irreversible argmax commit ends at `(1,2,4,5)` with **2 violations**; the latched flow with `θ_set=4/5, θ_reset=3/5` and contradiction reset **unlatches the bad commit, reconverges to `(1,2,3,5)` with 0 violations in 6 switches**. Matched negative cases: trip-threshold miscalibrated to `10^6` (interlock never fires) degrades to the naive result (2 violations); zero hysteresis (`θ_set=θ_reset=7/10`) chatters (8 switches vs 6) — both quantified, both fatal.

### Architecture B — Omnidirectional Flow-Valve DiT (switched/controlled probability-flow ODE with proportional valves and CBF interlocks)

Continuous-time controlled dynamics on the canvas `x(t) ∈ ℝ^d`:

```
ẋ = Π_{C(x)} ( G_φ(x,t) ⊙ v_θ(x,t) )  +  u_interlock(x,t)
```

- `v_θ(x,t)`: learned velocity/score field (the "pump").
- `G_φ(x,t) = diag(g_i)`, `g_i = σ(−β·κ_i(x,t)) ∈ (0,1)`: per-coordinate **proportional valve** driven by local curvature `κ_i` (e.g. diagonal Fisher/Hellinger curvature — recall verified Softmax–Hellinger curvature `1/4` — or Tweedie–Tikhonov SNR `‖x̂₀(x_t)−x_t‖²/σ_t²`). High curvature/uncertainty → valve throttles (small steps near saddle ridges); low curvature → wide open. Backpressure = the curvature term itself: congestion (high local curvature) feeds back to reduce upstream flow.
- `Π_{C(x)}`: exact projection onto the tangent cone of the invariant set `C` (CBF rung). For the sphere invariant this is `I − x̂x̂ᵀ` — **the verified RMSNorm ε→0 radial annihilation operator**, so the norm-preserving flow on `S^{d−1}` is Architecture B with the radial valve normally-closed. For linear invariants it is the verified half-space CBF correction.
- `u_interlock`: hard constraint projection (type/arithmetic/conservation), applied *inside* the vector field, not as a loss.

Interaction with verified operators:
- **ReLU² PSD Jacobian** (W18-TRAIN1): valve rungs built from `ReLU²` gates have PSD diagonal Jacobians — no gate-switch sign flips inside the valve law, so `G_φ` varies smoothly and the switched system avoids the SwiGLU gate-switch fragility (Paper 2 v2 failure mode) *inside* the continuous layer.
- **Value-residual skip paths** (affine numerator / quadratic denominator ⇒ winner sets are exact intervals): carry latched reference states `x_ref` across scan cycles as a skip connection, so the field `v_θ` is evaluated *relative to* the latched state — the interval-winner structure means the latch decision boundaries are exact intervals in the readout, i.e. threshold selection `θ_set` is a well-posed interval problem, not a knife-edge.
- **Radial-vs-tangential geometry on `S^{d−1}`**: radial errors are annihilated by the resolvent (factor `dε/(dε+‖x‖²)`), tangential errors carry the Fisher curvature (`1/4` Hellinger) — so valve authority should be allocated *tangentially*, and radial drift is exactly what the interlock projection removes. Deadband `Δ` in Architecture A and resolvent radial gain in Architecture B are the same anti-oscillation mechanism in discrete and continuous coordinates.

### Architecture C — Hybrid ladder-logic × neural flow (crisp symbolic rungs interleaved with smooth score field)

Two-layer semantics with an exact coupling:

```
continuous layer:  ẋ = v_θ(x, t)                      smooth neural score/velocity field
discrete layer:    ℓ^(k+1) = g(x^(k), ℓ^(k))           deterministic ladder rungs /
                                                       finite-state guard table /
                                                       exact arithmetic & constraint checkers
coupling:          x^(k+1) = Π_{C(ℓ^(k+1))}( x^(k) + η·v_θ(x^(k), t_k) )   # projected/switched
```

The crisp layer contains only objects with **exact decidable semantics**: Boolean guards, integer arithmetic checkers, type constraints, finite-state interlock tables. The smooth layer contains only the learned field. Coupling is by **projection and switching**, not by backprop through the logic.

**Why separation solves the gate-switch fragility:** in a purely soft network (SwiGLU etc.), the discrete decision (which gate is active) is *inside* the differentiable path, so gradients flow through a discontinuous switch — the verified Paper-2 v2 failure. In Architecture C the discrete state `ℓ` is updated by an exact, non-differentiated guard table; the continuous field `v_θ` is trained only within each mode `ℓ` (mode-conditioned vector fields `f_ℓ`), and mode transitions happen at guard surfaces with a **dwell-time constraint** (`τ_min` ticks between switches). Training gradient never crosses a hard latch; inference gets exact invariants. This is the standard hybrid-systems answer (mode-wise smooth dynamics + guarded transitions + dwell time) applied to neural fields — and it is precisely what pure attention/SwiGLU stacks cannot express because they have no discrete state variable `ℓ` at all.

---

## 4. SOP-27 future-back inversion + recursive why-peel (T1–T4) + honest obstructions

**Future-back (stand in the solved future).** If PLC-gated omnidirectional diffusion works, today's defaults look obviously broken:
- *Irreversible commit* (argmax unmasking, causal decoding) looks like a latching circuit with the RESET coil physically removed — we would ask why anyone shipped a flip-flop with no reset.
- *Soft penalty losses for hard constraints* look like safety interlocks implemented as "please try not to" — the invariant leaks at inference by construction.
- *Fixed step counts and uniform per-token compute* look like a scan cycle with the clock hard-wired and every valve welded open.
- *Monotone latch state* (prefix only grows) looks like a state machine with no transitions back — a one-way ratchet sold as "generation".

**Why-peel: why does coupling discrete interlocks/latches with continuous flow work, and where does it fundamentally fail?**

- **T1 (mechanism):** Does the coupling actually help? Yes — verified in the toy: the contradiction-reset rung converts an unreachable error state (naive: 2 violations, true solution excluded from the reachable set after the bad commit) into a reachable one (latched: 0 violations). The mechanism is *reachability repair*: RESET transitions enlarge the reachable set of the hybrid system to include states that irreversible commit excludes. Bedrock: reachable-set inclusion for hybrid automata.
- **T2 (stability):** Why doesn't the switching destabilize the flow? Because of the dwell-time/hysteresis structure: with `Δ > 2δ` (deadband exceeds twice the perturbation bound) switching is *finite* (verified: 0 switches when the band lies inside the deadband; `≤ ⌊KJ/Δ⌋+1` under slew limit). Finite switching + mode-wise stable flows (each `f_ℓ` contractive toward the data manifold) ⇒ Lyapunov stability of the hybrid system via a common/multiple Lyapunov function with dwell-time conditions. **Bedrock: Lyapunov stability + dwell-time lemma for switched systems.** Without hysteresis, Zeno chattering (infinitely many switches in finite time) destroys both stability proofs and implementation (verified: 21 switches vs 0 on the straddling oscillation).
- **T3 (invariance):** Why are hard interlocks exact rather than approximate? Because projection onto the tangent cone / CBF half-space makes the invariant *identically preserved* at every step (verified exactly in ℚ: `h(x')=0`, `‖x'‖²=1`), whereas a soft penalty only bounds the *expected* violation — it leaks exactly on the adversarial tail where inference actually lands. **Bedrock: forward invariance of projected dynamical systems / CBF safety theorems; cone duality (Schur/Farkas, verified W18-B6) is what makes the projection computable locally.**
- **T4 (certified bedrock / false-bedrock suspects):** Certified: (a) hysteresis gap `Δ > 2δ` ⇔ finite switching (sharp, verified both sides); (b) tangent-cone/CBF projection ⇔ exact invariant preservation; (c) RMSNorm resolvent = radial valve closing as `ε→0` with exact tangential preservation; (d) reachability repair via RESET rungs. **FALSE_BEDROCK_SUSPECT:** "bidirectional iterative dynamics alone (without the discrete logic layer) already give error correction" — plain diffusion *does* iterate, but with no latch state it cannot *commit* anything, so it pays full compute on every coordinate every tick and cannot enforce discrete invariants exactly; and "soft attention can learn the interlocks" — soft attention has no discrete state variable, so any learned 'latch' is a continuous approximation that chatters near boundaries (the verified zero-hysteresis failure) and leaks invariants.

**Honest obstructions (every one):**
1. **Zeno/chattering** if hysteresis or dwell time is omitted — verified quantitatively (21 vs 0 switches; sharp threshold `Δ = 2δ`).
2. **Non-differentiability of hard latches**: gradients cannot flow through SET/RESET. Options: inference-time-only control (train the field, hand-design/verify the rungs — Architecture C's choice), straight-through/Gumbel-softmax relaxations during training (bias the gradient), or bilevel optimization (inner: flow convergence; outer: threshold tuning). Each has a real cost; none is free.
3. **Invariant expressiveness**: interlocks only help for invariants expressible as *local, tractable rungs* (projections/CBFs/guard tables evaluable in one scan tick). Global, NP-hard constraints (e.g. full program correctness) cannot be enforced by local projections — the rung layer hits a computational wall; Schur/Farkas duality is only *local* (verified W18-B6 obstruction: global Riemannian transfer obstructed).
4. **Scan-cycle overhead**: each tick costs a full bidirectional forward pass; latching saves compute only if latched coordinates are actually skipped (valve `g_i=0` must translate to real FLOP savings, not just masked updates). Extra ticks `K` cost linearly.
5. **Calibration fragility**: miscalibrated trip thresholds degrade to naive behavior (verified: trip `10^6` → 2 violations, identical to naive); thresholds must be tuned per-domain, and the toy shows the failure is silent (same final-looking output, wrong constraints).
6. **Train/inference mismatch for learned valves**: `G_φ` driven by curvature estimates inherits estimation error; wrong `κ_i` throttles the wrong coordinates (backpressure misrouting).
7. **Toy-to-real gap**: all dynamical verification here is exact-ℚ on small instances; no GPU, no trained weights, no scaling claim. The theorems (hysteresis bound, projection invariance, resolvent identity) are exact and scale-free; the *architecture-level* benefit is a hypothesis until Stage-1 experiments run.

---

## 5. Verification script + falsifiable Stage-1 experiment blueprint

**Script:** `scripts/verify_flow_plc_diffusion_operators.py` — pure Python, `fractions.Fraction` everywhere exact, deterministic toy simulation, **0 bare asserts** (all checks via `check()`, exit code via `sys.exit`). **31/31 PASS**, `ALL_CHECKS_PASS=1`, byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, SHA-256 `6a59f6bc9743a051ccc548b70ca34897dd2921bf575c27ab045d6497364a6e84` (outputs in `w19flow_r4/out_{A,B,C}.txt`). Families: (1) hysteresis anti-Zeno (exhaustive `3^8` adversary, sharp `Δ=2δ` threshold, slew bound, deadband absorption 21→0); (2) CBF half-space projection, sphere tangent projector `I−xxᵀ` idempotence/symmetry/tangency, exact ℚ retraction, RMSNorm Sherman–Morrison inverse identity + radial factor `dε/(dε+‖x‖²)` monotone to 0 + exact tangential preservation; (3) toy latched-flow vs naive unmasking (2 violations → 0 violations via contradiction reset) + both negative cases (miscalibrated interlock → 2 violations; zero hysteresis → 8 switches vs 6).

**Stage-1 experiments (falsifiable, kill criteria stated):**
1. **Contradiction-reset vs irreversible commit on a real dLLM** (e.g. LLaDA-style 1B class, frozen weights, inference-only rungs): add hysteresis latching + a verifier-residual RESET rung on a constrained-generation benchmark (arithmetic word problems, JSON schema compliance). *Kill if:* reset rung reduces constraint violations by `< 20%` at matched FLOPs, or latch-switch rate exceeds `K/4` (chattering regime) on > 5% of samples.
2. **Valve-throttled flow matching (Architecture B) on a small image/latent flow model**: `G_φ` from diagonal Fisher curvature vs uniform step size, matched NFE. *Kill if:* FID/ELBO delta `< 2%` at matched compute, or valve gates saturate (`g_i ∈ {0,1}` for > 90% of coordinates — i.e. the proportional valve degenerated to a switch).
3. **Hysteresis threshold sweep on the toy scaled up** (64-variable coupled constraint system, exact integer arithmetic): map the phase diagram of final-violation rate vs `(θ_set, θ_reset, trip_threshold)`. *Kill if:* no region of threshold space achieves `≥ 50%` violation reduction vs naive at any switch budget — would falsify the reachability-repair mechanism at scale.
4. **Dwell-time ablation**: remove `τ_min` / set `Δ=0` in experiment 1. *Kill criterion (confirmation of obstruction):* switch rate explodes and violations regress toward naive — if this does *not* happen, the hysteresis theorem's premise (bounded perturbation `δ`) fails on real model confidences, which is itself a finding.

**Hygiene:** zero paid spend, zero weight downloads, zero bare asserts, CPU exact-rational verification only. No archaeology folders read; fresh-eyes independence preserved for the synthesis step.
