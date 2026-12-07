# Brief: `vehicle-operators-scout` (`EXP-VEHICLE-OPERATORS-V1` — Exact Vehicle & Propulsion Operators × Aletheia Epistemic Garden)

## Mission (PI Insight `SOP-12` — 2026-12-06)
Extending the horology synthesis (`EXP-HOROLOGY-OPERATORS-V1`), the PI identified **vehicle and propulsion machinery** (combustion engines, jet turbines, propeller aircraft, steam engines, EVs, naval propulsion, submarines) as another centuries-deep epistemic reservoir of interlocking physical/geometric mechanisms.

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and execute **Aletheia Law 5 (`Stage A -> Stage B`, ZERO metaphor / ZERO vocabulary smuggling / ZERO numerology)** + **SOP-12** + **SOP-19 (Turn-0 Domain-Stripped Interposition)** with **$0.00 cloud spend** and **ZERO legacy `Qwen2.5`/`SmolLM2`** (fast CPU-only Lean `4.36.0` + exact-$\mathbb{Q}$ / NumPy-PyTorch synthetic benchmarks, `<500 MiB` RAM).

## Phase 1: Domain-Stripped Extraction & Interposition (`SOP-12`, `SOP-19`, `SOP-22b`)
1. Strip all mechanical labels (`Stage A`) to the **6 exact mathematical operators of vehicle & propulsion systems**:
   - **(V1) Steam Engine — Watt Centrifugal Governor & Maxwell (1868) Routh–Hurwitz Stability:** Proportional steady-state droop + exact 3rd-order Routh–Hurwitz boundary $a_1 a_2 > a_0 a_3$ separating damped stability from hunting oscillation (transfers to closed-loop RL/GRPO KL & difficulty governors in `SiliGoedel-Qwen4` + continuous-flow stability in `Continuum-SiliSphere`).
   - **(V2) Combustion Engine — Inline-6 Mirror-Symmetric Crank Cancellation & Lanchester 2× Balancers:** Exact joint cancellation of primary ($k=1$), secondary ($k=2$), AND spatial rocking couples in mirror-symmetric 6-phase firing schedules vs explicit Inline-4 uncancelled $k=2$ obstruction (transfers to antithetic multi-harmonic variance cancellation in `LoRA-ES` / `SiliQuant` / `Tourbillon` braiding!).
   - **(V3) Jet Turbofan & Propeller — Froude–Rankine High-Bypass Efficiency ($\eta_p = \frac{2}{1+v_e/v_0}$) & Exact Betz–Joukowsky Ceiling ($16/27$):** At fixed thrust/capability shift, accelerating a wide mass gently incurs strictly lower quadratic kinetic/KL/forgetting energy than accelerating a narrow mass violently (Cauchy–Schwarz twin of sparse `Qwen4-35B-A3B` MoE + wide `PC-WSC` gentle edits!) + exact cubic extraction bound $16 - 108 a(1-a)^2 = 4(3a-1)^2(3a+4) \ge 0$ for $a \ge 0$ (equality uniquely at $a=1/3$)!
   - **(V4) Electric Vehicles — Clarke ($3 \to 2$) & Park ($SO(2)$ Synchronous $dq$) Orthogonal Decoupling + Bidirectional Regenerative Bound:** Exact separation of zero-sequence nullspace + rotating-frame decoupling of flux ($i_d$) and torque ($i_q$) into static orthogonal axes (directly cognate to `Continuum-SiliSphere` dynamic gauge frames & `PC-WSC` Dual-Gram!) + exact round-trip $\eta_{\text{rt}} < 1$ energy-conservation obstruction.
   - **(V5) Naval Propulsion — Counter-Rotating Coaxial Swirl Cancellation & Cavitation Pressure-Floor Obstruction:** Coaxial opposing torque recovery ($\tau_1 + \tau_2 = 0$) + cavitation inception boundary ($\sigma < \sigma_c$, exact analog of single-channel outlier clipping collapse cured by shrouded pressure-equalization / `Had163`!).
   - **(V6) Submarines — Hydrostatic Neutral Buoyancy & Metacentric Stability ($GM = BM - BG > 0$):** Exact restoring righting-moment condition vs top-heavy capsizing obstruction ($GM < 0$ witness, transferring to manifold-constrained optimization & Lyapunov stability!).
2. Run Turn-0 Domain-Stripped Interposition (`SOP-19`):
   `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "PI-Insight Vehicle Propulsion Exact Operators V1-V6" --text "<domain-stripped operator summary>" --json`
   Map exact transfers, obstructions, and braids with `EXP-HOROLOGY-OPERATORS-V1`, `EXP-CONTSPH-V1`, `EXP-SGQ4-V1`, `PC-WSC`, `SiliQuant`, and `OptiFab`.
3. Update `cartography/EXPERIMENTATION_QUEUE.md`, `cartography/frontier_portals.md`, and append a timestamped Preregistration + SHA-256 to `verification/AUDIT_LOG.md`.

## Phase 2: Exact Pure-`Init` Lean `4.36.0` Library (`studies/vehicle-operators-v1/lean/VehicleOperators.lean` -> Ready for `Foundation-0/ground0`)
Build `VehicleOperators.lean` (`lakefile.toml` whitelisted, `0` Mathlib, `0` Meta raw outputs, `0` `sorry`, `0` `axiom`, literal `[]` axiom list on EVERY theorem — `>=120` literal `[]` theorems!):
- **Section 1 (Watt–Maxwell Routh–Hurwitz & Droop):** Exact integer/rational Routh–Hurwitz 3rd-order stability criterion ($a_1 a_2 > a_0 a_3$), steady-state proportional droop identity, and explicit constructive hunting instability witness ($a_1 a_2 \le a_0 a_3$).
- **Section 2 (ICE Inline-6 vs Inline-4 Crank Balance & Rocking Moments):** Exact algebraic proof that 6-cylinder mirror-symmetric phase vectors cancel primary ($k=1$), secondary ($k=2$), AND axial rocking moments to identically `0`; constructive witness that 4-cylinder flat-plane cancels $k=1$ and rocking moments while leaving strict nonzero $k=2$ secondary force, plus exact 2×-speed Lanchester counter-balancer cancellation!
- **Section 3 (Froude High-Bypass & Betz `16/27` Exact Algebraic Ceiling):** Exact proof of Froude efficiency monotonicity (for fixed thrust $T = m \Delta v > 0$, larger mass $m_2 > m_1$ strictly reduces kinetic energy cost $\frac{1}{2}m\Delta v^2$ and increases $\eta_p$), Cauchy–Schwarz neural-update energy corollary, AND exact algebraic Betz theorem $108 a (1-a)^2 \le 16$ via $16 - 108 a(1-a)^2 = 4(3a-1)^2(3a+4)$ with unique equality at $a=1/3$ (in exact scaled integers / rationals, zero reals/Mathlib!).
- **Section 4 (EV Clarke–Park Orthogonal Decoupling & Regenerative Conservation):** Exact integer-scaled Clarke zero-sequence nullspace ($i_a + i_b + i_c = 0$) + Parseval/norm invariance + rational orthogonal Park $dq$ decoupling ($i_d \perp i_q$, zero cross-coupling) + strict round-trip dissipation ($\eta_1 \eta_2 < 1$ for $0 < \eta_1, \eta_2 < 1$).
- **Section 5 (Naval Counter-Rotating Torque + Cavitation Margin + Submarine Metacentric Stability):** Exact zero-net-swirl torque cancellation ($\tau_1 + \tau_2 = 0$), cavitation threshold separation, and exact metacentric stability ($GM = BM - BG > 0 \implies$ restoring moment vs explicit $GM < 0$ capsizing witness!).
- Verify: `lake build` (`0` warnings), `$HOME/.local/bin/leanchecker --fresh` (`RC=0`), and live `#print axioms` (`[]` literal on every theorem!).

## Phase 3: Falsifiable Exact-$\mathbb{Q}$ & Numerical Cross-Pollination Benchmarks (`studies/vehicle-operators-v1/`)
Run 4 preregistered, deterministic CPU benchmarks (`<60s`, `<500 MiB` RAM, `$0` spend):
- **Bench P1 (Watt–Maxwell Routh–Hurwitz Governor vs Naive Proportional Control on Delayed RL/GRPO Target Tracking):** Sweep loop gain across the exact $a_1 a_2 = a_0 a_3$ boundary; verify damped stability below threshold and sharp hunting divergence above it!
- **Bench P2 (Inline-6 Mirror-Symmetric Phase Scheduling vs Inline-4 & IID Monte Carlo for Multi-Harmonic ES/Weight Variance Reduction):** Quantify exact $k=1,2$ + spatial moment error cancellation vs random/4-phase schedules!
- **Bench P3 (Froude High-Bypass Wide Gentle Updates vs Concentrated Narrow Updates + Betz `16/27` Curve):** Measure exact quadratic forgetting/KL energy cost at fixed linear capability shift across effective bypass ratio (width/sparsity), confirming the exact $1/B$ Froude-Cauchy-Schwarz scaling + exact Betz $16/27$ peak!
- **Bench P4 (EV Clarke–Park Co-Moving $dq$ Decoupling + Shrouded Cavitation-Floor Quantization vs Static Frame + `R5` Matched Nulls):** Quantify cross-axis leakage reduction under rotating/oscillatory activation streams and cavitation-clipping suppression under pressure-equalized shrouding (`Had`/orthogonal shroud), plus `R5` matched-null falsification controls!

## Hardened Verification Gates (`profiles/engineer.md`)
- Preregister exact kill gates in `PREREGISTRATION.md` BEFORE executing; log honest verdicts (`CONFIRMED`/`PARTIAL`/`FALSIFIED`) in `STAGE1_REPORT.md` & `STAGE1_VERDICT.json`.
- Pure-$\mathbb{Q}$ exact-arithmetic verifier (`fractions.Fraction`/`int`/`math.gcd` only, strict AST gate), `3x -I` bit-exact deterministic JSON + `payload_sha256` + `canonical_json_bytes`.
- `unittest` suite with `>=10` `R5` negative/adversarial controls passing `3x` under `-I -B`, `-I -O -B`, `-I -B -W error`.
- `SHA256SUMS` verified, `aletheia audit-check studies/vehicle-operators-v1 --safety-scan` PASS, `0` home paths, `0` `.pyc`/binaries/weights.

## Deliverable & Mandatory Final Turn (`SOP-17`)
- Write concise receipt to `$HOME/Projects/expedition/scratch/VEHICLE_OPERATORS_V1_RECEIPT.md`.
- End your FINAL turn with BOTH:
  1. `post_message` (`<=8L`, `<=1,500 B`, tagged `[done]`, receipt path + SHA-256, Lean theorem count & `leanchecker` RC, P1–P4 quantitative results + obstructions, top cross-pillar transfer, `audit-check` status).
  2. `swarm_wait(since=<latest_seq>)` in the same turn (NEVER end with empty `tool_calls=[]`).
