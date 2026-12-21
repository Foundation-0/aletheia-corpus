# Task: W19-FLOW-PLC-FLASH-FRESH — Fresh-Eyes Mathematical Design: Omnidirectional Flow Control + PLC Logic/Gates Applied to Diffusion & Flow-Matching Architectures (`LPI-231`)

You have **COMPLETELY FRESH EYES** on a deep, unformalized architectural intuition from our PI:
> *"Combine **omnidirectional flow control systems** and **PLC (Programmable Logic Controller) controls and their logic systems / gates** with neural networks — specifically **diffusion and flow-matching models**, where iterative bidirectional dynamics may be the natural native medium that autoregressive LLMs could never provide."*

Approach this from **first principles** — zero hype, zero poetic handwaving, pure exact mathematics, control theory, dynamical systems, and deep learning architecture design!

## 1. Grounding Context (Keep Minimal So Your Eyes Stay Fresh!)
Read ONLY these two tiny receipts (for exact verified mathematical bedrock from our recent work, so any connections are exact Law-5 operator maps rather than vocabulary analogies):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18BRIDGE1_MATH_ML.md` (RMSNorm rank-1 Woodbury–Tikhonov resolvent $J_x = \rho^{-1}(I + xx^\top/(d\varepsilon))^{-1}$, $\varepsilon \to 0$ radial annihilation, Softmax–Hellinger curvature $1/4$, Schur/Farkas local duality)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_TRAIN1_SPEEDRUN.md` (value-residual affine/quadratic interval winners, `ReLU²` PSD Jacobian removing SwiGLU gate-switches)

Do **NOT** read our old archaeology folders — another worker (`subq-savant-1.4-free`) is doing historical excavation separately so our final synthesis gets TRUE independent convergence between fresh-eyes theory and prior ideas!

## 2. Core Design Questions to Crack From First Principles
Strip labels (`Stage A -> Stage B`) to exact mathematical operators and answer all 5 deeply:

1. **What IS a PLC + Omnidirectional Flow Control System Mathematically?**
   Decompose industrial PLC + omnidirectional fluid/network flow control into exact formal primitives:
   - **Scan Cycle** ($x^{(k)} \mapsto x^{(k+1)}$ at clock tick $k = 0, \dots, K$): read all sensors simultaneously (global state snapshot) -> evaluate deterministic rung logic -> update latches/timers/interlocks -> actuate continuous proportional valves -> repeat. **Notice:** Diffusion denoising ($t_K \to t_0$) ALREADY has the exact synchronous scan-cycle structure that causal autoregressive decoding lacks!
   - **Omnidirectional Proportional Flow Control (Valves, Backpressure, Conservation, Routing):** Unlike causal one-way pipelines, omnidirectional flow moves mass/probability/information in ANY direction along a graph/manifold with directional throttling (valves), backpressure (congestion/curvature feedback), and conservation laws ($\partial_t \rho + \nabla \cdot (\rho v) = 0$, Kirchhoff flux conservation, optimal transport).
   - **PLC Rung Logic, Latches (SR Flip-Flops), Hysteresis / Deadband, Timers (`TON`/`TOF`), & Hard Safety Interlocks:**
     - **Latching (`SET`/`RESET` with hysteresis):** Once a coordinate/token/sub-structure crosses an upper certainty threshold $\theta_{\text{lock}}$ (and stays stable for timer $\tau$), latch it (`freeze` / zero-flux valve) — UNLESS an explicit interlock / contradiction reset coil trips (`RESET` back to unresolved flow when downstream constraints clash!). Contrast this with naive irreversible unmasking in MDLM/LLaDA!
     - **Hard Interlocks (Control Barrier Functions / Exact Projection Rungs):** Safety/conservation/type/arithmetic invariants enforced as non-negotiable algebraic projections or barrier inequalities inside every scan cycle (not soft penalty loss terms that leak at inference!).
     - **Deadband & Anti-Windup Damping:** Suppressing high-frequency oscillation/chattering near sharp discrete decision boundaries or saddle ridges (connecting directly to RMSNorm radial annihilation vs tangential Fisher curvature!).

2. **Why Did Standard Autoregressive LLMs Block This — And Why Does Diffusion Unlock It?**
   Give exact structural reasons (irreversible causal commit, zero global scan cycle, exposure bias, fixed compute per token, one-way attention) vs diffusion/flow-matching (bidirectional global canvas, continuous-time ODE/SDE vector field $v_\theta(x_t, t)$, iterative error correction, variable per-coordinate convergence speed, adaptive test-time scan steps).

3. **Concrete Novel Architecture Proposals (Build 3 Distinct, Mathematically Exact Candidate Architectures — Not Handwavy Diagrams!):**
   - **Architecture A — PLC-Latched Masked Diffusion Transformer (Discrete dLLM with SR-Flip-Flop Coils, Hysteresis & Contradiction-Reset Interlocks):**
     - Exact update equations for continuous-to-discrete scan cycle: confidence latch coil $L_i^{(k)} \in \{0,1\}$, hysteresis thresholds $(\theta_{\text{set}}, \theta_{\text{reset}})$, contradiction-detector reset rung (using bidirectional attention / residual energy / verifier residual to *unlatch* earlier bad commits!), and valve-throttled compute skipping on latched coordinates.
   - **Architecture B — Omnidirectional Flow-Valve DiT (Switched / Controlled Probability-Flow ODE with Proportional Valves & Control-Barrier Interlocks):**
     - Exact continuous-time dynamics $\dot{x} = \Pi_{\mathcal{C}(x)}\big(G_\phi(x, t) \odot v_\theta(x, t)\big) + u_{\text{interlock}}(x, t)$, where $G_\phi$ is a coordinate/edge-wise omnidirectional proportional flow valve matrix driven by local curvature / Tweedie-Tikhonov SNR / backpressure, and $\Pi_{\mathcal{C}}$ or a Control Barrier Function (CBF) enforces exact invariants along the trajectory!
     - Analyze exact interaction with our verified operators: `ReLU²` PSD Jacobians (preventing erratic gate-switches inside valve rungs), value-residual skip paths (carrying latched reference states across scan cycles), and radial-vs-tangential geometry on $S^{d-1}$!
   - **Architecture C — Hybrid Ladder-Logic × Neural Flow Architecture (Explicit Differentiable / Crisp Symbolic Rung Layer Interleaved With Neural Score Field):**
     - Separate **crisp exact discrete state/interlock logic** (deterministic ladder rungs / finite-state guard table / exact arithmetic or constraint checkers) from **smooth continuous neural flow** (the score/velocity field), coupled via exact projected/switched dynamical system semantics! Explain WHY separating crisp logic from continuous flow solves failure modes that purely soft attention/SwiGLU networks keep hitting (like our Paper 2 v2 gate-switch fragility!).

4. **Mandatory `SOP-27` Future-Back Inversion + Recursive "Why?" Bedrock Peel (T1–T4) + Honest Obstructions!**
   - Stand in the solved future (where PLC-gated omnidirectional diffusion models work) and look back: which default assumptions in today's diffusion & LLM architectures suddenly look obviously broken?
   - Peel *"Why does coupling discrete PLC interlocks/latches with continuous omnidirectional flow work, and where does it fundamentally FAIL?"* down to certified mathematical bedrock (Lyapunov stability, Control Barrier Functions, switched-system dwell-time / Zeno-chattering obstructions, gradient discontinuity across hard latches during training, inference-only vs end-to-end differentiable trade-offs!).
   - State **every honest obstruction** clearly (Zeno oscillation if hysteresis is omitted; non-differentiability of hard latches requiring straight-through / Gumbel / bilevel or inference-time control; failure when invariants aren't expressible as local/tractable rungs; extra scan-cycle overhead!).

5. **Exact Small Verification Script (`3×` Multi-Flag Byte-Identical, `0` Bare Asserts!) + Falsifiable Stage-1 Experiment Blueprint:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/verify_flow_plc_diffusion_operators.py` (`0` bare `assert`s, pure Python / exact `fractions.Fraction` where exact + clean deterministic toy simulation where dynamical):
     1. Exact-$\mathbb{Q}$ proof check of **Hysteresis Anti-Zeno Theorem** (showing a 0-hysteresis latch chatters indefinitely under bounded perturbation $\delta$, whereas hysteresis gap $\Delta > 2\delta$ guarantees finite switching bound!).
     2. Exact-$\mathbb{Q}$ proof check of **Control-Barrier / Tangent-Cone Flow Invariance** (showing a proportional-valve velocity projected onto the barrier half-space preserves linear/quadratic invariants identically at every discrete/continuous step, unifying with our Paper 2 v2 radial projection $I - \hat{x}\hat{x}^\top$!).
     3. Toy **Omnidirectional Latched-Flow vs Naive Unmasking** exact small-system test (e.g., 4–8 variable coupled constraint / arithmetic satisfaction under noisy score perturbations) proving quantitatively when contradiction-reset unlatching beats irreversible commit, AND a matched negative case where poor interlock calibration hurts!
   - Run `verify_flow_plc_diffusion_operators.py` across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` confirming byte-identical stdout SHA-256!

## 3. Outputs & Hygiene
- Full fresh-eyes design report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_FLOW_PLC_DIFFUSION_FRESH_FLASH.md`
- Verified script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/verify_flow_plc_diffusion_operators.py`
- Compact receipt (`<=18L`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_FLOW_FLASH_FRESH.md`
- ZERO bare `assert`s; ZERO paid spend; ZERO weight downloads.
