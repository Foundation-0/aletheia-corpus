# W20-STAGE2-SURPRISE-PEEL: SOP-25 Expectation-Mismatch Inversion & SOP-27 Recursive Why-Peeling on C++20 Stage-2 Neural Surprises

You are executing a rigorous **SOP-25 Surprise-to-Operator Inversion + SOP-27 Recursive Why-Peeling (L0 -> L5) + Mandatory Four-Test False-Bedrock Sieve (T1-T4) + 5-Lens Neighbor Excavation (U-1..U-5)** on the two concrete expectation-mismatches discovered in the bare-metal C++20 real neural experiments (`REPORT_W19_CPP20_DSSC_STAGE2_NEURAL.md`).

## 0. Mandatory Primary Sources to Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_CPP20_DSSC_STAGE2_NEURAL.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/dssc_stage2_neural_cpp20/dssc_stage2_neural.cpp`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/dssc_stage2_neural_cpp20/verify_stage2_neural.py` (if present) and `stage2_audit_results.json` / `run1.json` (read structured summary cleanly; do NOT dump raw `.splits`!)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/ARCHITECTURE_SPEC_W19_LAMINAR_PLC_DSSC.md`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W19_GRAND_BRAID.md`

## 1. The Two Concrete Expectation-Mismatches to Invert (SOP-25 x SOP-27)

### Surprise A: N1 `KG-N1-2 FAIL` (Violations Dropped 51.80% / 63.39%, Yet Committed-Token Churn Increased vs Unhysteretic Remasking!)
Inspect the exact code in `dssc_stage2_neural.cpp` and exact numerical breakdown in `stage2_audit_results.json` / `run1.json`. Apply **T1-T4** rigorously:
- **T1 (Prototype / Capacity / Metric-Definition Split):** Does the measured `churn` metric conflate *productive contradiction repair* (unmasking/changing a conflicting token that strictly lowers row violations $V$) with *non-productive chatter* (oscillating without net $V$ reduction)? Check the exact code path for unhysteretic remasking vs Full DSSC! Did the Full arm reset violated rows that the unhysteretic arm left frozen/unrepaired, OR did the SR-latch / contradiction-reset boundary genuinely oscillate?
- **T2 (Basis / Metric / Representation Swap):** Decompose committed-token transitions into an exact operator basis:
  $$\Delta_{\text{total}} = \Delta_{\text{repair}} (\Delta V < 0) + \Delta_{\text{neutral}} (\Delta V = 0) + \Delta_{\text{regress}} (\Delta V > 0)$$
  and analyze the exact relation between *necessary repair distance* (Hamming distance from initial frozen neural proposal to the nearest feasible $\mathbb{Z}/8$ constraint-satisfying state) and observed churn!
- **T3 (Dual / Quotient / Inversion Flip):** Formulate and prove the exact **Lyapunov-Hamming Lower Bound** (quotient inversion): if an arm reduces violations from $V_{\text{init}}$ to $V_{\text{final}}$ across $r$-coupled constraints of max variable degree $\Delta_{\deg}$, what is the *strict mathematical lower bound* on committed-token changes required by ANY controller? Show explicitly when a "lower churn" baseline is actually a **stalled/infeasible degenerate basin** rather than a superior anti-Zeno controller — AND check whether ANY excess non-repair chatter remains in Full DSSC beyond that lower bound!
- **T4 (True-Bedrock Certificate or `FALSE_BEDROCK_SUSPECT`):** Certify the exact algebraic theorem in exact rational arithmetic (`fractions.Fraction`), AND explicitly state what minimal architectural/metric fix (e.g., per-violation-resolved churn ratio `churn / Delta V`, or latch-after-repair lock once a row reaches `V_row = 0`, or tracking oscillation 2-cycles separately from repair flips) resolves `KG-N1-2` honestly without moving goalposts!

### Surprise B: N2 Curvature & State-Jacobian Curl Paradox (Endpoint MSE Dropped 29.84% at NFE 8, Yet Curvature and Empirical Curl INCREASED!)
Inspect the exact N2 target transport map, MLP velocity field `v_theta(x, t)`, loss function (`M3` min-jerk + curl penalty), and inference relaminarization operator in `dssc_stage2_neural.cpp` and `run1.json`. Apply **T1-T4** rigorously:
- **T1 (Prototype / Capacity / Bug / Step-Size Split):** Inspect exact code and per-arm ablations in N2! Why did `Full` improve endpoint MSE by 29.84% while curvature & empirical Jacobian curl increased? Check:
  - Is the target velocity/displacement field intrinsically curved or rotational ($\nabla \times (T(x) - x) \neq 0$ or crossing characteristics at $t \in [0, 1]$)?
  - Does `M3` min-jerk time reparametrization $s(t) = 10 t^3 - 15 t^4 + 6 t^5$ rescale $\dot{s}(t) = 30 t^2 (1-t)^2$ (which peaks at $15/8 = 1.875 > 1$ at $t = 1/2$!) thereby amplifying instantaneous speed / spatial Jacobian norm / discrete curvature at mid-trajectory relative to uniform-speed linear flow?! CHECK THIS EXACT FORMULA!
  - Does the Honeycomb transverse damper or Reynolds-Orr shift at inference change the empirical state-Jacobian curl or discrete path curvature?
  - Was the Hutchinson curl penalty weight too weak, misaligned in scaling, or fighting against a genuinely non-zero curl in the true optimal transport/coupling map?
- **T2 (Basis / Metric / Representation Swap):** Separate **time-reparametrization curvature** (acceleration along the same 1D curve due to $\ddot{s}(t) \neq 0$ — pure tangential acceleration, ZERO geometric path curvature $\kappa_{\text{geom}} = 0$!) from **true transverse geometric curvature** ($\|v_\perp\| / \|v\|$) and **true antisymmetric vorticity** ($\|\frac{1}{2}(J - J^\top)\|_F$ normalized by $\|v\|$ or $\dot{s}(t)$)!
  - Check directly in `dssc_stage2_neural.cpp` HOW N2 actually computes "curvature" and "curl"! If N2 computed $\|(v_{k+1} - v_k)/\Delta t\|$ on an `M3` min-jerk velocity $v(t) = \dot{s}(t) \Delta x$, then even a PERFECTLY STRAIGHT LINE has nonzero $\ddot{s}(t)$ acceleration (`max |\ddot{s}| = 10/\sqrt{3} \approx 5.77`!) while true geometric curvature $\kappa_{\text{geom}} \equiv 0$!! CHECK THE EXACT CODE IN `dssc_stage2_neural.cpp`!
- **T3 (Dual / Quotient / Inversion Flip):** Test the exact quotient under arc-length / time-reparametrization invariance (Frenet-Serret curvature $\kappa = \|\dot{x} \times \ddot{x}\| / \|\dot{x}\|^3$ vs raw velocity finite difference $\Delta v$, and scale-invariant vorticity ratio $\|\Omega\|_F / \|J\|_F$ vs raw $\|\Omega\|_F$)! Also check the genuine obstruction: when the target coupling $(x_0, x_1)$ is NOT the gradient of a convex potential ($\nabla \times T \neq 0$), Brenier's theorem forbids any curl-free straight-line transport map!
- **T4 (True-Bedrock Certificate or `FALSE_BEDROCK_SUSPECT`):** Certify every exact identity in `fractions.Fraction` (`scripts/verify_stage2_surprise_peel.py`), diagnose honestly how much of the curvature/curl rise is (a) `M3` time-reparametrization artifact vs (b) genuine target non-conservativity / crossing rays vs (c) inference-operator mismatch vs (d) genuine unclosed boundary (tag `FALSE_BEDROCK_SUSPECT` explicitly if any piece remains open!).

## 2. Mandatory Deliverables
1. **`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W19_STAGE2_NEURAL_SURPRISE.md`:**
   - Complete L0 -> L5 recursive Why-Peeling for BOTH Surprise A (N1 `KG-N1-2`) and Surprise B (N2 curvature/curl paradox).
   - Explicit **T1-T4 False-Bedrock Sieve** tables for both surprises.
   - **5-Lens Neighbor Excavation (`U-1..U-5`)** showing what new operators, diagnostics, and Stage-2b falsifiable experiments emerge from inverting both surprises (and exact crisp framing for **Paper 3**!).
2. **`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/verify_stage2_surprise_peel.py`:**
   - Pure exact-rational (`fractions.Fraction` / `int`, ZERO floats, ZERO bare `assert`s!) verifier certifying:
     - The exact Lyapunov-Hamming repair-flip lower bound & repair-vs-chatter decomposition (`Delta_total = Delta_repair + Delta_neutral + Delta_regress`) with concrete counterexamples showing a stalled infeasible arm has lower raw churn than a repairing arm.
     - Exact `M3` min-jerk derivatives $\dot{s}(t) = 30 t^2 (1-t)^2$ (`max = 15/8` at `t=1/2`), $\ddot{s}(t) = 60 t (1-t)(1-2t)$ (nonzero raw velocity difference on an EXACT straight line with zero Frenet geometric curvature $\kappa \equiv 0$!), plus exact Brenier curl obstruction when $\nabla \times T \neq 0$, plus any exact operator identity directly found in `dssc_stage2_neural.cpp`!
   - Run **3x deterministic R4 parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm identical SHA-256 across all 3 runs!
3. **Clear the Auto-SOP27 Tracker (ONLY AFTER treatise + 3x exact-Q verifier PASS):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/scripts/breakthrough_autopeel_check.py" --mark-peeled lpi206_ml_campaign --treatise "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W19_STAGE2_NEURAL_SURPRISE.md"
   PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/scripts/breakthrough_autopeel_check.py" --mark-peeled lpi206_ml_campaign__surprise --treatise "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W19_STAGE2_NEURAL_SURPRISE.md"
   ```
   (Check exact path of `breakthrough_autopeel_check.py` first: `$HOME/Projects/expedition/scripts/` or `$HOME/.gemini/config/plugins/aletheia-research/scripts/`.)
4. **Concise Receipt (`<=18 lines`)** at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W20_STAGE2_SURPRISE_PEEL.md`
   Include: exact T1-T4 verdict for Surprise A & Surprise B, exact rational check count + 3x SHA-256, autopeel mark status, and the 2-sentence headline takeaway for Paper 3!
