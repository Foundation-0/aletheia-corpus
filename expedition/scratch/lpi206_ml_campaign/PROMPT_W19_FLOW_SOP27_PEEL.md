# W19-FLOW-SOP27-PEEL: Deep SOP-27 Recursive "Why?" & False-Bedrock Sieve on Flow-PLC Diffusion

You are executing a mandatory **SOP-27 Recursive "Why?" Peel** (Aletheia Method Laws 2, 3, 4, 5, SOP-25, SOP-27) triggered by `REPORT_W19_FLOW_PLC_DIFFUSION_FRESH_FLASH.md` and `scripts/verify_flow_plc_diffusion_operators.py`.

## Inputs (Read Only — Do NOT Modify)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_FLOW_PLC_DIFFUSION_FRESH_FLASH.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/verify_flow_plc_diffusion_operators.py`

## Mission
Peel every core claim of the fresh-eyes Flow-PLC Diffusion design layer by layer using the **T1-T4 False-Bedrock Sieve**:
- **T1 (Hidden Basis / Representation Assumption):** What coordinate frame, norm, or time discretization is smuggling stability?
- **T2 (Counterexample / Adversarial Stress):** Construct the minimal exact counterexample where the claimed local guard breaks.
- **T3 (Boundary / Scale Transfer):** Where does exact-Q / finite-dimensional toy behavior break under stochastic diffusion noise, high dimension `d`, or coupled multi-variable rings?
- **T4 (False-Bedrock Tagging):** Explicitly distinguish `CERTIFIED_BEDROCK` (exact algebraic/topological necessity) from `FALSE_BEDROCK_SUSPECT` (plausible heuristics masquerading as proofs).

### Specific Deep Peels to Execute & Verify in Exact Q (`fractions.Fraction`)
1. **Peel 1 (Local Anti-Zeno vs Global Interlock Livelock / Cycle Frustration):**
   - `F1` proved `Delta > 2*delta` kills single-coil chattering.
   - Peel deeper: What happens in a **coupled cyclic interlock ring** (e.g., 3 coils with mutual contradiction-reset or odd-cycle signed frustration, or symmetric tie-breaking)? Even when every individual coil satisfies `Delta > 2*delta` and TON dwell `T_dwell >= 2`, can the coupled system enter a **macro-livelock limit cycle** where coils alternate resetting each other forever?
   - Steelman & test the **minimal exact repair**: What structural condition certifies global termination (e.g., acyclic DAG order, Knaster-Tarski monotone lattice, strict priority-ranked Lyapunov potential / watchdog escalation counter)?
2. **Peel 2 (CBF Half-Space vs Exact Riemannian Normal Cone & Dual-Constraint Conflict):**
   - `F2` verified single-constraint half-space CBF projection `Pi_C` and exact sphere projection `I - x*x^T`.
   - Peel deeper: What happens when **two or more PLC safety rungs** `h_1 >= 0, h_2 >= 0` fire simultaneously and their active half-spaces are **acute/obtuse or jointly infeasible** (`C_1 intersect C_2 = empty`, or sequential projection oscillates between faces instead of projecting onto `C_1 intersect C_2`)? Test exact-Q counterexamples: sequential projection violating `h_1` after fixing `h_2`, vs exact active-set / Dykstra / priority-tiered slack projection!
3. **Peel 3 (Continuous-Time Stochastic Diffusion Score vs Bounded Adversarial Drift):**
   - `F1` assumed bounded noise `|e_k| <= delta`. In real SDE/ODE diffusion, Gaussian score noise is **unbounded** (`sub-Gaussian` tails) and SNR explodes as `t -> 0` (or `sigma_t -> 0`).
   - Peel deeper: Under what rescaled variable (e.g., SNR-normalized log-odds / cumulative-evidence integral / EWMA filtered score) does a finite hysteresis band `Delta` control expected exit/switch rate (Kramers / Freidlin-Wentzell barrier scaling), and where does raw unnormalized score thresholding fail catastrophically?
4. **Peel 4 (RMSNorm `I - x_hat*x_hat^T` as CBF Projection vs Value-Brake Geometry):**
   - Test honestly (Law 5, 0 smuggling): Is the RMSNorm Jacobian radial killer `(I - x_hat*x_hat^T)` genuinely equivalent to a Control-Barrier projector onto `S^{d-1}`, OR is there an exact algebraic difference (radial rescaling `1/||x||` + `eps` leakage `d*eps/(d*eps + ||x||^2)` vs orthogonal projection onto the tangent space at the boundary)? State the exact algebraic identity and exact residual gap!

## Deliverables
1. **`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/verify_flow_plc_livelock_peel.py`**:
   - Pure stdlib exact rational (`fractions.Fraction`, `int`) verification script.
   - **0 floats**, **0 bare `assert`s** (use explicit checks & non-zero exit on failure), deterministic (`3x` byte-identical under `-I -B`, `-I -O -B`, `-I -B -W error`).
   - Machine-checks:
     - **P1:** Minimal cyclic 3-coil interlock ring exhibiting **macro-livelock** despite local `Delta > 2*delta` and `T_dwell >= 2`, PLUS exact termination proof check under priority-ranked Lyapunov potential / watchdog escalation.
     - **P2:** Minimal 2-rung CBF conflict showing **sequential projection violates `h_1`** after fixing `h_2`, PLUS exact simultaneous active-set intersection projection (`h_1 >= 0` AND `h_2 >= 0`) AND infeasibility detection when normal cones oppose (`n_1 + n_2 = 0` with `b_1 + b_2 > 0`).
     - **P3:** Exact rational SNR-scaling demonstration comparing unnormalized threshold vs SNR-normalized evidence filter across `sigma_t` sweep (showing exact switch blowup vs invariant stability).
     - **P4:** Exact rational residual gap between RMSNorm Jacobian `J_RMS(x)` and tangent projector `(1/r)(I - x_hat*x_hat^T)` verifying the exact radial leakage factor `d*eps / (d*eps + ||x||^2)` and exact equality iff `eps = 0` after `1/r` scaling.
   - Run 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) and record exact SHA-256 hashes in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w19flow_peel_r4/out_{A,B,C}.txt`.
2. **`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W19_FLOW_PLC_DIFFUSION.md`**:
   - Clean, dense, zero-em-dash technical report containing the full T1-T4 peel table, certified bedrock statements, `FALSE_BEDROCK_SUSPECT` rejections, exact equations from P1-P4, and updated architectural requirements for the upcoming Flow-PLC + Archaeology + Diffusion braid.
3. **`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_FLOW_SOP27_PEEL.md`**:
   - Strictly `<= 16` lines summarizing exact pass/fail counts, SHA-256 parity, top 4 peel findings, and exact file paths.

## Hard Constraints
- Zero em dashes (`\u2014`) in any file you write.
- Zero writes to `/tmp` (use `$HOME/Projects/expedition/scratch/lpi206_ml_campaign/w19flow_peel_r4/`).
- Zero network calls, zero weight downloads, zero modifications to existing files.
- Keep your final reply concise (`<= 12` lines).
