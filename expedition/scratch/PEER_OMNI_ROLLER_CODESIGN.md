# External Peer Co-Design & Stress-Test Request (`EXP-OMNI-ROLLER-OPERATORS-V1`)

You are collaborating as an external mathematical & formal-methods peer (`SOP-11`) on `EXP-OMNI-ROLLER-OPERATORS-V1` (Frontier Omnidirectional Roller & Holonomic Actuation Operators, Pure-`Init` Lean `4.36.0` with literal `[]` axioms, exact-Q Python oracle, R1–R4 benchmarks).

Do NOT edit any repository files. Respond in concise, rigorous technical markdown covering these 4 concrete co-design tasks:

## Task 1: Audit Our Core Exact-Algebraic Constructions (Find Any Hidden Traps/Sign Errors)
1. **4-Mecanum CCW Perimeter Jacobian (1=FL, 2=RL, 3=RR, 4=FR):**
   - Forward map `J = (1/4) M` with rows of `M`:
     - `v_x`: `(1, 1, 1, 1)`
     - `v_y`: `(-1, 1, -1, 1)`
     - `w_tilde = L*omega`: `(-1, -1, 1, 1)`
   - Pseudoinverse `J^+ = M^T`, nullspace basis `n0 = (1, -1, -1, 1)`.
   - Verify all 4 Moore-Penrose equations (`J J^+ J = J`, `J^+ J J^+ = J^+`, symmetry of `J J^+` and `J^+ J`), verify `||J^+ v + alpha n0||^2 = ||J^+ v||^2 + 4 alpha^2`, and check whether `P_row = (1/4) M^T M` and `P_ker = (1/4) n0 n0^T` form an exact algebraic isomorphism with `PC-WSC` (`P_b = U_b U_b^T`, `P_null = I - U_b U_b^T`).
2. **3-Omni Swedish Wheel (`120 deg`) & Exact Quadratic Ring `Z[sqrt(3)]`:**
   - Inverse kinematics `w_1 = 2 v_y + 2 w`, `w_2 = -s v_x - v_y + 2 w`, `w_3 = s v_x - v_y + 2 w` with `s^2 = 3` (or general nonzero `s`).
   - Verify `det = 12 s`, explicit forward-kinematics inverse without floats, and exact energy norm `w_1^2 + w_2^2 + w_3^2` in terms of `v_x^2, v_y^2, w^2`.
3. **Controlled Nullspace Preload vs Kamm Friction-Circle Saturation:**
   - Given backlash deadzone `|u_i| <= b` and Kamm limit `u_i^2 + f_perp_i^2 <= F_max^2` (1D traction ceiling `|u_i| <= F_max`):
   - For diagonal command `v = (1, 1, 0)` -> `u^* = (0, 2, 0, 2)`, check exact feasibility window for `alpha > 0` eliminating deadzone on all 4 wheels while staying inside Kamm circle.
   - Give the exact general closed-form interval `[alpha_min, alpha_max]` for ANY `u^* = (u1, u2, u3, u4)` and `F_max`, plus a subtle adversarial case where a naive positive-only preload fails or where `alpha` must be negative!
4. **Hexagonal Active Roller Bed (`Celluveyor`) in Exact `Z[sqrt(3)]` Axial Coordinates:**
   - Cell center at axial `(q, r) in Z^2` maps to scaled Cartesian `x = 2q + r`, `y = r * sqrt(3)`.
   - Rigid-body affine field `v_c = v_P + omega * (-y_rel, x_rel)`.
   - Check exact integer squared-distance formula `4(q^2 + qr + r^2)`, zero pairwise radial stretch, discrete moment of inertia on a 7-cell hex rosette (`I = 24`), and exact overlap scrub lower bound `||w - v1||^2 + ||w - v2||^2 >= (1/2) ||v1 - v2||^2`.

## Task 2: Propose 8 High-Value Pure-`Init` Lean 4.36.0 Theorems (`[]` Axiom-Free)
Suggest 8 sharp, non-trivial mathematical theorems (algebraic identities, Cauchy-Schwarz/Pythagorean bounds, constructive singularity obstructions, Kamm-circle / spherical Cayley retraction theorems) that strengthen `OmniRollerOperators.lean` beyond basic linear checks and can be proved with ZERO axioms (`[]`) using `Int` arithmetic and reflective polynomial normalization (`ZExpr`).

## Task 3: Stress-Test Benchmarks R1–R4 & R5 Adversarial Falsification Controls
Identify 4 potential weak spots or subtle failure modes in Benchmarks R1–R4 (e.g. unicycle curvature scaling, Kamm friction-circle 2D coupling with lateral disturbances, hex-bed rigid-body drift under Euler integration vs exact SE(2) exponential map, or matched-null fairness in R5) and propose concrete hardening checks.

Keep your answer tight (<180 lines), concrete, and formula-exact.
