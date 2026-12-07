# Immutable Preregistration: `EXP-OMNI-ROLLER-OPERATORS-V1`

**Timestamp (UTC):** `2026-12-06T12:37:00Z` (Pre-execution v1.1 revision incorporating `SOP-11` external peer audit by `qwen/qwen4-max` prior to any Lean coding or benchmark execution)
**Owner:** `omni-roller-scout` (Assignment `#7145`, Portal `532`, extending the physical-mechanisms arc: `Horology` [Portal 528] x `Vehicles` [Portal 529] x `F1/Hypercars` [Portal 530] x `Frontier Sea & Air` [Portal 531] x `Omnidirectional Roller & Holonomic Actuation` [Portal 532])
**Policy Compliance:** Aletheia Law 5 (`Stage A -> Stage B`, ZERO metaphor / ZERO vocabulary smuggling / ZERO numerology), `SOP-11` (active external-CLI peer co-design), `SOP-12`, `SOP-19`, `SOP-20`/`K-06` (1 serialized Lean proc at a time), `SOP-22b`, `profiles/engineer.md`.
**Compute & Budget:** `$0.00` cloud spend, `CPU_ONLY` (`<60s`, `<400 MiB` RAM), `0` legacy `Qwen2.5`/`SmolLM2`, `0` large model downloads/loads, `Law-4: N0` (exact formal Pure-`Init` Lean `4.36.0` proofs, exact-$\mathbb{Q}$ verifiers, and deterministic CPU benchmarks — no GPU energy or hardware throughput claims).

---

## 1. Stage A: Domain-Stripped Mathematical Operators (`R1`–`R5`) & Honest Obstructions

All mechanical labels (Liddiard omnidirectional tires, spherical ball-drives / Ballbot, 3-omni Swedish wheels, 4-Mecanum wheels, and `Celluveyor`-style hexagonal active omnidirectional roller beds) are stripped to exact kinematics, linear algebra, convex optimization, and differential geometry BEFORE any cross-org transfer (`Stage B`):

1. **`R1` — Non-Holonomic Pfaffian Wall vs Full-Rank Holonomic Velocity Span:**
   - *Operator (Non-Holonomic Obstruction):* A standard rolling-without-slipping wheel at heading unit vector $(c, s)$ ($c^2 + s^2 = 1$) enforces the rank-1 Pfaffian constraint $[-s, c] \cdot (v_x, v_y)^T = 0$. The orthogonal lateral direction $(-s, c)$ yields Pfaffian residual $c^2 + s^2 = 1 \ne 0$, strictly blocking 1-step lateral displacement. To achieve lateral shift $\delta > 0$ under curvature bound $|\kappa| \le 1/R$:
     - Any 2-arc parallel-parking maneuver of radius $R$ and half-angle $\phi$ satisfies exact lateral shift $\delta = 4 R \sin^2(\phi/2)$ and chord lower bound $L_{\text{lb}} = 4 R \sin(\phi/2)$, giving the exact algebraic law $L_{\text{lb}}^2 = 4 R \delta$ and path-length ratio $L_{\text{arc}} / \delta > L_{\text{lb}} / \delta = \sqrt{4R/\delta} > 1$ for all $0 < \delta < 4R$.
     - A small-amplitude 4-step Lie-bracket commutator cycle of step $\epsilon > 0$ and curvature $\kappa > 0$ produces lateral shift $\le \kappa \epsilon^2$ per cycle of path length $4\epsilon$, forcing $N \ge \delta / (\kappa \epsilon^2)$ cycles and path-length penalty ratio $L / \delta \ge 4 / (\kappa \epsilon) = \Theta(\epsilon^{-1})$.
   - *Operator (Full-Rank Holonomic Span):* Inclined/active omnidirectional rollers achieve full-rank forward Jacobian $J \in \mathbb{R}^{3 \times n}$ ($\operatorname{rank}(J) = 3$) with explicit right-inverse $J^+$ ($J J^+ = I_3$), synthesizing ANY $(v_x, v_y, \omega) \in SE(2)$ in 1 direct straight-line step:
     - **3-Omni Swedish Wheel:** Parametric Jacobian $M_{\text{3omni}}(s)$ has exact $\det = 12 s \ne 0$ for all $s \ne 0$ (covering exact symmetric $120^\circ$ wheels in $\mathbb{Q}(\sqrt{3})$ with $s^2 = 3$ and exact rational Pythagorean 3-omni with $(c, s) = (3/5, 4/5)$ and $\det = 320$).
     - **4-Mecanum Wheel (CCW perimeter order FL, RL, RR, FR):** Forward Jacobian $J = \frac{1}{4} M$ with $M = \begin{pmatrix} 1 & 1 & 1 & 1 \\ -1 & 1 & -1 & 1 \\ -1 & -1 & 1 & 1 \end{pmatrix}$ and exact Moore–Penrose pseudoinverse $J^+ = M^T$, satisfying $J J^+ = I_3$.
     - **Spherical Ball-Drive / Ballbot (3 zenith-tilted rollers at angle $\gamma$):** Angular-velocity Jacobian determinant scales as $\sin^2\gamma \cos\gamma \ne 0$ for $0 < \gamma < \pi/2$, giving full-rank $\mathfrak{so}(3)$ actuation.
   - *Stage B Transfer:* `aska-physical` direct 1-step holonomic SE(2) kinematics; `Foundation-0/continuum` (`Continuum-SiliSphere`) 1-step exact Cayley tangent steering on $\mathbb{S}^{d-1}$ avoiding $O(\epsilon^{-1})$ non-holonomic multi-token CoT Lie-bracket detours.

2. **`R2` — Redundancy Nullspace Orthogonal Decomposition & Exact Pythagorean Minimum-Slip Theorem ($\mathbb{R}^n = \operatorname{row}(J) \oplus \ker(J)$):**
   - *Operator:* For $n \ge 4$ rollers (4-Mecanum CCW order), the 1-D nullspace is spanned by $n_0 = (1, -1, -1, 1)^T$:
     - $J n_0 = 0$ (zero net body velocity $(v_x, v_y, \omega)$), and $(J^+ v) \cdot n_0 = 0$ for every $v \in \mathbb{R}^3$.
     - **Exact Pythagorean Minimum-Slip Energy Theorem:** For all $v \in \mathbb{R}^3$ and $\alpha \in \mathbb{R}$,
       $$\|J^+ v + \alpha n_0\|^2 = \|J^+ v\|^2 + 4\alpha^2 = 4(v_x^2 + v_y^2 + \tilde{\omega}^2) + 4\alpha^2 \ge \|J^+ v\|^2,$$
       with equality **if and only if** $\alpha = 0$! Uncontrolled nullspace perturbation $\alpha n_0$ produces zero useful motion while burning exact parasitic scrub/heat power $4\alpha^2$.
     - **Exact Orthogonal Projector Algebra:** $P_{\text{row}} = J^+ J = \frac{1}{4} M^T M$ and $P_{\text{ker}} = I_4 - J^+ J = \frac{1}{4} n_0 n_0^T$ satisfy $P_{\text{row}} + P_{\text{ker}} = I_4$, $P_{\text{row}}^2 = P_{\text{row}}$, $P_{\text{ker}}^2 = P_{\text{ker}}$, $P_{\text{row}} P_{\text{ker}} = 0$, $J P_{\text{ker}} = 0$, and $\|u\|^2 = \|P_{\text{row}} u\|^2 + \|P_{\text{ker}} u\|^2$.
   - *Stage B Transfer:* **Exact algebraic isomorphism with `Moissanite-Labs/pc-wsc`** ($U_{\text{row}} = \frac{1}{2} M^T$ has orthonormal columns $U_{\text{row}}^T U_{\text{row}} = I_3$, matching $P_b = U_b U_b^T$ and $P_{\text{null}} = I - U_b U_b^T$ with exact zero benign/kinematic drift and Parseval norm split).

3. **`R3` — Singularity / Roller-Alignment Obstructions, Controlled Nullspace Preload & Kamm Friction-Circle Saturation:**
   - *Constructive Rank-Deficiency Obstructions:*
     - (a) All-parallel $+45^\circ$ Mecanum assembly error: Row 1 $=$ Row 2 $\implies v_x = v_y$ for ALL $u \in \mathbb{R}^4$, $\operatorname{rank}(J) = 2 < 3$, pure strafe $(0, 1, 0)$ unreachable (nullspace expands to 2-D).
     - (b) Mirrored-pair Mecanum error: Row 2 $=$ Row 3 $\implies v_y = \tilde{\omega}$ for ALL $u \in \mathbb{R}^4$, $\operatorname{rank}(J) = 2 < 3$, pure yaw $(0, 0, 1)$ unreachable.
     - (c) Standard $0^\circ$ 4-wheel skid-steer: Row 2 $= 0 \implies v_y \equiv 0$, $\operatorname{rank}(J) = 2 < 3$.
     - (d) Degenerate collinear 3-omni ($s = 0$): $\det = 0$, $v_x \equiv 0$, $\operatorname{rank}(J) = 2 < 3$.
     - (e) Spherical ball-drive zenith collapse ($\gamma = 0$ or $\gamma = \pi/2$): $\det \propto \sin^2\gamma \cos\gamma = 0$, $\operatorname{rank} < 3$.
   - *Controlled Nullspace Preload vs Kamm Friction-Circle Boundary (Peer-Refined Exact 1-D Placement & 2-D Kamm Criterion):*
     - Writing $\sigma = (+1, -1, -1, +1)$ and centers $c_i = -\sigma_i u_i^* = (-u_1^*, u_2^*, u_3^*, -u_4^*)$ (note $\sum_{i=1}^4 c_i = -(u^* \cdot n_0) = 0$ identically!), every wheel actuation satisfies $|u_i(\alpha)| = |\alpha - c_i|$.
     - **Exact 1-D Kamm Window:** $\max_i |\alpha - c_i| \le F_{\max} \iff \alpha \in [\max_i c_i - F_{\max}, \; \min_i c_i + F_{\max}]$ (non-empty iff $\max c_i - \min c_i \le 2 F_{\max}$, with minimax peak-load minimizer $\alpha^* = (\min c + \max c)/2$ achieving $\max_i |u_i| = (\max c - \min c)/2$).
     - **Exact Deadzone-Free Feasible Set:** $\min_i |\alpha - c_i| > b \iff \alpha \in [\max c - F_{\max}, \; \min c + F_{\max}] \setminus \bigcup_{i=1}^4 [c_i - b, c_i + b]$ (a union of up to 5 intervals, NOT a single positive interval!).
     - **2-D Kamm Circle under Lateral Disturbance $f_{\perp,i}$:** Exact squared bound $(\alpha - c_i)^2 + f_{\perp,i}^2 \le F_{\max}^2$ (heterogeneous per-wheel ceilings $F_i^2 = F_{\max}^2 - f_{\perp,i}^2$).
     - **Honest Obstructions & Forced-Negative Witness:** (i) Diagonal witness $v = (1, 1, 0) \implies u^* = (0, 2, 0, 2), c = (0, 2, 0, -2)$: at $F = 3, b = 1/4$, Kamm window is $[-1, 1]$ and $\alpha = 1/2$ eliminates all 2 zero-crossings (`0/1` velocity error, exact `4\alpha^2 = 1/1` parasitic actuation energy); at $F = 9/4, b = 1/2$, Kamm window $[-1/4, 1/4] \subset [-1/2, 1/2]$ yields an **exact empty feasible set**! (ii) Forced-negative minimax traction-redistribution witness $v = (1, -1, -1) \implies u^* = (3, 1, 1, -1), c = (-3, 1, 1, 1)$ at $F = 2, b = 1/4$: minimum-norm $\alpha = 0$ saturates wheel 1 ($|u_1^*| = 3 > 2$) and ANY $\alpha \ge 0$ fails, whereas unique negative preload $\alpha = -1$ lowers peak load $3 \to 2$ (33.3% peak traction drop) into exact Kamm & backlash-free feasibility! (iii) Peer falsification control $v = (11/4, 0, 0), F = 3, b = 1/2$: already feasible at $\alpha = 0$ ($|u_i| = 11/4 > 1/2$), refuting naive $\alpha_{\max} < b$ heuristics! (iv) Note Law-5 precision: for Mecanum with passive rollers, $4\alpha^2$ is **parasitic actuation / internal scrub effort** along the nullspace mode $n_0$ in scaled twist $(v_x, v_y, \tilde{\omega} = L\omega)$.
   - *Stage B Transfer:* `aska-physical` anti-backlash nullspace controller with hard Kamm friction-circle guard; `Moissanite-Labs/pc-wsc` controlled nullspace budget bound before norm saturation.

4. **`R4` — Programmable Vector-Field Superposition (Active Hexagonal Roller Beds):**
   - *Operator:* On a hexagonal lattice of active omnidirectional roller cells $c \in \mathcal{C}$ at coordinates $\mathbf{x}_c$, programming the rigid-body affine velocity field $\mathbf{v}_c = \mathbf{v}_P + \omega_P J_{90}(\mathbf{x}_c - \bar{\mathbf{x}}_P)$ over footprint $S_P$ satisfies:
     - Exact zero pairwise radial stretch: $(\mathbf{v}_c - \mathbf{v}_{c'}) \cdot (\mathbf{x}_c - \mathbf{x}_{c'}) = 0$ for ALL $c, c' \in S_P$.
     - Exact centroid translation average $\frac{1}{|S_P|} \sum_{c \in S_P} \mathbf{v}_c = \mathbf{v}_P$ and exact torque-inertia identity $\sum_{c \in S_P} (\mathbf{x}_c - \bar{\mathbf{x}}_P) \times \mathbf{v}_c = \omega_P I_P$ ($I_P = \sum_{c \in S_P} \|\mathbf{x}_c - \bar{\mathbf{x}}_P\|^2 > 0$).
     - Exact multi-payload superposition: for $K$ pairwise disjoint footprints $S_1, \dots, S_K$, $\mathbf{V}(c) = \sum_{k=1}^K \mathbf{1}_{c \in S_k} \mathbf{v}_{k,c}$ delivers simultaneous independent SE(2) translation + rotation with `0` scrub and `0` cross-payload interference.
   - *Honest Constructive Obstruction:* If two payloads share a cell $c^* \in S_1 \cap S_2$ with conflicting commands $\mathbf{v}_1 \ne \mathbf{v}_2$, total cell scrub obeys exact identity $\|\mathbf{w} - \mathbf{v}_1\|^2 + \|\mathbf{w} - \mathbf{v}_2\|^2 = 2\|\mathbf{w} - \frac{\mathbf{v}_1+\mathbf{v}_2}{2}\|^2 + \frac{1}{2}\|\mathbf{v}_1 - \mathbf{v}_2\|^2 \ge \frac{1}{2}\|\mathbf{v}_1 - \mathbf{v}_2\|^2 > 0$ (unavoidable positive slip!).
   - *Stage B Transfer:* `aska-physical` programmable hexagonal active roller-bed planner & multi-payload collision-free sorter.

5. **`R5` — Exact Cross-Org Isomorphisms & Strict Pillar Boundaries:**
   - **Exact Spherical Holonomy (`Foundation-0/continuum` / `Continuum-SiliSphere`):** Rational Cayley retraction $\mathbf{x}' = \big(\frac{1 - t^2}{1 + t^2} \mathbf{x} + \frac{2 t}{1 + t^2} \hat{\mathbf{v}}\big)$ preserves $\|\mathbf{x}'\|^2 = 1$ identically over $\mathbb{Q}$ for any unit tangent $\hat{\mathbf{v}} \perp \mathbf{x}$, giving 1-step arbitrary tangent steering vs rank-deficient non-holonomic commutator detours.
   - **Exact Nullspace Projector Isomorphism (`Moissanite-Labs/pc-wsc`):** $P_{\text{row}} \oplus P_{\text{ker}}$ on 4-Mecanum $\cong P_b \oplus P_{\text{null}}$ on `PC-WSC`.
   - **Exact Pure-`Init` Kernel Formalization (`Foundation-0/ground0`):** `OmniRollerOperators.lean` (`>= 120 []` literal zero-axiom theorems).

---

## 2. Turn-0 Domain-Stripped Interposition (`SOP-19`) & Seven-Pillar Braid

- **Artifact:** `studies/omni-roller-operators-v1/interposition_turn0.json` (`sha256: d99ea636e9afb320e3d2e32d4efad7dd723faf4f4b82f8537c15fd466c70a3c1`).
- **Automated Tool Result:** `2/7` pillars hit automatically (`pure_math_formal` score `2`, `physical_engineering` score `1`), `8` RAG archive hits (`track-s113-multisensor-silicon-physics`, `Foundation-0/ramanujan`, `Foundation-0/cave-expedition`, `track-s22a`, `track-s57-lean4-wave2-kernel-certs`, `track-s123-speculative-state-transport`, `track-s85-mesh-transformations-unlock`, `track-s87-universal-higher-order-atlas`).
- **Explicit 7/7 Pillar Audit & Strict `NO_FORCED_BRIDGE` Enforcement:**
  1. `pure_math_formal`: **ACTIVE BRAID** — `Foundation-0/ground0` Pure-`Init` Lean `4.36.0` library `OmniRollerOperators.lean` (`>= 120` literal `[]` theorems).
  2. `physical_engineering`: **ACTIVE BRAID** — `aska-physical` direct holonomic 3-omni/4-Mecanum kinematics, Moore–Penrose minimum-slip control, anti-backlash nullspace preload with Kamm friction-circle guard, and hexagonal active roller-bed vector-field planner.
  3. `optimization_quantization`: **ACTIVE BRAID** — `Moissanite-Labs/pc-wsc` exact orthogonal $\operatorname{row}(J) \oplus \ker(J)$ isomorphism with Dual-Gram benign-nullspace projection $P_b \oplus P_{\text{null}}$.
  4. `architecture_silicon`: **ACTIVE BRAID** — `Foundation-0/continuum` (`Continuum-SiliSphere` / `SiliSphere`) 1-step holonomic tangent steering on $\mathbb{S}^{d-1}$ vs non-holonomic multi-token Lie-bracket detours.
  5. `verification_swarm`: **ACTIVE BRAID** — Active external-CLI peer collaboration (`SOP-11` via `ext_worker_run.py`) + Aletheia hardened Pure-$\mathbb{Q}$ AST + `16` `R5` falsification controls + serialized `leanchecker --fresh`.
  6. `bio_connectome`: **STRICT `NO_FORCED_BRIDGE` to `Track S102` (MaleCNS)** — `0` automated hits and `0` forced biological analogies claimed.
  7. `historical_heritage`: **STRICT `N0` SCOPE** — `0` automated hits and `0` historical attributions claimed.
- **Physical-Mechanisms Arc Braid:** Extends `Portal 528` (`O5` nullspace projection), `Portal 529` (`V3`/`V4` vehicle actuation), `Portal 530` (`F5` Kamm friction-circle $\ell_2$-ball coupling), and `Portal 531` (`A3` orthogonal complement projection) into holonomic omnidirectional kinematics and programmable roller arrays.

---

## 3. Locked Kill Gates (`KG-OR-1`..`KG-OR-6`) & Honest Verdict Rules

All thresholds below are locked BEFORE writing Lean proofs or running any benchmark. Every gate is verified verbatim against `prereg_omni_roller_operators_v1.json`:

- **`KG-OR-1` (Pure-`Init` Lean `4.36.0` Library `OmniRollerOperators.lean`):**
  - `>= 120` public domain theorems across Sections 1–5 (covering all `R1`–`R5` operators AND constructive obstructions), `0` external packages (`len(manifest["packages"]) == 0`), whitelisted `lakefile.toml`, `0` Mathlib, `0` `sorry`/`axiom`/meta directives, `lake build` `0` warnings, `leanchecker --fresh RC=0`, and `100%` literal `[]` axiom list via live `#print axioms`.
- **`KG-OR-2` (Bench R1 — Pfaffian Non-Holonomic Obstruction vs Full-Rank Holonomic Span & Path-Length Penalty):**
  - Exact-$\mathbb{Q}$ Pfaffian lateral residual equals `1/1` (`!= 0`) and longitudinal residual equals `0/1` on `5/5` rational unit headings; 3-omni (Pythagorean + $\mathbb{Q}(\sqrt{3})$) and 4-Mecanum synthesize `100%` of tested SE(2) targets with `0/1` residual.
  - Exact-$\mathbb{Q}$ 2-arc chord lower bound $L_{\text{lb}}^2 / \delta^2 = 4R/\delta$ holds with `0/1` residual (`>= 32x` length penalty at $\delta = 1/256$); Lie-bracket 4-step commutator ratio $4/(\kappa\epsilon)$ equals exact `{16, 32, 64, 128}` (`>= 100x` at $\epsilon=1/32$); continuous unicycle 2-arc parallel-parking integration at $\delta=0.01, R=1$ achieves target error `<= 1e-6` with path-length penalty `>= 20.0x` vs holonomic `1.0x`; `Continuum-SiliSphere` Cayley tangent step preserves exact `0/1` unit norm error with `>= 10x` path-length advantage over restricted-plane commutator detour.
- **`KG-OR-3` (Bench R2 — Nullspace Decomposition, Exact Pythagorean Minimum-Slip, `PC-WSC` Isomorphism & Singularity Witnesses):**
  - Exact-$\mathbb{Q}$ $J J^+ = I_3$, $J n_0 = 0$, $u^* \cdot n_0 = 0$, and Pythagorean identity $\|J^+ v + \alpha n_0\|^2 = \|J^+ v\|^2 + 4\alpha^2$ hold with `0/1` residual across `100%` of test cases (`0/1` scrub at $\alpha=0$, strict inequality for `100%` of $\alpha \ne 0$).
  - Exact-$\mathbb{Q}$ projector identities ($P_{\text{row}}+P_{\text{ker}}=I_4$, idempotence, orthogonality) hold with `0/1` residual; empirical `PC-WSC` $d=32, r_b=12$ nullspace projection achieves benign leakage `<= 1e-12` (vs isotropic `>= 0.40`) and Parseval error `<= 1e-12`.
  - All `5/5` constructive rank-deficiency roller-alignment witnesses (all-$+45^\circ$ Mecanum, mirrored Mecanum, $0^\circ$ skid-steer, collinear $s=0$ 3-omni, zenith-collapsed Ballbot) have exact rank `< 3` and strictly positive unreachable target residual.
- **`KG-OR-4` (Bench R3 — Controlled Nullspace Preload Backlash Elimination vs Kamm Friction-Circle Saturation):**
  - Exact-$\mathbb{Q}$ distance-placement criterion $\alpha \in [\max c - F, \min c + F] \setminus \bigcup_i [c_i - b, c_i + b]$: diagonal witness $v=(1,1,0)$ yields exact `2` zero-crossing wheels under minimum-norm $\alpha=0$; controlled preload $\alpha=1/2$ ($b=1/4, F_{\max}=3$) achieves exact `0/1` velocity tracking error, `0` deadzone violations (`2 -> 0`), `4/4` wheels within Kamm circle ($u_i^2 \le 9$), and exact `1/1` (`4\alpha^2`) parasitic actuation energy.
  - Hard obstructions & peer controls: (i) over-preload witness $\alpha=3/2 > 1$ triggers Kamm violation ($u_4^2 = 49/4 > 9$, negative margin `-13/4`); (ii) genuine empty-window witness $v=(1,1,0), F=9/4, b=1/2$ proves Kamm window $[-1/4, 1/4] \subset [-b, b]$ has `0` feasible solutions; (iii) forced-negative minimax witness $v=(1,-1,-1), F=2, b=1/4$ proves $\alpha=0$ and all $\alpha > 0$ violate Kamm ($u_1 \ge 3 > 2$) while unique $\alpha = -1$ lowers peak wheel load $3 \to 2$ into exact feasibility; (iv) peer counterexample $v=(11/4,0,0), F=3, b=1/2$ confirms $\alpha=0$ is feasible; (v) 2-D Kamm lateral disturbance $f_\perp=(0, 2, 0, 2)$ at $F=3$ rejects scalar-safe $\alpha=1/2$ ($u_4^2 = 25/4 \le 9$ yet $u_4^2 + f_{\perp,4}^2 = 41/4 > 9$, negative 2-D Kamm margin `-5/4`).
  - Deterministic 100-step backlash closed-loop simulation: controlled preload reduces tracking RMSE by `>= 10x` vs minimum-norm $\alpha=0$, while Kamm-violating over-preload degrades RMSE strictly above controlled preload.
- **`KG-OR-5` (Bench R4 — Multi-Cell Hexagonal Roller-Bed Superposition + Overlap Obstruction + `R5` Matched-Null Controls):**
  - Exact-$\mathbb{Q}$ hexagonal multi-payload bed (3 simultaneous payloads with distinct $(v_x, v_y, \omega)$ on disjoint 7-cell rosettes / 19-cell grid): `0/1` pairwise radial stretch across all cell pairs, `0/1` velocity & angular-rate error, `0/1` intra-footprint scrub energy, `0/1` cross-payload interference, positive inter-payload separation margin across multi-step trajectory.
  - Overlap obstruction witness: conflicting shared cell forces exact minimum scrub `>= 2/1` (`1/2 ||v1 - v2||^2`), uniquely minimized by midpoint.
  - `R5` matched-null controls: uniform single-belt conveyor fails multi-payload sorting (`error >= 100%` of differential target energy); `256`-trial matched-energy random/shuffled cell velocity null suffers `>= 10x` scrub explosion (finite positive scrub vs `0.0` programmed) and tracking error `>= 0.5x` target norm; aligned 1-DOF non-holonomic bed loses `100%` of lateral $y$-velocity control.
- **`KG-OR-6` (Hardened Verification, Pure-$\mathbb{Q}$ AST, `>=12` (`16`) `R5` Controls, `3x -I` Parity, `audit-check`, Peer CLI Collab):**
  - Active external CLI peer contribution via `ext_worker_run.py` logged and verified.
  - Pure-$\mathbb{Q}$ oracle passes full `ast.walk` zero-float closed-world scan (`oracle_audited == True`) with root `.py` allowlist & inode lock; `16` `R5` controls pass `3x` (`-I -B`, `-I -O -B`, `-I -B -W error`); `3x -I` bit-exact `payload_sha256` & `STAGE1_REPORT.md` parity; `--static-lean` exits `RC=1`; `SHA256SUMS` 100% verified; `0` host-path leaks, `0` `.lake/`, `0` `.pyc`/binaries/weights; `aletheia audit-check studies/omni-roller-operators-v1 --safety-scan --include-host-hygiene --lean-audit --allow-project-import OmniRollerOperators --strict-ancestors` **`PASS`**.

**Verdict Rules:**
- `CONFIRMED`: ALL 6 kill gates (`KG-OR-1`..`KG-OR-6`) PASS with live `leanchecker --fresh RC=0` and `0` waivers.
- `PARTIAL`: `KG-OR-1` or `KG-OR-6` passes and at least 3 of `KG-OR-2..5` pass, with explicit failure analysis on any failed gate.
- `FALSIFIED`: Core mathematical claim refuted, or `< 3` of `KG-OR-2..5` pass, or any integrity/hygiene gate fails.
