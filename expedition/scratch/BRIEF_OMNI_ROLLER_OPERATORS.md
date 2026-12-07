# Brief: `omni-roller-scout` (`EXP-OMNI-ROLLER-OPERATORS-V1` — Frontier Omnidirectional Roller & Holonomic Actuation Systems)

## Mission (PI Insight `SOP-12` — 2026-12-06, Admitted from Erlang Backpressure Queue)
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and execute **`EXP-OMNI-ROLLER-OPERATORS-V1`** (`$HOME/Projects/expedition/studies/omni-roller-operators-v1/`, `$0.00` spend, CPU-only exact-$\mathbb{Q}$ + Lean `4.36.0`, `<400 MiB` RAM, **ZERO large model weights**, **serialize `lake build`/`leanchecker` 1 proc at a time per Erlang K-06**!).

## Active External-CLI Peer Collaboration (`SOP-11` — Use Our Peers!)
Actively collaborate with **1 cost-quality external CLI peer** via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (e.g., `devin` free `swe-2-1-*` OR `qwen` `qwen4-max` OR `commandcode` `thinkingmachines/inkling-2-mini`, keeping `H4` intact and max 1 subprocess at a time!) to co-design/stress-test the hardest Jacobian nullspace / holonomic theorems and benchmarks (record the peer contribution cleanly in your receipt!).

## Phase 1: Domain-Stripped Extraction & Interposition (`SOP-12`, `SOP-19`, `SOP-22b`)
Strip mechanical labels (`Stage A -> Stage B`, ZERO metaphor) for frontier omnidirectional roller systems (Liddiard omnidirectional tires, spherical ball-drives / Ballbot, active-caster / Mecanum / 3-omni Swedish wheels, and `Celluveyor`-style hexagonal active omnidirectional roller beds for frontier robotics & aerospace cargo):
1. **(R1) Non-Holonomic Pfaffian Wall vs Full-Rank Holonomic Velocity Span:** Standard wheel enforces $[-\sin\theta, \cos\theta]\cdot \dot{x} = 0$ (requiring $O(\epsilon^{-1})$ Lie-bracket parallel-parking commutators), whereas inclined/active omnidirectional rollers achieve full-rank Jacobian $J \in \mathbb{R}^{3\times n}$ ($\operatorname{rank}(J) = 3$) -> direct 1-step arbitrary $(v_x, v_y, \omega) \in SE(2)$ synthesis.
2. **(R2) Redundancy Nullspace & Exact Pythagorean Minimum-Slip Theorem ($\mathbb{R}^n = \operatorname{row}(J) \oplus \ker(J)$):** For $n \ge 4$ rollers (4-Mecanum, 4-omni, or $N$-cell active roller bed), $u_{\text{null}} \in \ker(J)$ produces zero net velocity ($J u_{\text{null}} = 0$): uncontrolled nullspace causes parasitic tire scrub/heat waste $\|u_{\text{null}}\|^2$, uniquely minimized to `0` by Moore–Penrose $u^* = J^+ v$ via $\|J^+ v + u_{\text{null}}\|^2 = \|J^+ v\|^2 + \|u_{\text{null}}\|^2$, while controlled nullspace preload eliminates backlash / maintains Kamm friction-circle contact!
3. **(R3) Singularity & Roller-Alignment Obstruction:** Constructive witness proving that aligned/degenerate roller angles collapse $\operatorname{rank}(J) < 3$ (losing holonomy!).
4. **(R4) Programmable Vector-Field Superposition (Active Hexagonal Roller Beds):** Multi-cell active rollers compose piecewise-smooth 2D velocity/force fields for simultaneous collision-free translation + rotation of multiple payloads.
5. **(R5) Exact Cross-Org Isomorphisms:** Direct holonomic kinematics & active roller-bed controller for **`aska-physical`**, 1-step holonomic tangent steering on $\mathbb{S}^{d-1}$ vs non-holonomic multi-token CoT detours for **`Continuum-SiliSphere`**, and exact $\operatorname{row}(J) \oplus \ker(J)$ isomorphism with **`Moissanite-Labs/pc-wsc`**!

Run `portal_ingest_interpose.py` (`SOP-19`) across all 7 pillars, update `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md` (status `QUEUED_BACKPRESSURE -> EXECUTED`), and `verification/AUDIT_LOG.md`.

## Phase 2: Exact Pure-`Init` Lean `4.36.0` Library (`studies/omni-roller-operators-v1/lean/OmniRollerOperators.lean` -> Ready for `Foundation-0/ground0`)
Build `OmniRollerOperators.lean` (`lakefile.toml` whitelisted, `0` Mathlib, `0` axioms, literal `[]` on EVERY theorem — `>=120 []` theorems!):
- Non-holonomic Pfaffian zero-lateral-velocity obstruction witness;
- 3-omni & 4-Mecanum exact integer/rational Jacobian $J$ & explicit right-inverse $J^+$ ($J J^+ = I_3$, full rank `3` -> exact holonomic reachability for every $(v_x, v_y, \omega)$!);
- Exact 4-Mecanum 1-D nullspace basis $n_0 = (1, -1, -1, 1)$ ($J n_0 = 0$) & exact Pythagorean minimum-slip energy theorem ($\|J^+ v + \alpha n_0\|^2 = \|J^+ v\|^2 + 4\alpha^2 \ge \|J^+ v\|^2$ with equality iff $\alpha = 0$!);
- Constructive rank-deficient misaligned-roller singularity witness ($\operatorname{rank}(J) < 3$);
- Exact Kamm friction-circle slip-margin bound & multi-cell vector-field affine superposition!
- Verify: `lake build` (`0` warnings) + `$HOME/.local/bin/leanchecker --fresh` (`RC=0`, single proc!) + live `#print axioms` (`[]` literal).

## Phase 3: Falsifiable Exact-$\mathbb{Q}$ & Numerical Benchmarks (`studies/omni-roller-operators-v1/`)
- **Bench R1:** Non-holonomic unicycle/Ackermann parallel-parking path-length penalty vs holonomic 1-step omnidirectional trajectory.
- **Bench R2:** Exact Pythagorean verification of Moore–Penrose $u^* = J^+ v$ (`0.0` scrub waste) vs nullspace-corrupted actuation (`4\alpha^2` scrub penalty) + degenerate alignment failure witness.
- **Bench R3:** Controlled nullspace preload backlash elimination vs Kamm friction-circle saturation boundary.
- **Bench R4:** Multi-cell hexagonal active roller-bed programmable vector-field sorting (simultaneous multi-payload translation+rotation) + `R5` matched-null falsification controls!
- Focus on real quality (zero meta-sanitizer bloat): exact-$\mathbb{Q}$ oracle, `3x -I` bit-exact deterministic JSON, clean `unittest` (`-I -B`, `-I -O -B`, `-I -B -W error`, `>=10` `R5` controls), `SHA256SUMS`, `audit-check PASS`, `0` `.lake/`/`__pycache__`/host paths.

## Deliverable & Mandatory Final Turn (`SOP-17`)
- Include crisp `ORG_EXPORT_SPEC` targeting `Foundation-0/ground0`, `aska-physical`, `Foundation-0/continuum`, and `Moissanite-Labs/pc-wsc`.
- Write receipt `$HOME/Projects/expedition/scratch/OMNI_ROLLER_OPERATORS_V1_RECEIPT.md`.
- End FINAL turn with `post_message` (`<=8L`, `<=1,500 B`, `[done]`, peer CLI used, Lean count & `leanchecker` RC, R1–R4 results, receipt path + SHA-256) + `swarm_wait`.
