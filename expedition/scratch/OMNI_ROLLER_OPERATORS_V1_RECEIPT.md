# Receipt: `EXP-OMNI-ROLLER-OPERATORS-V1` (Portal `532` — Frontier Omnidirectional Roller & Holonomic Actuation Operators `R1`–`R5`)

- **Experiment ID / Portal:** `EXP-OMNI-ROLLER-OPERATORS-V1` | **Portal `532`** (extends the physical-mechanisms arc: `Portal 528` Horology `240[]` x `Portal 529` Vehicles `223[]` x `Portal 530` F1/Hypercars `243[]` x `Portal 531` Frontier Sea & Air `265[]` x `Portal 532` Omnidirectional Rollers `282[]` = `1,253` literal `[]` Pure-`Init` Lean `4.36.0` theorems)
- **Owner / Assignment:** `omni-roller-scout` (`#7145`, `2026-12-06`, admitted from Erlang Backpressure Queue)
- **SOP-11 External CLI Peer:** `qwen/qwen4-max` via `scripts/ext_worker_run.py --cli qwen --model qwen4-max --read-only` (`rc=0`, `223.7s`, homing=`CONVERGING`, `score=+0.82`, log `scratch/peer_omni_qwen4.log` `sha256:47a32067...`, extracted review `scratch/peer_omni_qwen4_rcpt.md` `sha256:a9452eda...`)
- **Verdict (`Law-1` / `Law-4: N0`):** **`CONFIRMED`** (`6/6` preregistered kill gates `KG-OR-1..6` PASS, `overall_pass=True`, `$0.00` cloud spend, `CPU_ONLY`, `<400 MiB` RAM, `0` legacy `Qwen2.5`/`SmolLM2`, `0` GPU re-check needed)
- **Workspace:** `$HOME/Projects/expedition/studies/omni-roller-operators-v1/`

---

## 1. Immutable Artifact Fingerprints & Audit Gates

| Artifact | SHA-256 | Notes |
| --- | --- | --- |
| `PREREGISTRATION.md` | `3115a7452b3efa63b953746bbb92a7ee5475b38f98a45a6158351b5294852e0c` | Pre-execution v1.1 lock (with `qwen4-max` R3 refinement) |
| `prereg_omni_roller_operators_v1.json` | `e8f1250c0367507ff5fc6c19eab64491c4d8e0e4f1ea1f711688e2ae31e5e122` | Pre-execution v1.1 lock, untouched |
| `interposition_turn0.json` | `d99ea636e9afb320e3d2e32d4efad7dd723faf4f4b82f8537c15fd466c70a3c1` | `SOP-19` Turn-0 (`2/7` auto hits, `7/7` manual audit, `NO_FORCED_BRIDGE` S102) |
| `lean/OmniRollerOperators.lean` | `67e25af744a2040f18269f651332384f90ad4ec08882220a05098c33a5f739d5` | `282/282` literal `[]` axioms (`157` R1-R5 domain + `125` core), `packages=[]` |
| `lean/VerifyAxioms.lean` | `27d681e047b6139f99ad6a1cbc8fdd632c46712c4e3db4394c22616bea8cfb81` | Live `#print axioms` covering all `282` public theorems |
| `omni_roller_oracle.py` | `6ed0b4589ade94d3e0635a586cbe96a1208385ff7bcb790fca990decfc8d6e53` | Pure-$\mathbb{Q}$ zero-float closed-world AST `oracle_audited=True` |
| `omni_roller_benchmarks.py` | `307d9ffcd8e4c8460f95c5e95e4dd6eb9a35f2074b8dc48822922b6080bdb5c0` | Deterministic stdlib R1-R4 + R5 matched-null harness |
| `verify_omni_roller_operators.py` | `98e542c320c6c8a8c1f62efecf63e3f383ef5df7ff35f3381bca35149b0c88a2` | Hardened verifier (`--write`, `--check`, fail-closed `--static-lean`) |
| `test_omni_roller_operators.py` | `7dae1d7b6f407a89133bb167135292edc8ddbb01f75c2b05c3af92ee30d310d5` | `16/16` R5 negative/adversarial controls (`3x` isolated modes) |
| `STAGE1_VERDICT.json` | `3d78ecaccc26a6a68460383b108e8a329673675e367168bfb2bc3f238309486d` | `payload_sha256: e06ae619eb43a1ee34835261d5252dad97419cd6cb4e14d3d54c09c4aec182cb` |
| `STAGE1_REPORT.md` | `02af9ceef216c0f6ac31f328b4ed4b0fd23296a03111b943c0a4fe0301cd04c8` | Exact `render_stage1_report(rederived)` parity |
| `SHA256SUMS` | `a35e65c792c8628d8fe014189bab642a78f7054203841154bbfc152e87b99d8e` | `14/14 OK` |

- **Lean `4.36.0` Live Kernel Verification (`KG-OR-1` PASS, Serialized 1 Proc per Erlang K-06):** Isolated temp `lake build` (`RC=0`, **`0` warnings**, `0 .lake/` in source repo), live `#print axioms` **`282/282` literal `[]`** (`157` R1–R5 domain + `125` core; `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `axiom`), `leanchecker --fresh OmniRollerOperators` **`RC=0`** (`stdout=''`, `stderr=''`).
- **Exact-$\mathbb{Q}$ AST, `3x -I` Parity, `16` `R5` Controls, & `audit-check` (`KG-OR-6` PASS):**
  - `omni_roller_oracle.py` passes full `ast.walk` closed-world zero-float scan (`oracle_audited=True`, root `.py` allowlist & inode lock).
  - `test_omni_roller_operators.py`: `16/16` `R5` negative/adversarial controls PASS `3x` (`-I -B`, `-I -O -B`, `-I -B -W error`, `~0.42s/run`).
  - `verify_omni_roller_operators.py --static-lean --json`: fail-closed `RC=1` bit-exact `3x -I` (`8bfcca0646cecda2c7f7633f701fdc0a77ba52ffd5d7df0878f87b640f3c3faa`).
  - `verify_omni_roller_operators.py --check --json`: live `RC=0` serialized `3x -I` bit-exact (`stdout_sha256: 3d78ecaccc26a6a68460383b108e8a329673675e367168bfb2bc3f238309486d`, `payload_sha256: e06ae619eb43a1ee34835261d5252dad97419cd6cb4e14d3d54c09c4aec182cb`).
  - `aletheia audit-check studies/omni-roller-operators-v1 --safety-scan --include-host-hygiene --lean-audit --allow-project-import OmniRollerOperators --strict-ancestors`: **`PASS`** (`15` files, `0` leaks, `0` CRLF, `0` `pycache`, `0` bare asserts, `0` unseeded RNG, `0` Lean findings/notices, `0` ancestor permission findings, `0` safety findings).

---

## 2. Active `SOP-11` External-CLI Peer Collaboration (`qwen/qwen4-max`)

Before writing any Lean proof or benchmark code, `qwen/qwen4-max` audited all R1–R5 algebraic constructions via `ext_worker_run.py --cli qwen --model qwen4-max --read-only` (`223.7s`, `score=+0.82`) and surfaced five concrete upgrades that were jointly verified (including catching a sign typo in the peer's own `c_4` center sign) and integrated into both `OmniRollerOperators.lean` and the R1–R5 benchmarks:
1. **R3 Preload Placement Refinement (Highest-Value Catch):** Replaced the flawed naive `alpha_max < b` emptiness heuristic with exact 1-D distance-placement interval subtraction `[\max c_i - F, \min c_i + F] \setminus \bigcup_i [c_i - b, c_i + b]` using $c_i = -\sigma_i u_i^*$ (discovering $\sum c_i = -(u^*\cdot n_0) = 0$ identically), adding the exact peer falsification counterexample $v=(11/4,0,0)$ (feasible at $\alpha=0$), the genuine empty-window witness $v=(1,1,0), F=9/4, b=1/2$, the **forced-negative minimax traction-redistribution witness** $v=(1,-1,-1), F=2$ (unique $\alpha=-1$ cuts peak wheel load `3 -> 2`), and the 2-D Kamm lateral disturbance witness $f_\perp=(0,2,0,2)$ (rejecting scalar-safe $\alpha=1/2$ with margin `-5/4`).
2. **Exact Integer Parseval & Constructive 1-D Helly Theorems:** Formalized `r2_mec_int_parseval` ($4\|u\|^2 = \|Mu\|^2 + (n_0\cdot u)^2$), `r3_kamm_helly_1d_4wheel_{necessity,sufficiency}`, `r4_hex_eisenstein_norm_mult` (correcting sign to $+r_1 r_2$ for $\zeta = e^{i\pi/3}$), and `r5_cayley_{3d,4d}_sphere_homogeneous` with literal `[]` axioms.
3. **Wrong-Null Sign Control:** Added $\tilde{n} = (1,1,-1,-1)$ (`r2_mec_wrong_null_control_yaw_drift`), proving $J \tilde{n} = (0,0,-1)$ (pure yaw drift, catching any wheel-order/sign bug).
4. **Hex-Bed Tangential Rigidity, Exact Cayley SE(2) Integration, & Stale-Centroid Leak:** Added the tangential identity $(\mathbf{v}_c-\mathbf{v}_{c'})\cdot J_{90}(\mathbf{x}_c-\mathbf{x}_{c'}) = \omega d^2$, 10-step exact rational Cayley SE(2) rotation (`0/1` pairwise distance drift vs Euler inflation), and the cell-handoff stale-centroid torque leak witness (`28/1`).
5. **Confound-Free R5 Matched-Null Controls:** Matched total kinetic energy (`0.0` mismatch), per-footprint mean velocity (`0.0` mismatch), AND per-cell speed multiset across 256 ring-permutation trials, plus Law-5 precision labeling $4\alpha^2$ as parasitic actuation effort in scaled twist $(v_x, v_y, \tilde{\omega}=L\omega)$.

---

## 3. Quantitative Results & Honest Constructive Obstructions (`R1`–`R4` + `R5`)

- **Bench R1 (`KG-OR-2` PASS — Pfaffian Non-Holonomic Wall vs Full-Rank Holonomic Span & Path Penalty):**
  - Exact-$\mathbb{Q}$ Pfaffian obstruction across `5/5` rational Pythagorean unit headings: orthogonal lateral residual `1/1` vs longitudinal `0/1` (`0/1` heading-frame Pythagoras residual).
  - Exact 1-step full-rank $SE(2)$ synthesis (`0/1` residual on all targets incl. pure strafe `(0,1,0)`): Pythagorean 3-omni (`det = 320`), exact $120^\circ$ 3-omni over $\mathbb{Q}(\sqrt{3})$ (exact translation isotropy energy $6(v_x^2+v_y^2)+12\tilde{\omega}^2$), and 4-Mecanum ($J J^+ = I_3$).
  - Path-length penalty vs holonomic `1.0x`: exact 2-arc chord law $L_{\text{lb}}^2/\delta^2 = 4R/\delta$ gives `{4/1, 8/1, 16/1, 32/1}` across $\delta \in \{1/4..1/256\}$; exact Lie-bracket 4-step commutator scaling $4/(\kappa\epsilon)$ gives `{16/1, 32/1, 64/1, 128/1}` across $\epsilon \in \{1/4..1/32\}$; RK4 unicycle ODE integration at $\delta=0.01, R=1$ achieves `20.0083x` (2-arc, $y$-err `2.60e-17`) and **`28.2902x`** (4-arc full parallel park returning to `(0, 0.01, 0)`, target err `2.01e-17`).
  - `Continuum-SiliSphere` $\mathbb{S}^2$ Cayley holonomy: exact `0/1` unit-norm error across `4/4` rational tangents, achieving **`21.3535x`** geodesic path advantage over restricted $(L_x, L_z)$ commutator steering (`norm_err = 0.0`).
- **Bench R2 (`KG-OR-3` PASS — Redundancy Nullspace, Pythagorean Minimum-Slip, `PC-WSC` Twin & Singularity Witnesses):**
  - Exact-$\mathbb{Q}$ 4-Mecanum `rank=3`, all 4 Moore–Penrose equations, $J n_0 = 0$, $u^* \cdot n_0 = 0$, exact Pythagorean law $\|J^+ v + \alpha n_0\|^2 = \|J^+ v\|^2 + 4\alpha^2$ (`0/1` residual, `0/1` parasitic effort at $\alpha=0$, strict optimality on `100%` of $\alpha \ne 0$), exact projector algebra $P_{\text{row}} \oplus P_{\text{ker}} = I_4$ & integer Parseval $4\|u\|^2 = \|Mu\|^2 + (n_0\cdot u)^2$.
  - Wrong-null control $\tilde{n}=(1,1,-1,-1)$ produces pure yaw drift `(0/1, 0/1, -1/1)`.
  - Empirical `PC-WSC` ($d=32, r_b=12$ orthonormal $U_b$, max orth err `2.22e-16`): projected benign leakage **`1.290e-16`** vs **`0.6034`** isotropic (`Parseval err = 0.0`).
  - All `5/5` constructive rank-deficient roller-alignment witnesses verified (`all_+45` Mecanum `rank=2`, `mirrored` Mecanum `rank=2`, `0-deg` skid-steer `rank=2`, `collinear s=0` 3-omni `rank=2`, `zenith-collapsed` Ballbot `rank=1`; all with strictly positive unreachable target residuals).
- **Bench R3 (`KG-OR-4` PASS — Controlled Nullspace Preload Backlash Elimination vs Kamm Friction-Circle Saturation):**
  - Exact-$\mathbb{Q}$ diagonal witness $v=(1,1,0), F=3, b=1/4$: minimum-norm $\alpha=0$ leaves `2` wheels at `0` inside deadzone; controlled preload $\alpha=1/2$ yields `0/1` velocity error, `2 -> 0` deadzone crossings, `4/4` Kamm-safe (`max u^2 = 25/4 <= 9`), exact `1/1` (`4\alpha^2`) effort.
  - Hard obstructions: over-preload $\alpha=3/2$ violates Kamm (`margin = -13/4`); empty feasible set at $F=9/4, b=1/2$ (`[]`); forced-negative minimax witness $v=(1,-1,-1), F=2$ proves unique $\alpha=-1$ cuts peak traction `3/1 -> 2/1` (`33.3%` peak reduction); peer counterexample $v=(11/4,0,0)$ confirms $\alpha=0$ feasibility; 2-D Kamm lateral disturbance $f_\perp=(0,2,0,2)$ rejects scalar-safe $\alpha=1/2$ (`margin = -5/4`).
  - Deterministic 100-step backlash+Kamm simulation: minimum-norm $\alpha=0$ suffers `160` deadzone hits & RMSE **`0.1162`**, controlled preload $\alpha=0.6$ achieves `0` deadzone hits / `0` Kamm clips / RMSE **`0.0000`** (`> 10^11x` drop), while over-preload $\alpha=1.5$ hits `100` Kamm clips & degrades RMSE to **`0.2165`**.
- **Bench R4 (`KG-OR-5` PASS — Multi-Cell Hexagonal Active Roller-Bed Vector-Field Superposition + `R5` Matched Nulls):**
  - Simultaneous 3-payload sorting across 21 disjoint active hex cells in $\mathbb{Q}(\sqrt{3})$: exact `0/1` pairwise radial stretch, exact tangential identity, `0/1` velocity & angular-rate error, exact rosette inertia `24/1`, `0/1` intra-footprint scrub, `0/1` cross-payload interference, exact `0/1` 10-step Cayley SE(2) radius drift (vs Euler inflation `(257/256)^10`), and collision-free minimum inter-payload separation **`10.6846 > 4.0`**.
  - Honest obstructions: cell-handoff stale-centroid offset leaks exact `28/1` spurious torque; shared-cell overlap forces exact minimum scrub `2/1` (`K=2` Apollonius) and `12/1` (`K=3` variance).
  - `R5` matched-null controls: uniform single-belt conveyor incurs `77.33` min squared error (`124.88` energy-matched); `256`-trial strictly matched-energy & matched-footprint-mean ring permutation (`0.0` energy & mean-vel mismatch) explodes scrub from `0.0 -> 24.27` and angular-rate error ratio to **`1.0403`**; aligned 1-DOF bed loses **`100%`** of lateral velocity (`41.0` sq error).

---

## 4. `ORG_EXPORT_SPEC` (Drop-In Multi-Org Ingestion Targets)

1. **`Foundation-0/ground0`** (`public`, PR-first): Drop-in Pure-`Init` Lean `4.36.0` package at `packages/omni-roller-operators-lean/` (`OmniRollerOperators.lean` + `VerifyAxioms.lean` + `lakefile.toml` + `lake-manifest.json` + `lean-toolchain`; **`282/282 []`** [`157` R1–R5 domain + `125` core], `0` Mathlib, `0` warnings, `leanchecker --fresh RC=0`) extending the physical-mechanisms bundle (`Portals 528–532` = `1,253` literal `[]` theorems).
2. **`aska-physical`** (`public`): Direct drop-in holonomic 3-omni ($\mathbb{Q}(\sqrt{3})$ & Pythagorean) and 4-Mecanum Moore–Penrose minimum-effort controller (`omni_roller_oracle.py`), peer-hardened exact 1-D placement / minimax negative-preload & 2-D Kamm friction-circle guard (cutting peak load `33.3%` on asymmetric twists and eliminating backlash deadzone RMSE `0.1162 -> 0.0`), and exact Cayley-SE(2) hexagonal active roller-bed multi-payload sorter with centroid-recomputation handoff guard.
3. **`Foundation-0/continuum`** (`Continuum-SiliSphere`, `public`): Exact denominator-clear Cayley spherical tangent retraction (`r5_cayley_{3d,4d}_sphere_homogeneous`, `0/1` norm drift) and spherical tangent projector Pythagoras (`r5_sphere_tangent_projector_pythagoras`) formally establishing 1-step holonomic steering on $\mathbb{S}^{d-1}$ (`21.35x` path advantage) over restricted-generator non-holonomic Lie-bracket detours.
4. **`Moissanite-Labs/pc-wsc`** (`private`, `[PRE-AUDIT / TEAM-OPEN]`): Exact algebraic isomorphism between 4-Mecanum $\operatorname{row}(J) \oplus \ker(J)$ ($U_{\text{row}} = \frac{1}{2} M^T$, orthonormal $U_{\text{row}}^T U_{\text{row}} = I_3$, `r2_mec_int_parseval` & `r5_pcwsc_dual_gram_4d_scaled_iso`) and `PC-WSC` Dual-Gram $P_b \oplus P_{\text{null}}$ (`1.29e-16` benign leakage, `0.0` Parseval err), plus controlled nullspace budget ceiling (`r3_kamm_helly_1d_4wheel`) and wrong-null sign regression guard (`r2_mec_wrong_null_control_yaw_drift`).
5. **Strict Boundaries:** `NO_FORCED_BRIDGE` to `Track S102` (MaleCNS); strict `N0` scope on `historical_heritage`.
