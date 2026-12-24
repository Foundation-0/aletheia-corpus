# Brand-New Public Repository Task: `aska-physical/robotics-inverse-kinematics-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7l-robotics-inverse-kinematics-certs`
(target GitHub repo: `aska-physical/robotics-inverse-kinematics-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Robotics Manipulator Forward/Inverse Kinematics, Exact Rational $SE(3)$ Chains, Static Wrench–Torque Duality, Yoshikawa Manipulability & Gimbal-Lock / Singularity Obstructions**:

1. **Exact-$\mathbb{Q}$ Rational $SO(3)/SE(3)$ Forward & Inverse Kinematics Certificates:**
   - Using exact Pythagorean/Cayley/unit-quaternion rational rotations $R(q) \in SO(3, \mathbb{Q})$ ($R^\top R = I, \det R = 1$ with zero residual over $\mathbb{Q}$!), certify exact **Denavit–Hartenberg (DH)** and **Product-of-Exponentials (PoE)** forward kinematics chains across 2R planar, 3R spatial, and 6R spherical-wrist manipulators.
   - Certify exact **Multi-Branch Analytical Inverse Kinematics** (elbow-up vs elbow-down, shoulder-left vs shoulder-right, wrist-flip branches) where every distinct joint solution maps back to the identical target pose $(R^*, p^*) \in SE(3, \mathbb{Q})$ with zero residual!
2. **Exact-$\mathbb{Q}$ Geometric Jacobian, Yoshikawa Manipulability & Static Wrench–Torque Duality Certificates:**
   - Certify exact rational manipulator Jacobians $J(q)$ (analytic & geometric), **Yoshikawa Squared Manipulability** $w^2(q) = \det(J J^\top) \in \mathbb{Q}_{\ge 0}$, and **Virtual-Work Static Wrench–Torque Duality** ($\tau = J^\top F$, verifying $F^\top (J \dot{q}) = (J^\top F)^\top \dot{q}$ identically over $\mathbb{Q}$!).
   - Certify exact **Redundant-Manipulator Nullspace Projector** $P_N = I - J^\top (J J^\top)^{-1} J$ over $\mathbb{Q}$ ($J P_N = 0, P_N^2 = P_N, P_N^\top = P_N$), proving self-motion joint velocities produce zero end-effector motion!
3. **Obstruction & Floating-Point Singularity Failure Contrasts:**
   - Construct explicit adversarial failure witnesses: (a) **Elbow / Workspace-Boundary Singularity** ($\det(J J^\top) = 0$ with explicit non-zero unreachable task-space force vector $u \in \ker(J^\top)$!), (b) **Euler ZYZ Wrist Gimbal-Lock Obstruction** (at $\theta_5 = 0$, analytical Euler Jacobian drops rank from `3` to `2` with explicit nullspace twist, contrasted with singularity-free unit-quaternion composition!), (c) **Out-of-Workspace Unreachable Target Obstruction** violating the link-length triangle inequality ($\|p\|^2 > (L_1 + L_2)^2$ or $\|p\|^2 < (L_1 - L_2)^2$), and (d) **`binary32`/`binary64` Near-Singular Pseudoinverse Torque Explosion** (ill-conditioned $J^+$ inflating joint torques by orders of magnitude vs exact damped least-squares / singularity margin certificate!).
4. **Bit-Exact C11/SIMD Fixed-Point Batched $SE(3)$ Kinematic-Chain & $J^\top F$ Torque Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int64` fixed-point batched 6-DOF $SE(3)$ rigid-transform composition and $J^\top F$ static joint-torque evaluator.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied trajectory lengths and batch sizes, with throughput/speedup benchmarks.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 native verifier/kernel compiled with strict flags (`-std=c11 -O3 -Wall -Wextra -Werror`) and sanitizer check.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses for every failure class above.
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, SE3/IK-branches/Yoshikawa/gimbal-lock/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7L_ROBOTICS_INVERSE_KINEMATICS_CERTS_DEC11.md`
