# Worker Brief: `nedo-caelis-braid-exec` — `EXP-NEDO-CAELIS-SO3-EQ-PRECOND` (`EV/cost = 34/1`)

## 0. Mission & Motivation
From Portal 533 (`NeDO`, `zhojyu/nedo @ d8584335350e`, `Apache-2.0`, report `$HOME/Projects/expedition/verification/reports/PORTAL_NEDO_ERIKSSON_DELTA_DEC06.md` & receipt `$HOME/Projects/expedition/scratch/NEDO_ERIKSSON_RECEIPT.md`):
- NeDO's shared-$r_k$ secant preconditioner delivers genuine `10^12x` secant invariance and `1.3424x` 1-hop spectral lift, BUT suffers a **`35.22%` `SO(3)` rotation-equivariance defect** (plus `1000x` `free_rms` coupling and dropped damping/pins in `joint_body.py:68`).
- Preliminary exact-oracle testing showed a **`Caelis` spherical/Cayley radial-equivariant lift rescues that `35.22%` `SO(3)` defect down to `~9e-17` (`15+` orders of magnitude!)**.

Your mission: Execute **`EXP-NEDO-CAELIS-SO3-EQ-PRECOND`** (`$0.00` spend, CPU-only + Pure-`Init` Lean `4.36.0`) to turn this braid (`NeDO` × `Caelis` × `DetReduce` × `funi-frame`) into a **verified, reproducible, PR-shipped operator module** across our physical/geometric org repos!

## 1. Strict Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and **`apros`** (`$HOME/.agents/skills/apros/SKILL.md`).
- **STRICT `H4` (0-Claude):** Zero Claude models/CLIs. Actively collaborate with non-Claude external CLI peers (`qwen/qwen4-max` or `devin` `swe-2-1` via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`) to steelman the equivariant elastodynamics / Krylov preconditioner proofs and Lean `4.36.0` formalization!
- **Host Safety (`K-06` Erlang `poolboy`):** Local `MemAvailable` is ~5.7 GiB — **NO heavy GPU / multi-GB PyTorch loads!** Keep all experiments pure lightweight NumPy/SciPy/exact-`Fraction` CPU (`<500 MiB` RAM) and serialize all `lake build` / `$HOME/.local/bin/leanchecker --fresh` calls through `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- ...`.
- **License & Hygiene (`SOP-11b` Build-in-Public PR-First):** `zhojyu/nedo` is `Apache-2.0` (clean attribution; NEVER copy upstream code verbatim without clean Apache-2.0 notice; write original clean-room implementations of the braided `Caelis-NeDO` equivariant preconditioner!). Zero secrets, zero host paths, zero `HOLD_PRIVATE_TOS` Meta raw files, `WEIGHTS=0`, ZERO 3rd-party PRs to `zhojyu/nedo` (that stays in `UPSTREAM_PR_QUEUE.md` pending PI sign-off!).

## 2. Exact Deliverables
1. **Read Portal 533 Findings (`<=120L` slices):** Inspect `$HOME/Projects/expedition/verification/reports/PORTAL_NEDO_ERIKSSON_DELTA_DEC06.md` and `scratch/portals_nedo_eriksson/oracle_verify.py` to anchor exact `C1–C6` catches and baselines.
2. **Design & Verify the `Caelis-NeDO` $SO(3)$-Equivariant Preconditioner (`studies/nedo-caelis-precond-v1/`):**
   - Implement clean-room `CaelisSO3Preconditioner` combining:
     - Shared-$r_k$ radial/secant scale invariance (exact homogeneity in step residual norm `||r_k||`),
     - Exact $SO(3)$-equivariant `Caelis` spherical-frame + 3-body Cayley triangle invariant gating (zero frame-orientation leakage across arbitrary `R in SO(3)`),
     - Explicit `free_rms` decoupling & physical damping/pin boundary-condition preservation (closing NeDO catches `C2`, `C4`, `C5`).
   - Run **matched-null & out-of-sample randomized multi-seed Krylov/PCG benchmarks** (comparing unpreconditioned CG, Jacobi, NeDO-style non-equivariant baseline, and `Caelis-NeDO` across random 3D rotations `R in SO(3)`, anisotropic stiffness ratios, damped/pinned elastodynamic meshes, and matched shuffled-topology nulls):
     - Verify kill gates:
       - **K1:** `SO(3)` equivariance defect drops from `~35%` (non-equivariant baseline) to **`<= 1e-12`** (`float64`) across `>= 100` random Haar `SO(3)` rotations.
       - **K2:** Iteration-count / condition-number reduction beats both unpreconditioned CG and rotated NeDO baseline (`>= 1.30x` 1-hop lift preserved uniformly across all `SO(3)` orientations, zero degradation under rotation!).
       - **K3:** Exact `0`-shared-code rational/SymPy verification (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s) of secant homogeneity + `SO(3)` equivariance + positive-definiteness of the symmetric preconditioner!
3. **Pure-`Init` Lean `4.36.0` Exact Theorems (`leanchecker --fresh RC=0`):**
   - Formalize exact algebraic `SO(3)` equivariance, radial secant homogeneity, symmetric positive-definiteness (`u^T M(R u) u = u^T M(u) u`), and 3-body Cayley triangle invariance in Pure-`Init` Lean `4.36.0` (`0` sorry, `0` axioms, `0` warnings, `lake build` + `leanchecker --fresh RC=0`).
4. **Build-in-Public Org PRs (`SOP-11b`/`14`, `apros` prose):**
   - Open a clean PR on **`aska-physical/optifab`** (stacked cleanly or off `main` per branch protection) contributing the verified `Caelis-NeDO` $SO(3)$-equivariant physical solver/preconditioner module + tests (with honest Law-4 scope & Apache-2.0 attribution to NeDO).
   - Also stage/ship the Pure-`Init` Lean `4.36.0` theorems cleanly for **`Foundation-0/ground0`** (check whether stacking on `#16` is clean; if clean, open `ground0` PR with `leanchecker --fresh RC=0` + `apros` prose!).
   - Update `cartography/EXPERIMENTATION_QUEUE.md` & `verification/AUDIT_LOG.md` (`aletheia audit-check PASS`).

## 3. Completion Protocol (`SOP-17`)
- Write receipt to `$HOME/Projects/expedition/scratch/NEDO_CAELIS_BRAID_RECEIPT.md`.
- Post **`<= 8` line / `<= 1,500 B`** `[done]` message on the swarm board with receipt path + SHA-256 + K1/K2/K3 metrics + Lean count + PR URL(s), then immediately call `swarm_wait` (0 `tool_calls=[]`).
