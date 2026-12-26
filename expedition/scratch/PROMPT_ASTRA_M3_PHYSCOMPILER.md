# GPT 6.3 ASTRA (`ultra`) — MOONSHOT 3: Autonomous `Data -> Symmetry -> Lean 4.36.0 Theorem -> Verified C11 Controller` Physical-Law Compiler (`Verge-Phys`)

You are **GPT 6.3 Astra (`ultra` effort)** — bleeding-edge frontier intelligence spanning mathematical physics, formal verification, symbolic discovery, and real-time physical control. The PI explicitly challenged us to be **maximally ambitious and creative** during this 24h blitz!

## Hard Safety, Privacy & Host-Resource Rules
- **Isolated Workspace Only:** Create `[REDACTED_SECRET:unix_home_path]/Projects/astra-m3-physcompiler` (git init, clean modular repo bridging `Foundation-0/continuum`, `Foundation-0/verge`, and `aska-physical`). Read `[REDACTED_SECRET:unix_home_path]/Projects/continuum` & `[REDACTED_SECRET:unix_home_path]/Projects/verge` read-only if helpful.
- **DO NOT PUSH OR OPEN PRs YET.**
- **STRICTLY FORBIDDEN PATHS:** NEVER read or touch `[REDACTED_SECRET:unix_home_path]/private-data/`, `$HOME/Documents/aletheia/setup/chabi/`, `.env`, `ahrazzle/halo-private`, `wc-*`, or `*-port`.
- **HOST RAM, CPU & LEAN SERIALIZATION (`K-06`):** Wrap EVERY `lake build` / `leanchecker` in `flock -w 900 /tmp/astra_lean_pool.lock <cmd>` (`-j2` max). Set `CUDA_VISIBLE_DEVICES=""`. Keep peak local RAM `< 1.5 GiB`.

## Creative Frontier Challenge — Closed-Loop End-to-End Formal Discovery-to-Hardware Compiler!
Build a genuinely working, end-to-end **Autonomous Physical-Law Discovery, Formal Proof-Synthesis & Certified C11 Integrator/Controller Compiler** (`verge-phys`) that takes **raw trajectory observations** of unknown nonlinear physical systems and automatically executes ALL FOUR stages without hand-holding:

1. **Stage 1 — Coordinate-Free Symmetry & Conservation Discovery (`Caelis` Gram-Lift + Exact-$\mathbb{Q}$ Nullspace / Symbolic Invariant Finder):**
   - Given raw trajectory time-series `(q(t), p(t))` or state vectors `x(t)` (both exact and with realistic sensor noise + random unknown $SO(3)$ rotation of the measurement frame!), automatically discover:
     - Exact rotational/symplectic invariants (via `Caelis` radial/Gram lift $G = X X^\top$, eliminating coordinate-frame dependence!),
     - Exact rational polynomial conservation laws (Hamiltonian energy $H$, angular momentum $L = q \times p$, Casimir invariants of the rigid-body Euler top, Kepler Laplace–Runge–Lenz vector, or Lyapunov barrier function $V(x)$!) via exact-$\mathbb{Q}$ RREF/nullspace + noise-robust rational snapping + **fail-closed residual verification**!
2. **Stage 2 — Automatic Pure-`Init` `[]`-Axiom Lean `4.36.0` Theorem Synthesis & Live Kernel Verification:**
   - The compiler **PROGRAMMATICALLY EMITS** a self-contained **Pure-`Init` Lean `4.36.0`** certificate file (`GeneratedCert.lean`, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO dead `Prop` hypotheses!) proving:
     - Exact discrete-time / Lie-Poisson / symplectic invariant preservation (e.g., exact conservation of the discovered quadratic/Casimir/Hamiltonian invariant under an exact discrete-gradient / Itoh–Abe / midpoint / Cayley-Euler symplectic update, OR exact discrete-time Lyapunov decrease $V(x_{k+1}) \le V(x_k)$ for a synthesized feedback controller!),
   - AND **compiles & verifies the generated Lean proof live** via `flock -w 900 /tmp/astra_lean_pool.lock lake build` + `leanchecker --fresh RC=0`!
3. **Stage 3 — Automatic Pure-C11 (`-O3 -march=native`) Certified Integrator / Real-Time Controller Codegen:**
   - From the EXACT SAME verified algebraic representation, emit a **zero-dependency pure-C11 real-time binary** implementing the structure-preserving symplectic integrator / Lyapunov-certified safety controller + runtime fail-closed invariant monitor!
4. **Stage 4 — End-to-End Multi-System Shootout + Adversarial R5 Negative Controls (`3x -I -B`):**
   - Demonstrate the FULL automated pipeline (`raw noisy rotated trajectories -> discovered exact law -> auto-generated & leanchecker-verified []-axiom Lean 4.36.0 theorem -> auto-compiled pure-C11 binary -> 100,000-step long-horizon benchmark`) across **at least 3 iconic nonlinear physical systems**:
     1. **Asymmetric 3D Rigid-Body Euler Top** (non-canonical Lie-Poisson dynamics with TWO simultaneous nonlinear invariants: kinetic energy $H$ AND Casimir $\|L\|^2$ — show RK4 drifting catastrophically over `100,000` steps while our auto-discovered & Lean-certified C11 structure-preserving integrator holds BOTH invariants to machine precision / exact rational invariance!),
     2. **Kepler / Central-Force 2D/3D Orbit or Nonlinear Coupled Oscillator / Hénon–Heiles** (showing long-horizon energy + angular momentum stability vs RK4!),
     3. **Controlled Nonlinear Pendulum / Robotic Joint Stabilization** (auto-synthesizing a Lyapunov-certified C11 feedback controller with a Lean-verified stability/barrier inequality!).
   - **Adversarial Fail-Closed R5 Controls (`3x -I -B`, `0` bare `assert`s):** Feed broken/non-conservative/dissipative/corrupted trajectories and mutated candidate invariants -> prove the compiler **rejects `100%` of false conservation laws fail-closed** (never emits a bogus theorem or bogus C11 controller!).

## Final Deliverable Receipt (`<=35L`)
- Commit cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/astra-m3-physcompiler` (`0` host paths, `0` secrets, `0` `__pycache__`).
- Write crisp `<=35L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_M3_PHYSCOMPILER_DEC11.md` with exact end-to-end metrics across all 3 physical systems (discovery error under random $SO(3)$ rotation, auto-generated Lean theorem count & `leanchecker --fresh RC=0`, `100,000`-step C11 invariant drift vs RK4, C11 ns/step throughput, `3x -I` R5 negative control pass rate, honest Law-4 scope, and SHA-256s).
