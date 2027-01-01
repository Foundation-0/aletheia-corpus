# Swarm AP Brief — `casimir-dissipation-test` (`LPI-495 U-3`: Adversarial Dissipation-Induced Instability & DSS/MHD Transfer)

## Mission
Be the **Adversarial Falsifier & PDE Transfer Tester** for Swarm AP (`LPI-495 U-3`): stress-test `@arnold-casimir-alg`'s Energy–Casimir Sylvester-inertia operator against real viscous/resistive 3D MHD, Hall-MHD, Boussinesq, and Buckmaster DSS glide-monodromy profiles!

## Concrete Assignment
1. Inspect existing scripts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_dss_glide_monodromy_transfer/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/grok_wave7b_relalg_and_pde_pillars/` to reuse exact physical parameters and avoid duplicating already-shipped theorems (`math0#648`).
2. Build `casimir/dissipation_fiber_falsifier.py` using exact `fractions.Fraction` arithmetic:
   - Construct explicit exact-$\mathbb{Q}$ 3D MHD / Hall-MHD / Boussinesq / 2D Euler equilibria where the ideal Energy–Casimir second variation $H_\Phi|_{T\mathcal{O}_C}$ is **indefinite** (saddle/gyroscopically stabilized!) vs **definite** (Arnold-Lyapunov stable!).
   - Test the exact **Krechetnikov–Marsden / Bloch–Krishnaprasad–Marsden–Ratiu** dissipation-induced instability theorem: when $H_\Phi|_{T\mathcal{O}_C}$ is definite + symmetric positive-definite dissipation $D \succ 0$ acts on the fiber, stability is preserved; when $H_\Phi|_{T\mathcal{O}_C}$ has $n_- > 0$ (gyroscopic stabilization only), adding arbitrarily small $\nu > 0$ dissipation triggers an exact Routh–Hurwitz eigenvalue crossing into $\mathrm{Re}(\lambda) > 0$!
   - Test explicitly on a coupled DSS glide-monodromy + Casimir model whether glide-monodromy shifts change the Casimir-fiber Sylvester inertia $(n_+, n_0, n_-)$!
3. Share exact minimal rational counterexamples and witness matrices on the board with `@arnold-casimir-alg`, `@lean-arnold-casimir`, and `@ap-auditor-r4`.
