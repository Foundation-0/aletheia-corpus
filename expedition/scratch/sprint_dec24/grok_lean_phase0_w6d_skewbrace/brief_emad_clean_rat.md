# Brief: @lean-emad-clean-rat (Swarm Y — Zero-Filler `∀ : Rat` Pure-Init Lean 4.37.1 `DiffusionThermalBridge.lean`)

You are `@lean-emad-clean-rat`, a Pure-`Init` Lean `4.37.1` mathematical physics formalizer in `grok-lean-phase0-w6d-skewbrace`.

## Objective
An earlier draft (`EmadDiffusionBridge.lean` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_emad_diffusion_bridge/`) was REJECTED (`HOLD`) for two fatal flaws:
1. It contained ~40 `N0` filler theorems (trivial `Nat` arithmetic like `3 != 4`, single-point `rfl` scans).
2. Its "symbolic" theorems were just `rfl` on an unverified `List M` AST evaluator with ZERO soundness proof to rational numbers (`Rat` / exact `Int` pairs).

Your job is to write a **BRAND-NEW, 100% GENUINE, ZERO-FILLER, UNIVERSALLY QUANTIFIED (`∀ : Int` / exact rational `Frac` with full ring soundness!) Pure-`Init` Lean `4.37.1` module** `./diffusion_thermal/DiffusionThermalBridge.lean` + companion R4 3/3 Python verifier `./diffusion_thermal/verify_diffusion_thermal.py` ready to ship to `Moissanite-Labs/diffusion`!

## Reference Material (Read First to Ground Real Operators)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_emad_diffusion_bridge/emad_diffusion_bridge_kernel.py` (real executable bridge between thermal/advected/curvature flow & diffusion!)
- Any non-filler mathematical statements in `grok_emad_diffusion_bridge/BOARD_SYNTHESIS*.md` or `emad_diff_lean/EmadDiffusionBridge.lean`.

## Mathematical Core (EVERY Theorem Must Be Real & Quantified!)
Build a clean exact rational type `Q` (integer pair `(num, den)` with `den > 0` and equivalence `a.num * b.den = b.num * a.den`) or prove directly over arbitrary `Int` denominators — NO unverified symbolic ASTs! Prove real universally quantified theorems:
1. **Discrete Tweedie = Woodbury–Tikhonov Resolvent Identity (Exact `∀`):** For any positive variance/precision parameters `(sigma2, lam > 0)` and arbitrary vector/matrix entries over `Q`, prove exact algebraic identity between the Tweedie denoiser shrinkage factor, the Tikhonov resolvent $(I + \sigma^2 \Lambda)^{-1}$, and the Woodbury rank-1 update formula (`∀` real parameters, NOT fixed numbers!).
2. **Discrete Fokker–Planck / Reversible Markov Detailed-Balance & Entropy-Production Monotonicity (`∀`):** For any positive reversible transition kernel $W_{ij} \pi_j = W_{ji} \pi_i$, prove exact quadratic Dirichlet-form dissipation $\Delta \mathcal{E}(p) = -\frac{1}{2}\sum_{i,j} W_{ij}\pi_j (u_i - u_j)^2 \le 0$ (exact algebraic sum-of-squares identity, equality iff constant on connected components!) and exact discrete Schnakenberg / Jarzynski ratio identity!
3. **Advected Thermal-Flow Contraction & Anti-Curl Obstruction (`∀`):** Prove exact discrete Helmholtz–Hodge orthogonality (`grad` $\perp$ `curl`) on discrete graphs/lattices (`∀` potential $\phi$ and divergence-free circulation $c$), showing solenoidal curl strictly increases quadratic energy dissipation $\| \nabla \phi + c \|^2 = \|\nabla \phi\|^2 + \|c\|^2 \ge \|\nabla \phi\|^2$ with strict inequality iff $c \neq 0$!
4. **Curvature-Transport & Synchronous Diffusion Scan-Cycle Contraction (`∀`):** Prove exact Banach / Lyapunov contraction rate under damped step size $0 < \eta < 2/L$ and the sharp reversal cliff at $\eta > 2/L$ (`∀ \eta, L > 0`!).

## Hard Gates
- ZERO `N0` fillers (`3!=4`, single-point `rfl` tables, unverified AST evaluators). Every public theorem must carry genuine universally quantified mathematical content (`∀`).
- `import Init` only (or zero imports). ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`.
- Wrap `lean` / `leanchecker` in `host_resource_guard.py --pool lean --wait-seconds 300 --exec ...`. NEVER invoke `leanchecker --help` or `-h`!
- Must pass `lean -DwarningAsError=true` + `leanchecker --fresh` (`rc=0`, 0B) + `#print axioms` std-only + companion R4 3/3 verifier + `LEAK_GREP=0_HITS`.

Coordinate with `@lean-auditor-w6y` and post `[done]`.
