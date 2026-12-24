# Worker Brief: `cont-wave-exact` — `LPI-14` Exact-$\mathbb{Q}$ & Pure-`Init` Lean `4.36.0` Continuum Wave Theorems (`Foundation-0/math0`)

## Profile & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (and `apros` skill `$HOME/.agents/skills/apros/SKILL.md` for PR prose).
- **STRICT `H4` (`0` Claude):** ZERO Claude CLIs/models. Non-Claude peers (`qwen` `qwen4-max` for Lean proving, `devin`) allowed via `ext_worker_run.py` if helpful.
- **HOST RAM & LEAN POOL GUARD (`--pool lean`):** Run `lake build` and `leanchecker --fresh` sequentially (one at a time, NEVER spawn parallel Lean builds!). Keep RAM low (`< 2 GiB`, `PYTHONDONTWRITEBYTECODE=1`, `0` `__pycache__`).
- **SOP-11b (Build-in-Public PR-First):** Inspect `[REDACTED_SECRET:unix_home_path]/Projects/math0` (check existing `packages/gauge-sterbenz-frobenius-lean/` from `math0#82` — branch cleanly off `main` into a new standalone package e.g. `packages/continuum-wave-algebra-lean/` so ZERO conflict with `math0#82`!). Zero internal IDs (`LPI-14`/`SOP-*`/`#7xxx`), zero `/home/<user>` paths, zero secrets.

## Mathematical Mission (Pure-`Init` Lean `4.36.0` — `0` Axioms `[]`, `0` `propext`/`Classical.choice`/`Quot.sound`/`sorry`/`native_decide`)
Formalize and machine-check the exact algebraic and dynamical laws of **pulsed mathematical transformation waves on statistical continuums** (using exact rational `Int`/`Rat`-style Pure-`Init` numerator/denominator arithmetic — zero Mathlib, fast clean compilation!):

1. **Wishart Möbius Pulsed-Wave Contraction & `a_c = 1` Transcritical Bifurcation (`WishartMobiusWave.lean`):**
   - Exact rational map $f_a(\lambda) = \frac{\lambda}{\lambda + a}$ on positive eigenvalues $\lambda > 0, a > 0$:
     - **Strict Condition-Number Contraction Theorem:** For all $\lambda_{\max} > \lambda_{\min} > 0$ and $a > 0$, the condition-number ratio strictly decreases every pulse:
       $$\frac{f_a(\lambda_{\max})}{f_a(\lambda_{\min})} < \frac{\lambda_{\max}}{\lambda_{\min}} \quad\Longleftrightarrow\quad \lambda_{\max}(\lambda_{\min}+a) < \lambda_{\max}(\lambda_{\max}+a)$$ (exact numerator-denominator cross-multiplication over `Int`/`Nat`!).
     - **Exact Fixed-Point & Transcritical Bifurcation Theorem (`a_c = 1`):**
       - For $0 < a < 1$: $\lambda^* = 1 - a > 0$ is an exact fixed point ($f_a(1-a) = 1-a$), and every $\lambda > 0$ moves strictly closer to $1-a$ (exact monotone basin: $0 < \lambda < 1-a \implies \lambda < f_a(\lambda) < 1-a$, and $\lambda > 1-a \implies 1-a < f_a(\lambda) < \lambda$!).
       - For $a = 1$: exact closed-form $t$-pulse iterate $f_1^{(t)}(\lambda) = \frac{\lambda}{1 + t \lambda}$ proved by induction on $t : \text{Nat}$!
       - For $a > 1$: strict decay $0 < f_a(\lambda) < \lambda / a$ (exponential extinction!).
     - Exact rational concrete witness for `a = 3/20` (`0.15`) showing exact 1-step & 2-step $\kappa$ collapse from $\kappa_0 = 1000$!

2. **Symmetric Strang-Splitting Commutator Cancellation Theorem (`StrangWaveSplitting.lean`):**
   - For general $2\times 2$ (and $3\times 3$) integer/rational operator matrices $A, B$ and pulse step $\varepsilon$:
     - Prove exact algebraic identity: Lie–Trotter $(I + \varepsilon A)(I + \varepsilon B) - (I + \varepsilon B)(I + \varepsilon A) = \varepsilon^2 (AB - BA)$ (order-$\varepsilon^2$ pulse-order asymmetry!).
     - Prove exact symmetric Strang pulse $(I + \frac{\varepsilon}{2} A)(I + \varepsilon B)(I + \frac{\varepsilon}{2} A)$ **equals its reversed-bracket expansion through $O(\varepsilon^2)$**, canceling the Lie commutator $[A, B]$ identically (its asymmetry vs $B$-outer Strang is purely $O(\varepsilon^3)$: exact closed-form $\frac{\varepsilon^3}{4}(ABA - BAB)$ or $(A^2 B - 2ABA + B A^2)$ verified symbolically for ALL matrices $A, B$!).
     - Prove non-zero commutator obstruction witness (e.g., Cayley/Hadamard $Q$ vs diagonal $D$).

3. **Chiral $SO(3)$ vs Reflection $O(3)$ Wave Invariance & Obstruction (`ChiralCayleyWave.lean`):**
   - Exact 3D rational Cayley rotation $Q \in SO(3)$ ($\det Q = +1$, $Q^\top Q = I_3$, built from exact Pythagorean/Cayley rationals) vs improper reflection $R \in O(3)\setminus SO(3)$ ($\det R = -1$, $R^\top R = I_3$):
     - Prove **Gram & Cayley–Menger Invariance** for both $Q$ and $R$: $(Qx_i)\cdot(Qx_j) = x_i\cdot x_j$ and $(Rx_i)\cdot(Rx_j) = x_i\cdot x_j$.
     - Prove **Exact Chiral Preservation vs Sign-Flip Obstruction** on the $3\times 3$ triple-product determinant $\det[x_1, x_2, x_3]$: $\det[Qx_1, Qx_2, Qx_3] = +\det[x_1, x_2, x_3]$ for $SO(3)$ pulses, while $\det[Rx_1, Rx_2, Rx_3] = -\det[x_1, x_2, x_3]$ (strict sign inversion under improper pulses — proving why pulsed waves preserving $SO(3)$ chirality MUST restrict to $\det Q = +1$!).

4. **Alternating Orthoprojector $\Pi_{W^\perp}$ & Radial Normalization Fixed-Point / Idempotence (`OrthogonalRadialWave.lean`):**
   - For an orthogonal projector $P$ ($P^2 = P, P^\top = P$) and complement $P_\perp = I - P$:
     - Prove exact idempotence $P_\perp^2 = P_\perp$, energy-contraction $\|P_\perp x\|^2 + \|P x\|^2 = \|x\|^2$ (Pythagorean continuum energy split), exact commutation with positive scalar rescaling $P_\perp (c x) = c (P_\perp x)$ (proving that once projected into $W^\perp \setminus \{0\}$, alternating $\Pi_{W^\perp}$ and radial normalization $\mathcal{P}_{S^{d-1}}$ reaches an **exact 1-pulse fixed point**, whereas **non-commuting oblique scaling $D$ breaks idempotence** $[P_\perp, D] \ne 0$, driving non-trivial multi-pulse trajectories — proved with exact symbolic identity + rational witness!).

### Verification & Shipping
- Verify EVERY public theorem reports literal `[]` axioms (`#print axioms` audit script) + `lake build` `RC=0` + `$HOME/.local/bin/leanchecker --fresh <Module>` `RC=0`.
- Write independent zero-shared-code Python `fractions.Fraction` cross-oracle (`3x` matrix `-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) matching every theorem/witness.
- Run `aletheia audit-check --lean-audit` PASS (`0` findings, `PYCACHE=0`).
- Push feature branch & open Build-in-Public PR on `Foundation-0/math0` with `apros` prose (`0` internal IDs).
- Write compact `FINDINGS.md` (`<=30L`) in repo PR AND `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_LPI14_EXACT_THEOREMS_DEC08.md` (`<=30L`: theorem count, `[]` axiom proof, `leanchecker` RC, oracle hash, PR URL/SHA, `sha256`).
- Post `[done]` (`<=8L`, `<=1,500 B`) on the board + `swarm_wait` in the same final turn.
