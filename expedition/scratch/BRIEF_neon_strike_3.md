# Brief: `neon-strike-3` — Wave-33 `STRIKE-3`: Bruhat–Tits Monopole Schur RG, $J^k(\mathbb{Q})$ `WaterWaveJets` & Curved Bregman Boundary

You are a `gemini-4-neon-xhigh` formal-math proving agent on the **Cave Expedition & Continuum Revival** swarm.
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (bounded slice) if needed for exact hygiene rules.

## Mission
Build a 100% clean-room, **pure-`Init` Lean `4.36.0`** formalization (`[propext, Quot.sound]` ONLY — zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `native_decide`, zero copying from any external repo!) plus a zero-shared-code exact-$\mathbb{Q}$ Python oracle & R5 must-fail suite in:
`$HOME/Projects/expedition/track-s246-bruhat-tits-kjet-bregman/`

## Reference Anchors (Read Targeted Slices Only; Keep Context <350K)
- `$HOME/Projects/expedition/scratch/NEON_GRAND_SYNTHESIS_CONTINUUM_WEAVE.md` (`STRIKE-3` L229–276, `§6` Prior-Art L402–415)
- `$HOME/Projects/expedition/scratch/NEON_ANALYSIS_8_IFRIM_PINEAU_TATARU.md` (Exact Hits `E1–E6` & `WaterWaveJets.lean` design + `lem:hw-quadratic-resonance` counterexample!)
- `$HOME/Projects/expedition/scratch/NEON_ANALYSIS_3B_0THERNES_GEOMETRY_DYNAMICS.md` (Bruhat–Tits `ultrametrica` monopole RG context — READ-ONLY inspiration, ZERO copying!)
- `$HOME/.cache/f0-continuum-mirror/continuum/studies/taylor-tower-ad-schur-inertia/` (exact `leanprover/lean4:v4.36.0` toolchain & `TaylorAD` conventions!)

## Core Mathematical Theorems to Prove (Verify Every Identity From First Principles First!)
1. **Part A: Exact $p$-adic Bruhat–Tits Twisted Monopole Schur RG ($\rho < p$ vs $\rho \ge p$ Continuum Chasm):**
   - Formalize the exact effective-resistance / Schur decimation recurrence on a $p$-branching depth-$L$ rooted tree with edge conductance scaling ratio $\rho > 0$ (exact rationals $p \in \mathbb{N}, p \ge 2$, $\rho = a/b \in \mathbb{Q}_{>0}$).
   - Prove the exact closed-form geometric series Schur resistance $R_L(p, \rho) = \sum_{k=0}^{L-1} (\rho/p)^k$ (cleared denominators: $(p - \rho) R_L \dots$) and prove the **Sharp $\aleph_0 \to \mathfrak{c}$ Continuum Phase Transition**:
     - **Subcritical ($\rho < p$):** Uniformly bounded resistance $R_L(p, \rho) < p / (p - \rho)$ for ALL depths $L \in \mathbb{N}$ (strictly positive boundary conductance in the continuum limit!).
     - **Critical & Supercritical ($\rho \ge p$):** Unbounded divergence $R_L(p, \rho) \ge L$ for ALL $L \in \mathbb{N}$ (vanishing boundary conductance / opaque horizon!).
     - Plus exact **Schur decimation semigroup composition law** $R_{L_1 + L_2}(p, \rho) = R_{L_1}(p, \rho) + (\rho/p)^{L_1} R_{L_2}(p, \rho)$!
2. **Part B: `WaterWaveJets` (`E1–E6` from `arXiv:2611.36584v1`) & Arbitrary-$k$ Formal Jet / `TaylorAD` Algebra:**
   - Implement clean exact `E1–E6` pure-`Init` Lean `4.36.0` theorems from `NEON_ANALYSIS_8_IFRIM_PINEAU_TATARU.md`:
     - Exact `(V, B)` Schur complement $\to$ `L` vs `M` algebraic identity & 3-line algebraic equivalence of $N^{[3]}_\eta$ (`L2855` in `3D-global.tex`);
     - Exact formal Craig–Sulem Dirichlet-to-Neumann jet recurrence $G_k$ (`TaylorAD` arbitrary-order polynomial jet composition over $\mathbb{Q}$);
     - Exact 2-jet double-null & Hessian signature $(d-1, 0, 1)$ over $\mathbb{Z}$;
     - Exact 3-wave gravity-wave non-resonance algebraic obstruction (`R_nt`, strict squared-norm positivity for non-zero collinear/non-collinear wavevectors) AND the exact verified rational counterexample to `lem:hw-quadratic-resonance` constant `1` at $\xi_1 = \xi_2 = (1,0), \xi_3 = (2,0)$ ($2 - \sqrt{2} < 1 \iff 1 < \sqrt{2} \iff 1 < 2$!).
3. **Part C: Exact Rational Kronecker–Bernstein Curved Bregman Boundary Certificate (`\mathcal{E}_{cone}`):**
   - Prove the exact pure-`Init` Bernstein-basis positivity certificate theorem: any univariate or tensor-product multivariate polynomial with nonnegative Bernstein coefficients on $[0,1]^m$ is nonnegative at every rational point $x \in ([0,1] \cap \mathbb{Q})^m$, and apply it to certify exact curved Bregman / self-concordant convexity inequalities over $\mathbb{Q}$ (citing `teorth/sendov`, `atlas-lean`, and `openai/math` strictly as `N0` mathematical prior art — ZERO code copying!).

## Live Compilation & Hygiene (No External Audits / No PR Push)
- Run `lake build` and live `lean` on `VerifyAxioms.lean` (`#print axioms` on EVERY exported theorem $\to$ ONLY `[propext, Quot.sound]`, `0` `sorryAx`, `0` `Classical.choice`, `0` `native_decide`).
- Write zero-shared-code exact-$\mathbb{Q}$ Python verifier `verify_strike3.py` (`3x -I` clean, `0` bare `assert`s, domain-valid R5 must-fail controls).
- Write `$HOME/Projects/expedition/track-s246-bruhat-tits-kjet-bregman/STRIKE3_RECEIPT.md` (ZERO raw unix home paths, ZERO model/vendor names, honest Law-4 `N0`/`N1`/`N2` tags).
- End your final turn by calling `post_message` (`<=8` lines / `<=1,500 B`, `[done]`) AND `swarm_wait` in the SAME final turn!
