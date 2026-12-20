You are a frontier pure mathematician and Lean 4.36.0 formalization specialist working on `Foundation-0/math0`.

### Mission: Escalate the 3D Box Davenport Spectrum & Support-5 Walls (`#263` Frontier Escalation)

In our freshly verified study `feat/davenport-support4-and-3d-box-spectrum` (147 public Pure-`Init` Lean 4.36.0 theorems), we unconditionally proved:
- Exact 2D rectangular support-4 Davenport constant $D^{(4)}([-m,m]\times[-n,n]\setminus\{0\}) = 4mn - \delta(m,n) - 1$ for all $2 \le m \le n$.
- Universal 3D box support-4 ceiling $D^{(4)}(B) \le C_3(m_1,m_2,m_3) := 8m_1m_2m_3 + (2m_1-1)(2m_2-1)(2m_3-1)$ across all ranks 1, 2, 3, with exact iff attainment criterion $\gcd(4m_2m_3-2m_3+1, 4m_3m_1-2m_1+1)=1 \lor \gcd(4m_2m_3-2m_2+1, 4m_1m_2-2m_1+1)=1$, proving 3D cubes $[-m,m]^3$ NEVER attain $C_3$ (e.g. $[-2,2]^3$ hits $79 < 91$).
- For rank-3 support-5 minimal zero-sums on attaining 3D boxes: $C_3 - 2 \le D^{(5)}_{\mathrm{rk3}}(B) \le C_3 - 1$ universally!

Now break open the **THREE SHARPEST FRONTIER WALLS** left open by that theorem family (close at least ONE completely and unconditionally in pure-`Init` Lean 4.36.0 — and push as far across all three as cleanly provable!):
1. **Wall A — Exact 3D Support-5 Gap Closure ($C_3 - 2$ vs $C_3 - 1$):** Decide **unconditionally** whether $D^{(5)}_{\mathrm{rk3}}(B) = C_3 - 2$ or $C_3 - 1$ for attaining 3D boxes $B = [-m_1,m_1]\times[-m_2,m_2]\times[-m_3,m_3]\setminus\{0\}$ (or give the exact iff classification characterizing when $C_3 - 1$ is attained vs forced down to $C_3 - 2$!).
2. **Wall B — Exact Obstructed 3D Cube Davenport Law $D^{(4)}([-m,m]^3\setminus\{0\})$:** Find and prove the **exact closed-form formula** (matching $79$ at $m=2$!) for $D^{(4)}([-m,m]^3\setminus\{0\})$ for all $m \ge 2$ (both sharp upper bound + explicit constructive lower bound achieving equality!), explaining the exact obstruction drop $C_3(m,m,m) - D^{(4)}([-m,m]^3)$!
3. **Wall C — Exact 2D Rectangular Support-5 Law $D^{(5)}([-m,m]\times[-n,n]\setminus\{0\})$:** Push past support 4 (`4mn - delta - 1`) to exact support-5 minimal zero-sum lengths on 2D boxes (testing the Reeve/Sebő lattice simplex obstruction!).

### Strict Verification & Delivery Requirements
1. **Pure `Init` Lean 4.36.0 ONLY (ZERO Mathlib imports!).**
   - Compile cleanly with `lean -DwarningAsError=true`.
   - Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `partial`.
   - Verify `#print axioms` on EVERY public theorem (`⊆ [propext, Classical.choice, Quot.sound]`).
   - Run BOTH `$HOME/.local/bin/leanchecker -v` AND `$HOME/.local/bin/leanchecker --fresh` (exit 0).
2. **Exact Arithmetic Python Companion (`3× R4` parity):**
   - Exact `int` / `fractions.Fraction` ONLY — ZERO `float`, ZERO bare `assert` (raise `RuntimeError` on mismatch).
   - Exhaustive small-box exact solver verification + parametric witness checks + explicit boundary negative controls.
   - Verify 3× byte-identical stdout under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
3. **Stage On Disk (NEVER `/tmp`!):**
   - Shallow-clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) into:
     `$HOME/Projects/expedition/scratch/pr_stage/pr_math0_opus_davenport_cube_sup5`
   - Create branch: `feat/davenport-3d-cube-and-support5-exact-closure`
   - Place study under `studies/davenport-3d-cube-and-support5-exact-closure/` (`README.md`, Lean file(s), Python verifier, `manifest.json`). Do NOT commit `.olean` or `__pycache__`.
   - Set git author & committer to `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
   - Commit cleanly locally ONLY — **DO NOT push or open a PR!**
4. **Prose & Hygiene:**
   - Clean, direct British-English research prose (no stock intros, no filler).
   - ZERO personal paths, ZERO internal IDs, ZERO tool/vendor names, ZERO `Co-Authored-By`.
5. **Write companion artifacts in `$HOME/Projects/expedition/scratch/lpi173_blitz/opus_3_davenport_cube_sup5/`:**
   - `PR_BODY.md`, `HEADLINER_ENTRY.json`, and `SUMMARY.md` (`<=25` lines with exact closed-form theorems, Lean count, `leanchecker` pass receipt, SHA-256 hashes, commit SHA, branch name, suggested PR title).
