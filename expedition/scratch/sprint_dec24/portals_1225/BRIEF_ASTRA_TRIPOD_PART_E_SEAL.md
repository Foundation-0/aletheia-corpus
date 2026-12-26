# Brief: Append Part E (Deep Why-Peel Bedrock Theorems) & Seal `/tmp/math0_tripod_reflection_wt`

Work strictly inside existing worktree `/tmp/math0_tripod_reflection_wt` (branch `feat/tripod-schur-reflection-wall`), which already has 101 verified pure-`Init` Lean 4 theorems in `lean/Math0/TripodSchurReflectionWall.lean`, `scripts/verify_tripod_schur_reflection_wall.py`, `docs/TRIPOD_SCHUR_REFLECTION_WALL.md`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_1225/MATH0_TRIPOD_REFLECTION_PR_BODY.md`.

Primary T0 source for Part E (read relevant equations only):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_1225/DEEP_WHY_PEEL_AND_MISSED_CONVERGENCE_AUDIT.md`

## Part E — Add 4 Clean Pure-`Init` Algebraic Bedrock Theorems (ZERO Mathlib imports!)
Append cleanly to `lean/Math0/TripodSchurReflectionWall.lean` (keeping pure-`Init`, `-DwarningAsError=true`, strictly standard axioms, 0 `sorry`, 0 `axiom`, 0 `native_decide`):
1. **Schoenberg Negative Eigenvalue & Buneman Codimension Uniqueness:**
   - For the centered $k$-star Schoenberg matrix $B = r^2(2I_k - \mathbf{1}\mathbf{1}^\top)$, prove $B \mathbf{1} = (2 - k) r^2 \mathbf{1}$ (specifically at $k=3, r=3/8$, eigenvalue `-9/64` and Apollonius defect `-2r^2 = -9/32 < 0`, and strictly negative for all $k \ge 3, r \neq 0$).
   - Prove over `Nat`: `k * (k - 1) / 2 = k <-> k = 3` for `k >= 1` (and for `k >= 4`, Buneman overdetermination `k * (k - 3) / 2 > 0`).
2. **Golden-Plastic Simultaneous Shift/Reflection Algebraic Identity & Silver Obstruction:**
   - Prove over any commutative ring / integers (exact polynomial identity): if $x^m = x + 1$ ($x \neq 0$), then dividing by $x^m$ yields $x^{-(m-1)} + x^{-m} = 1$ (cleared denominator: $x + 1 = x^m$). Prove for `m = 2` (golden polynomial $x^2 - x - 1 = 0$) and `m = 3` (plastic polynomial $x^3 - x - 1 = 0$, plus $x^7 - 2x^5 + 1 = 0$ corresponding to $2 = \rho^2 + \rho^{-5}$!).
   - Prove the exact **Silver Ratio Obstruction** over $\mathbb{Z}[\sqrt2]$ (pairs `(a, b)` representing `a + b*sqrt(2)`): with $\delta_S = 1 + \sqrt2$ and $\delta_S^{-1} = \sqrt2 - 1$, prove $\delta_S^{-1} + \delta_S^{-2} = (2 - \sqrt2) \neq 1$!
3. **Bounded-State Memory Conservation Law (Exact Cleared Rational Inequality):**
   - For target residual vector $r$, query key $k_*$ decomposed as $k_* = k_\parallel + k_\perp$ ($k_\parallel \cdot k_\perp = 0$), and update $\Delta W$ with $\|\Delta W\|_F \le \tau$ and parallel interference $\|\Delta W k_\parallel\| \le \varepsilon_\parallel$: prove in exact cleared quadratic/rational form that $\|\Delta W k_* - r\| = 0$ implies $\tau \|k_\perp\| + \varepsilon_\parallel \ge \|r\|$ (specifically squared form $(\tau \|k_\perp\| + \varepsilon_\parallel)^2 \ge \|r\|^2$ via triangle + Cauchy-Schwarz), and prove the exact rational witnesses where $\tau = 1/2$ and $\tau = 3/20$ with $\varepsilon_\parallel = 0$ fail to reach exact recall!
4. **Order-120 Involution Split (`2I` vs `S_5`: `1` vs `25` involutions) & Exact Integer $s=2$ Riesz Energies (`E_2(2I) = 5395`, `E_2(2T) = 167`, `E_2(Oct) = 27/4`):**
   - Prove by exact finite integer arithmetic/enumeration that `S_5` has order `120` and `25` involutions (10 transpositions + 15 double transpositions), while `2I` (represented as exact integer-scaled $\mathbb{Z}[\varphi]$ unit quaternions or exact algebraic quaternion norm-1 witness where $q^2 = 1 \iff q = \pm 1$) has **exactly 1 involution** (`-1`)!
   - Prove the exact rational $s=2$ Riesz energies for the 6-vertex octahedron (`E_2(Oct) = 27/4`), the 24-vertex binary tetrahedral group `2T` (`E_2(2T) = 167`, i.e. `167/12` per vertex), and the 120-vertex binary icosahedral group `2I` (`E_2(2I) = 5395`, i.e. `1079/12` per vertex with ZERO $\sqrt5$ component — you can prove the exact distance-shell multiplicities and exact sum over $\mathbb{Z}[\sqrt5]$ directly in Lean!).

## Verification, Docs & DCO Commit (MANDATORY)
1. Mirror Part E checks in `scripts/verify_tripod_schur_reflection_wall.py` (exact `int`/`Fraction`, 0 floats, 0 bare `assert`s; verify 3-mode byte-identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`).
2. Check if `lean/Math0.lean` should import `Math0.TripodSchurReflectionWall` (check how `Math0.lean` imports siblings — keep consistent with `Math0.lean`, or verify `lake build Math0.TripodSchurReflectionWall`).
3. Run:
   - `lake build Math0.TripodSchurReflectionWall` (with `-DwarningAsError=true` in lake or lean check)
   - `lake env "$HOME/.local/bin/leanchecker" --fresh Math0.TripodSchurReflectionWall` -> **MUST EXIT 0**!
   - Full `#print axioms` audit over EVERY theorem (strictly standard, 0 `sorry`, 0 `axiom`, 0 `native_decide`).
   - `python3 -I -B "$HOME/Projects/expedition/scripts/lossless_coverage_gate.py"` (`harvest` + `check --require-t0-provenance` -> `SILENTLY_DROPPED=0`).
4. Update `docs/TRIPOD_SCHUR_REFLECTION_WALL.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_1225/MATH0_TRIPOD_REFLECTION_PR_BODY.md` to include Part E cleanly (plain-language first, zero internal IDs, zero `/home/` paths, zero model/CLI names, PR body ending with `> Automated posting by agentic team with human oversight.`).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes docs/TRIPOD_SCHUR_REFLECTION_WALL.md "$HOME/Projects/expedition/scratch/sprint_dec24/portals_1225/MATH0_TRIPOD_REFLECTION_PR_BODY.md"` -> **MUST BE `0 failure(s), 0 warning(s)`**!
5. Stage and DCO-commit (`git commit -s`) in `/tmp/math0_tripod_reflection_wt` on `feat/tripod-schur-reflection-wall` (DO NOT `git push`!).
6. Write a crisp `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_1225/MATH0_TRIPOD_REFLECTION_RECEIPT.md` with exact commit SHA, theorem count, axiom set, `leanchecker --fresh` exit status + time, 3-mode verifier SHA-256, `lossless_coverage_gate` count, and `apros` verdict.
