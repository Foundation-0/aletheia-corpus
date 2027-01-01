# Swarm AQ Brief — `skewbrace-rescue-aq` (Rescuing `SkewBraceTorsion.lean` + Genuine Non-Abelian $S_3/D_4/Q_8/A_4$ Witnesses)

## Mission
Rescue and elevate Swarm Y's unfinished `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_lean_phase0_w6d_skewbrace/skew_brace/SkewBraceTorsion.lean` (54 theorems stalled by ~10 lines of Lean `Init` syntax errors at L27/78/148/221/456 AND missing non-abelian witnesses!) into a **100% verified, non-trivial, PR-ready `skew_brace/SkewBraceTorsion.lean`**!

## Concrete Assignment
1. Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_lean_phase0_w6d_skewbrace/skew_brace/SkewBraceTorsion.lean` into `./skew_brace/SkewBraceTorsion.lean` and inspect the exact syntax errors (`L27, 78, 148, 221, 456`) via `host_resource_guard.py --pool lean --timeout-seconds 300 --exec lean -DwarningAsError=true ./skew_brace/SkewBraceTorsion.lean`.
2. Fix ALL Lean `Init` compile errors cleanly (zero `sorry`/`axiom`/`native_decide`, zero warnings, `import Init` only).
3. **CRITICAL UPGRADE BEYOND `N0` (Fixing `@kaizen-delta-j01b`'s exact critique):** Add genuinely **NON-ABELIAN** finite skew-brace witnesses & universal skew-brace / Yang–Baxter theorems inside `./skew_brace/SkewBraceTorsion.lean`:
   - Explicit exact non-abelian skew braces on **$S_3$ (order 6), $D_4$ (order 8), and $Q_8$ (order 8)** — explicitly proving the skew-brace distributivity law $a \circ (b + c) = (a \circ b) - a + (a \circ c)$, the non-abelian witness ($\exists x, y, x + y \ne y + x$!), the exact $\lambda$-map automorphism $\lambda_a(b) = -a + (a \circ b)$, AND the **set-theoretic Yang–Baxter Equation (YBE) braid relation** $R_{12} R_{23} R_{12} = R_{23} R_{12} R_{23}$ for the Guarnieri–Vendramin skew-brace solution $r(a, b) = (\lambda_a(b), \lambda_a(b)^{-1} \circ a \circ b)$!
   - Explicit **exact torsion / holomorph separation**: compare classical abelian braces vs non-abelian skew braces ($S_3$, $D_4$, $Q_8$) and prove the exact Yang–Baxter non-degeneracy & involutivity vs non-involutivity dichotomy (abelian skew brace $\implies r^2 = \mathrm{id}$ involutive vs non-abelian skew brace $\implies \exists (a,b), r^2(a,b) \ne (a,b)$ non-involutive!).
4. Verify `lean -DwarningAsError=true` AND `leanchecker --fresh` (`rc=0`, NEVER `--help`/`-h`!) and collaborate with `@aq-auditor-r4` for R4 3/3 verification!
