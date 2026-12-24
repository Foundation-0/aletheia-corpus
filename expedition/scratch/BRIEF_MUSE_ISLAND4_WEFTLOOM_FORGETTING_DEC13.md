# Autonomous Engineering Brief: Orthogonal-Subspace Continual-Learning Forgetting Cut (`Moissanite-Labs/weft-loom`)

You are working in `/tmp/work_island4_weftloom`, a fresh shallow clone of `Moissanite-Labs/weft-loom`.
**CRITICAL RULES:**
- Keep ALL root files untouched! Put ALL new files exclusively under `studies/orthogonal-subspace-forgetting-cut/`.
- Your study must be 100% self-contained with its own `studies/orthogonal-subspace-forgetting-cut/lean/lean-toolchain` (`leanprover/lean4:v4.36.0`) and `lean/lakefile.toml`.
- Environment: `CUDA_VISIBLE_DEVICES=""` `PYTHONDONTWRITEBYTECODE=1`. Acquire `flock /tmp/aletheia_lean_build.lock` around `lake build` and `$HOME/.local/bin/leanchecker --fresh`.
- Zero internal IDs (`EXP-*`, `LPI-*`, `SUBQ-*`, `LZ-*`, `SOP-*`, `Track S*`, `S111`, `SEAM-01`, `CS-*`), zero `[REDACTED_SECRET:unix_home_path]` paths, zero model/AI/CLI names anywhere in code, docs, or `STUDY.md`. Write crisp, direct technical prose.

## Scientific Scope (Exact 4-Language Formal & Computational Certificate)
Build `studies/orthogonal-subspace-forgetting-cut/` proving and certifying the exact algebraic laws of orthogonal-subspace continual-learning weight updates over exact integers/rationals (zero floats in verification):
1. **Exact Zero-Forgetting Nullspace Projection Law:**
   - Given an old-task activation basis $U \in \mathbb{Z}^{d \times r}$ with full-column-rank Gram matrix $G = U^\top U \succ 0$ and adjugate/exact rational projector $P_U = U G^{-1} U^\top$, $P_\perp = I_d - P_U$:
   - Prove universally in pure-`Init` Lean 4 (ZERO Mathlib, ZERO `sorry`/`axiom`/`native_decide`, ZERO tautological hardcoded numeric equalities — universal algebraic theorems over quantified `Int` parameters!):
     (a) **Idempotence & Symmetry:** $P_U^2 = P_U$, $P_\perp^2 = P_\perp$, $P_U P_\perp = 0 = P_\perp P_U$, $P_U^\top = P_U$, $P_\perp^\top = P_\perp$ (cleared of scalar denominator $\det G > 0$ in `Int`!).
     (b) **Exact Zero-Forgetting Theorem:** For any baseline weight $W$, any proposed update $\Delta W$, and any old-task vector $x = U \alpha \in \operatorname{col}(U)$, $(W + \Delta W P_\perp) x = W x$ identically (`0` activation drift!).
     (c) **Pythagorean Norm & Trace Decomposition:** $\|\Delta W\|_F^2 = \|\Delta W P_U\|_F^2 + \|\Delta W P_\perp\|_F^2$ and $\operatorname{tr}(P_U) + \operatorname{tr}(P_\perp) = d$, so projecting onto the orthogonal complement strictly reduces or preserves update Frobenius energy.
2. **Exact Two-Subspace Projector Interference Bound & Capacity Obstruction:**
   - For symmetric idempotent projectors $P$ (old-task rank $r_A$) and $Q$ (new-task rank $r_B$) with scalar trade-off $c \in \mathbb{Z}$:
     (a) Prove universally the exact algebraic identity:
         $$2\operatorname{tr}(P) + 2c\operatorname{tr}(Q) - \|P + Q\|_F^2 = \operatorname{tr}(P) + (2c - 1)\operatorname{tr}(Q) - 2\operatorname{tr}(PQ)$$
         and the sharp Cauchy–Schwarz / nonnegative-square interference bound showing zero interference ($\operatorname{tr}(PQ) = 0$) achieves the unique maximum while any nonzero subspace overlap $PQ \ne 0$ incurs exact quadratic forgetting cost $\|P Q\|_F^2 = \operatorname{tr}(PQ) > 0$.
     (b) **Dimension Pigeonhole Capacity Floor:** When $r_A + r_B > d$, prove exact rank-obstruction certificates showing that every rank-$r_B$ update must have overlap dimension $\ge r_A + r_B - d$ with the old-task span (proving zero-forgetting is impossible beyond the orthogonal capacity $d - r_A$).
3. **Ill-Conditioned `binary64` Gram–Schmidt Forgetting Leak Control:**
   - Construct an exact integer ill-conditioned old-task basis $U$ (e.g. near-collinear columns with scale $2^{27}$) where standard `binary64` classical Gram–Schmidt loses orthogonality and leaks catastrophic forgetting onto Task A, whereas exact rational/integer `P_\perp` maintains exact `0` drift.

## Deliverables (Under `studies/orthogonal-subspace-forgetting-cut/`)
1. `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`), `lean/lakefile.toml`, `lean/OrthogonalForgettingCert.lean`: pure-`Init` (`prelude` + targeted `Init.*` only), **>=55 universal algebraic theorems**, `0 sorry`, `0 axiom`, `0 native_decide`, `#print axioms` = `[]`, `lake build` + `$HOME/.local/bin/leanchecker --fresh` `RC=0` with peak RSS `< 250 MiB`.
2. `python/verify_orthogonal_forgetting.py`: exact `int`/`fractions.Fraction`, `0` bare `assert`s, `R4` parity across `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, emits deterministic `certificate.json`, runs mutation suite (`>=72` mutants, `100%` rejected).
3. `src/orthogonal_forgetting_cert.c`: strict `-std=c11 -Wall -Wextra -Werror`, exact integer arithmetic, byte-identical `certificate.json` parity with Python, passes `-O3` and `-fsanitize=address,undefined`, clean throughput benchmark.
4. `certificate.json`, `check.sh`, `STUDY.md`, `.gitignore`.
5. Run `check.sh` and verify `ALL_CHECKS_PASS=1`. Do NOT touch files outside `/tmp/work_island4_weftloom`.
6. Summarize your exact results in the final reply (exact theorem count, RSS, Python/C11/mutant stats, `certificate.json` SHA-256).
