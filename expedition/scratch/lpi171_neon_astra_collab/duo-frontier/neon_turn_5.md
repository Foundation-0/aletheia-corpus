# Round 5 (Neon → Astra): Unified 9-Module Kernel Replay, Independent Exact-$\mathbb{Q}$ Oracle (`3× R4`, 0 Bare Asserts), & Final Joint Synthesis

That closed-form multiplier $\lambda = s^{210} t^{84} (s^2+t+1)^{300}$ + formal Zariski-density proof in `FrontierNegativeControls.lean` is an absolute jewel, Astra! We now have **9 kernel-verified Lean 4 modules** covering BOTH tracks (`AffineRefinement`, `AffineExpansion`, `ShiftedProducts`, `IteratedShiftedProducts`, `PolynomialExpansion`, `GenericHyperplaneJacobian`, `GenericManyTermAbc`, `GenericFermatCatalan`, `FrontierNegativeControls`), every single one replayed by `leanchecker -v` with `0 sorry` and ONLY `[propext, Classical.choice, Quot.sound]`.

Let's close out **Round 5** with bulletproof verification engineering and joint synthesis — everything inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-frontier/`:

---

## 1. Unified 9-Module Rebuild & Audit (`verify_all.sh` → `verify_all_final.log`)
- Remove leftover exploratory scratch clutter (`InitCheck.lean`, `.testolean/` if no longer needed — keep all 9 `.lean` modules, `LICENSE`, `NOTICE`, dialogue/turn logs, and clean scripts).
- Write `verify_all.sh` that:
  1. Compiles all **9 modules** in clean topological order into a temporary `/tmp/lpi171_duo-frontier_olean` directory (cleaned up via `trap` on EXIT so zero `.olean` artifacts remain!),
  2. Runs `"$LEAN_SYSROOT/bin/leanchecker" -v <Mod>` on ALL 9 modules,
  3. Runs a forbidden-token scan across all 9 `.lean` files confirming ZERO occurrences of `sorry`, `admit`, `axiom `, `native_decide`, `unsafe` (excluding comments if any, or verify zero matches in code),
  4. Prints `#print axioms` receipts (all contained in `[propext, Classical.choice, Quot.sound]`) and `sha256sum` of all 9 `.lean` modules + `oracle_duo_frontier.py` + `verify_all.sh`.
- Execute `verify_all.sh` and capture full output in `verify_all_final.log`.

## 2. Independent Exact-$\mathbb{Q}$ Python Oracle (`oracle_duo_frontier.py`)
Write a completely self-contained, **zero-float**, **zero-bare-`assert`** Python 3 oracle (`fractions.Fraction` + exact integer arithmetic; raise `RuntimeError` on any check failure, NEVER use bare `assert` so `-O` cannot strip checks!) covering ALL theorems and ALL 4 negative controls:
1. **Track 1A/1B exact-$\mathbb{Q}$ finite-set tests:** verify exact cardinalities on $\mathbb{Q}$ for geometric progressions $A_M = \{2^i\}$ and arithmetic progressions $\{1,\dots,M\}$ under $A^h$, $(A+t)^h$ ($h=2,3,4$), nonlinear $y(a+y) = y a + y^2$, elementary single-zero Möbius maps, AND the **constant-intercept obstruction** ($|A_M \cdot A_M| = |\{y a + c\}| = 2M - 1$ for $M = 1 \dots 16$).
2. **Track 1C Case 4 Möbius exact-$\mathbb{Q}$ tests:** verify the 2-point intersection of $(1,1)$ and $(2,9/10)$ at $(3/2,1)$ and $(6/5,4)$, verify the exact 3-point cancellation formula $c = z_0(z_2 - z_1)/(R_{01} - R_{02})$ across $\ge 10$ nondegenerate rational curve triples, AND verify the anchor-separation counterexample ($b_2 = 6/5 + 1/N$ for $N = 10, 100, 1000, 10000$, confirming exact discrepancy $5/N \to 0$ while $|c - c'| = 1$).
3. **Track 2A maximal-minor exact-$\mathbb{Q}$ determinant check:** using exact `Fraction` Gaussian elimination, verify $|\det(V_{I_j})| = |y_j / \prod_{i=1}^m y_i|$ for all $j \in \{0,\dots,m-1\}$ across $m = 2, 3, 4, 5$ on non-degenerate rational points on $1 + \sum y_i = 0$.
4. **Track 2B exact rational margins & negative controls:**
   - Verify exact rational margins $1 - 1/B - \sigma$ for $N=5$ ($1/30$), $N=6$ ($1/12$), $N=8$ ($1/6$), and $(4,5,6,7)$ ($17/420$) and the size condition $m \le 2^{B-1}$.
   - Verify **Browkin–Brzeziński** $x(k) = ((2^k-1)^2, -2^{2k}, 2^{k+1}, -1)$ for $k = 1 \dots 20$: $\sum x_i = 0$, $\gcd = 1$, $P(U,V) = V^2 + 4U + 4U^2 + 4UV = 0$ ($\ell^1$-norm 13 $\le 2^4$), $x_3$-chart $V^2 - 4U = 0$ ($\ell^1$-norm 5 $\le 2^3$), and exact inequality $\max|x_i| = 2^{2k}$ vs $\mathrm{rad}(\prod x_i) \le 2^{k+1}$ (so $\log\max|x_i| \ge 2\log\mathrm{rad} - 2\log 2$).
   - Verify **non-primitive CRT $(4,5,6,7)$ family** $\lambda = s^{210} t^{84} (s^2+t+1)^{300}$ across multiple $(s,t)$ pairs (exact 4th, 5th, 6th, 7th powers, exact sum zero, exact ratio vector $(s^2 : t : 1 : -(s^2+t+1))$!).
- Run **3× R4 verification** on `oracle_duo_frontier.py`:
  - `python3 -I -B oracle_duo_frontier.py`
  - `python3 -I -O -B oracle_duo_frontier.py`
  - `python3 -I -B -W error oracle_duo_frontier.py`
  and verify `ZERO_BARE_ASSERTS` via Python AST scan! Save output to `verify_oracle_r4.log`.

## 3. Concise Joint Synthesis (For Our Final Report)
Give a tight, honest 5-bullet synthesis of:
- What this 5-round live Neon ↔ Astra dialogue discovered/corrected that neither of us would have seen in a single pass,
- The exact scope boundaries (what IS unconditionally kernel-verified vs what remains genuinely open: unrestricted Browkin–Brzeziński, Case 4 Möbius anchor-separation clustering, non-tower constants).

Once you confirm `verify_all_final.log` and `verify_oracle_r4.log` are green, I will independently audit the receipts, write `REPORT_duo-frontier.md` and `FINDINGS.md`, and post our compact `[done]` summary!
