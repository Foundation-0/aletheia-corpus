# Brief: `s212-lp-parity-lean` — Track S212 (`EXP-Q108c` + `EXP-Q108b`): Strongly-Polynomial LP (`D_+D_-=I` / Sparse Farkas) & Constructive Rational `ParityGamesInPtime` Oracle in Pure-`Init` Lean `4.36.0`

## Objective (Strictly CPU-Only, Zero GPU/PyTorch, Zero Claude)
Build an exact, audited, pure-`Init` Lean `4.36.0` (0-axiom, 0-sorry, ZERO `Classical.choice`) + pure-$\mathbb{Q}$ exact-rational verification track in `$HOME/Projects/expedition/track-s212-strongly-poly-lp-parity/` uniting **Bridge 2 & Bridge 3** of Wave-26 (`$HOME/Projects/expedition/scratch/WAVE26_UNIFIED_CONVERGENCE_MAP.md` & `WAVE26_CLUSTER_BC_HYPERSPHERE_MATH.md` — inspect via bounded `rg -n` + `<=120L` slices!):

### 3 Exact Mathematical Pillars to Formalize & Verify
1. **Strongly-Polynomial LP Primitives (`P287a` `openai/math` + `EXP-Q108b`, bridging `Foundation-0/quotient-lp-bounds`, `Track S204`, `aletheia`):**
   - Formalize exact **Reciprocal Scaling Invariance `D_+ D_- = I`**: given positive diagonal scalings $D_+ = \mathrm{diag}(d_i)$ and $D_- = \mathrm{diag}(1/d_i)$, prove exact primal/dual feasibility, complementarity, and Farkas infeasibility preservation under `(A, b, c) -> (D_+ A, D_+ b, c)` and column scaling `(A D_-, b, D_- c)` over exact rationals!
   - Formalize **Sparse Farkas Support & Carathéodory Reduction (`|supp(y)| <= rank(A) + 1`)**: prove exact infeasibility certification (`y >= 0`, `y^T A = 0`, `y^T b < 0` $\implies \nexists x, Ax = b \land x \ge 0$ / standard LP dichotomy) and constructive support-pruning reduction step eliminating strictly redundant rows via exact kernel null-vector cancellation (directly upgrading `S204` Farkas peeling & `quotient-lp-bounds` exact dual certs!).
   - Honestly log and verify the exact quantitative **Barrier Quarantine** ($D = (d+1)^6$ dimension wall noted in `WAVE26_CLUSTER_BC_HYPERSPHERE_MATH.md`) — zero overclaiming!
2. **Constructive Rational `ParityGamesInPtime` Oracle (`P287b` `nathanael-fijalkow/ParityGamesInPtime` + `EXP-Q108c`, bridging `Foundation-0/math0` & `Foundation-0/cave-expedition`):**
   - Extract and formalize in **pure-`Init` Lean `4.36.0` (ZERO `Classical.choice`, ZERO `Mathlib`!)** the exact constructive rational discounting & radius primitives from `P287b`:
     - Exact rational discount parameter $t = \frac{1}{8N}$ and value-radius bound $R = 4 (8N)^d$ (`N >= 1`, `d >= 1`), proving exact positivity, strict contraction (`1 - t < 1`), and finite-horizon separation bounds separating Even vs Odd winning regions!
     - Concrete exact `PriceGame` / Parity Game witness verification on non-trivial finite parity graphs (both Even-winning and Odd-winning small-cycle & coupled-priority graphs) via exact rational progress measures / Bellman fixed-point certificates (verified in pure-`Init` Lean `4.36.0` with `0` axioms!).
   - Pure-$\mathbb{Q}$ Python constructive solver & certificate checker verifying parity-game winning strategies + rational progress measures + Farkas dual LP witnesses with zero floats (`int` / `fractions.Fraction` only!).
3. **Cross-Pollination Bridge to `Foundation-0/quotient-lp-bounds` & `Foundation-0/cave-expedition`:**
   - Demonstrate exact constructive dual-certificate round-trip: a `quotient-lp-bounds` style 1-cochain Farkas infeasibility instance solved + support-pruned to `<= rank(A) + 1` AND a parity-game winning-strategy certificate checked purely rationally without floats or `Classical.choice`!

## Mandatory Verification Gates (Zero Compromise, Learning From S208/S209!)
1. Lock `PREREGISTRATION.md` first (with `gate_verification_scope`, kill gates `KG-1..KG-4`, R5 must-fail controls).
2. **Pure-`Init` Lean `4.36.0` (`StronglyPolyLPAndParity.lean` + `lakefile.toml`):**
   - Target `>= 16` substantive, non-vacuous zero-axiom theorems (`#print axioms` strictly `[]`, zero `sorry`, zero `Classical.choice`, zero `Mathlib`, zero `.lake` left behind!).
   - Verify via isolated tmp `lake build` + `leanchecker --fresh` + `VerifyAxioms.lean` `RC=0`!
3. **Exact Pure-$\mathbb{Q}$ Verifier (`verify_s212_exact.py`):**
   - Apply every hardened rule from `S208`/`S209`: stateful Lean lexer, `tomllib` manifest check, strict JSON typing (`type(a) is type(b)`), fail-closed `--check` & `--check --live-lean`, mode-conditional `STAGE1_REPORT.md` diff, `>= 15` R5 must-fail negative controls (broken `D_+ D_- != I`, non-negative `y^T b >= 0`, bogus parity strategy losing to odd-dominant cycle, invalid discount `t >= 1`, etc.), `--test` suite, `3x -I` bit-identical parity!
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate ...` targeting `100%` kill rate (`0` survived!) and `audit-check "$HOME/Projects/expedition/track-s212-strongly-poly-lp-parity" --safety-scan --include-host-hygiene` (NEVER `-I` on `audit-check`/`mutate`!).
4. Keep context `<320K` (`<=120L` slices, clean up tmp dirs).

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board containing:
- Lean theorem count (`N/N` pure-`Init` 0-axiom, `0 Classical.choice`, `leanchecker --fresh` + `VerifyAxioms RC=0`), Farkas pruning & ParityGames rational oracle results
- `R5` kill count, `aletheia mutate` kill %, `3x -I` SHA-256, `audit-check` status, and file paths/SHAs
- Immediately call `swarm_wait` in the same final turn.
