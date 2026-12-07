# Brief: `s218-mesanet-2dca-lean` — Track S218 (`EXP-Q104b`, Smith `4.5823`): Exact Pure-`Init` Lean `4.36.0` & Pure-$\mathbb{Q}$ Analysis of `MesaNet` CG (`fla-org` Bugs) & `2-DCA` Eckart-Young Rank Obstructions

## Objective (Strictly CPU-Only, Zero GPU/PyTorch, Zero Claude)
Execute **`EXP-Q104b`** (inspect `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` & `WAVE24_UNIFIED_CONVERGENCE_MAP.md` via `rg -n "EXP-Q104b|MesaNet|2-DCA"` + `<=120L` slices!) in `$HOME/Projects/expedition/track-s218-mesanet-2dca-lean/`:

### 3 Exact Mathematical & Systems Pillars to Formalize & Verify
1. **`MesaNet` Exact SPD Regularized System $(H_t + \Lambda)^{-1} q$ & Conjugate-Gradient Guarantees (Diagnosing `fla-org` Upstream Bugs!):**
   - Formalize exact SPD positivity (`x^T (H_t + \Lambda) x > 0` for $H_t = \sum k_i k_i^T \succeq 0$ and $\Lambda = \mathrm{diag}(\lambda_j) \succ 0$) over exact rationals (`int`/`Fraction` + Lean `4.36.0` pure-`Init`!), guaranteeing uniqueness & invertibility of $x^* = (H_t + \Lambda)^{-1} q$.
   - Formalize exact **Conjugate Gradient (`CG`)** $A$-orthogonality, residual orthogonality, finite-$n$ exact termination ($r_n = 0$ in $\le n$ steps over exact $\mathbb{Q}$!), and exact monotonic quadratic energy decrease $\phi(x_{k+1}) < \phi(x_k)$ whenever $r_k \neq 0$!
   - **Constructive `fla-org` Bug Witnesses (Law-2 Steelman + Exact Counterexamples):**
     1. **`fixed-30` / Early-Truncation Residual Floor:** Construct an explicit ill-conditioned SPD instance where fixed small-iteration CG without residual-norm stopping fails tolerance (`||r_k|| > tol`) vs exact adaptive convergence!
     2. **`BF16-store` / Symmetric-Drift & Loss-of-Orthogonality Witness:** Construct an explicit exact-vs-BF16-quantized state accumulation witness showing how BF16 storage of $H_t$ breaks SPD/symmetry or inflates condition number $\kappa(H_t + \Lambda)$ and causes CG residual stagnation/oscillation (and prove exact Cholesky/SPD guard catches it!).
     3. **`no-cap` / Condition-Number Blowup Without Spectral Floor $\lambda_{\min} > 0$:** Construct explicit zero-regularization singular $H_t$ witness (`det(H_t) = 0`) vs exact floor $\lambda_{\min} > 0$ capping $\kappa \le (\lambda_{\max} + \lambda_{\min}) / \lambda_{\min}$!
2. **`2-DCA` (Two-Dimensional / Bilinear Cross-Attention / Low-Rank) Exact Eckart-Young-Mirsky Rank Obstructions:**
   - Formalize exact Frobenius norm lower bound for rank-$r$ approximations of structured matrices ($I_n$, Vandermonde / block-diagonal / Hadamard-scaled attention matrices): `||M - B||_F^2 >= sum_{i=r+1}^n sigma_i^2` using exact rational orthogonal projections / singular-value-squared identities (e.g., exact integer orthogonal matrices & diagonal matrices where every eigenvalue is rational — zero floats, zero `Classical.choice`!).
   - Construct explicit rank-$r$ collapse obstructions proving where `2-DCA` / rank-$r$ attention compression is exact (`rank(M) <= r`) vs strictly loses exact Frobenius energy `>= (n - r) * c^2` on identity/orthogonal retrieval heads (`needle-in-a-haystack` exact retrieval barrier!).
3. **Cross-Pollination Bridge to `SiliQuant` / `HoloSphere` / `Weft`:**
   - Show exact connection between `MesaNet` regularized inverse $(H_t + \Lambda)^{-1}$ and `Track S207`'s `CUES` whitened projection $G C^{-1}$ / `S204` regularized peeling, plus exact bitwidth/BF16-storage floor for stateful recurrent KV/Hessian memory (`EXP-Q105b` prep!).

## Mandatory Verification Gates (Zero Compromise, Learning From S209/S212/S213!)
1. Lock `PREREGISTRATION.md` first (with `gate_verification_scope`, kill gates `KG-1..KG-4`, R5 must-fail controls).
2. **Pure-`Init` Lean `4.36.0` (`MesaNetAnd2DCA.lean` + `lakefile.toml`):**
   - Target `>= 18` substantive, non-vacuous zero-axiom theorems (`#print axioms` strictly `[]`, zero `sorry`, zero `Classical.choice`, zero `Mathlib`, zero `.lake` left behind!).
   - Apply EVERY hardened lesson from `S212`/`S213` R2: zero filler/tautology theorems, exact theorem-set parity, live isolated `lake build` + `leanchecker --fresh` + `VerifyAxioms.lean` `RC=0`!
3. **Exact Pure-$\mathbb{Q}$ Verifier (`verify_s218_exact.py`):**
   - Full hardened verifier from Day 1: recursive AST checker closing `AnnAssign`/`NamedExpr`/`Subscript`/`Fraction.__new__`/dunders/`AST_DUP_DEF`/`importlib`/`builtins`, stateful Lean lexer (`r#"..."#`/char/interpolated strings/banned tokens), `tomllib` manifest parser, strict `type(x) is int` (zero `bool`-as-`int`!), default `--check` = `live_lean` (`--static-lean` explicit scope check), mode-conditional `STAGE1_REPORT.md` diff, `>= 20` deep semantic R5 must-fail controls (ZERO self-throws!), `--test` unit suite, `3x -I` bit-identical parity!
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate ...` targeting `100%` kill rate (`0` survived!) and `audit-check "$HOME/Projects/expedition/track-s218-mesanet-2dca-lean" --safety-scan --include-host-hygiene --lean-audit --allow-project-import MesaNetAnd2DCA` (NEVER `-I` on `audit-check`/`mutate`!).
4. Keep context `<320K`.

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board containing:
- Lean theorem count (`N/N` pure-`Init` 0-axiom, `leanchecker --fresh` + `VerifyAxioms RC=0`), `MesaNet` CG & `fla-org` bug witnesses + `2-DCA` Eckart-Young exact bounds
- `R5` kill count, `aletheia mutate` kill %, `3x -I` SHA-256, `audit-check` status, and file paths/SHAs
- Immediately call `swarm_wait` in the same final turn.
