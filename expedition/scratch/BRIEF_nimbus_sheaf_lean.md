# Brief: `@g0-nimbus-sheaf-lean` — Formalize Clean-Room `NimbusVietaCollapse` + `CellularSheafNormality` + `StepanovWeilToy` in Pure-`Init` Lean 4.36.0

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and follow `AGENTS.md` Laws 2–5 and Rules 11, 20. (CPU-ONLY, ZERO GPU, ZERO GitHub pushes!)

## Mission & Clean-Room Law-5 Discipline
- Read the exact mathematical specifications (`<=120L` slices) from:
  - `$HOME/Projects/expedition/scratch/PORTALS_364_366_RH_FORMAL_0212.md` (`EXP-NIMBUS-VIETA-SYMMETRY` & `EXP-RH-STEPANOV-DET-TOY`)
  - `$HOME/Projects/expedition/scratch/PORTALS_367_372_HILBNET_TECH.md` (`EXP-P367-SHEAF-LEAN` & `EXP-P370-CAYLEY-SIMPLEX`)
- **CLEAN-ROOM LICENSE GUARD:** `abhi-iyer/nimbus` PDF is non-commercial; derive ALL theorems 100% clean-room from standard elementary-symmetric / Bernstein-Bézier simplex algebra and standard cellular sheaf / matrix algebra — ZERO copied code or verbatim prose!
- Build a clean standalone Pure-`Init` Lean 4.36.0 package (`0` Mathlib, `packages = []`, Apache-2.0 clean headers) inside:
  `$HOME/Projects/expedition/track-s264-nimbus-sheaf-lean/`

## Required 3 Pure-`Init` Lean 4.36.0 Theorem Modules (Plus Exact `RatQ` Base)
1. **`NimbusVietaCollapse.lean`** (`EXP-NIMBUS-VIETA-SYMMETRY`):
   - Define exact multinomial / degree-$r$ face Bézier simplex polynomials on $\Delta^{N-1}$ with shared degree-$r$ control point $P_r$ over exact rationals (`RatQ`, zero `Float`).
   - Prove the **Exact Vieta Collapse Theorem**: for $r \in \{1, 2, 3\}$ (and arbitrary $N$-simplex weight vectors $w_1 + \dots + w_N = 1$ / general $N$ via inductive recurrence for elementary symmetric polynomials $e_r(w)$!), the combinatorial face sum over all $\binom{N}{r}$ degree-$r$ faces collapses **identically** to $r^r \, e_r(w) \, P_r$ (and hence the $D=\{2, N-1, N\}$ / rank-$\le 3$ shared-control-point Bézier manifold is algebraically equivalent to a 3-term elementary-symmetric Vieta combination computable in $O(N)$!).
   - Prove exact strict non-linearity / curved-simplex witness (strictly nonzero curvature away from linear convex combinations on $\Delta^{N-1}$) AND boundary interpolation at vertices ($e_r(\mathbf{e}_i) = 0$ for $r \ge 2$).
2. **`CellularSheafNormality.lean`** (`EXP-P367-SHEAF-LEAN`):
   - Define exact rational cellular sheaf coboundary operators $B$ (with orthogonal/general restriction maps $F_{v \triangleleft e}$), symmetric sheaf Laplacian $\Delta = B^\top B$, and directed/non-symmetric transport operator $T$.
   - Prove:
     - **PSD & Exact Normality of Symmetric Sheaf Laplacians:** $\langle x, \Delta x \rangle = \|Bx\|^2 \ge 0$, $\Delta^\top = \Delta$, and exact zero commutator $[\Delta^\top, \Delta] = 0$ (hence exact zero Henrici non-normality $\eta_{\text{NN}}(\Delta) = 0$!).
     - **Directed Non-Normal Obstruction:** Construct explicit finite directed sheaf/transport operators $T$ with strictly positive commutator $\|T^\top T - T T^\top\|_F^2 > 0$ (and transient norm amplification $\|T x\|^2 > \rho(T)^2 \|x\|^2$ for nilpotent/Jordan shear blocks!), proving why undirected sheaf Laplacians cannot capture non-normal transformer dynamics.
     - **Circulant `SO(2)` / Holonomy Exactness:** Prove exact orthogonal preservation and flat vs non-flat cycle holonomy witness on $C_3$/$C_4$.
3. **`StepanovWeilToy.lean`** (`EXP-RH-STEPANOV-DET-TOY` — Law-4 STRICT SCOPE: finite algebraic model, ZERO overclaim of full RH!):
   - Formalize exact finite-dimensional Weil-type Gram / self-pairing quadratic forms $W(v) = \langle v, G v \rangle$ for $v = \mathbf{1}_A + c\,\mathbf{1}_B$ on finite inner-product spaces over `RatQ`.
   - Prove:
     - Exact 2×2 **Hodge-Index / Cauchy-Schwarz Determinant Equivalence**: $W(\mathbf{1}_A + c\,\mathbf{1}_B) \ge 0$ for all $c \in \mathbb{Q}$ iff $\langle \mathbf{1}_A, G\mathbf{1}_A \rangle \ge 0$, $\langle \mathbf{1}_B, G\mathbf{1}_B \rangle \ge 0$, and $\det\begin{pmatrix} a & b \\ b & d \end{pmatrix} = ad - b^2 \ge 0$!
     - **Exponent Amplification / Power-Tower Lemma:** Exact rational positivity & determinant monotonicity under tensor-power / Kronecker amplification $G^{\otimes k}$ (and strict witness showing indefinite signature $(1, n)$ / $(2, n)$ breaks naive single-vector positivity while auxiliary determinant minors isolate exact sign obstructions!).

## Hard Verifier & Lean 4.36.0 Gates (Bake In ALL R3/R2 Hardening from Day 1!)
- Live `/tmp` Lean 4.36.0 (`packages = []`, `0` Mathlib, `lake build` RC=0 with `0` warnings, `VerifyAxioms.lean` RC=0 covering 100% of public declarations + full-env `CoreM`/`Lean.collectAxioms` `0` forbidden: `<= [propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`native_decide`/`ofReduceBool`/`trustCompiler` + live kernel-pinned milestone types!).
- Build `verify_nimbus_sheaf.py` (exact `int`/`Fraction` 0-float!) with `--standalone`/`--expedition` modes, full AST bans (`sys.modules`/`ast.Div`/`math`/etc.), full Lean lexer (`interp_stack`, nested comments, bans `open`/`partial`/`scoped`/`local`/`mutual`/`variable`/`include`/`Classical`/unlisted `instance`/`#check`), `O_NOFOLLOW` + `fstat` + `try/finally` `dirfd` close, strict JSON (`pass is True`), and `>=24` R5 scientific + negative/tamper controls!
- Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check --test` bit-identical PASS + isolated `/tmp` standalone PASS (`0` internal IDs!) + `audit-check --scripts verify_nimbus_sheaf.py --lean-audit --allow-project-import NimbusSheaf --strict-ancestors --safety-scan --include-host-hygiene` PASS (`0` findings)!
- Zero `.lake`/`__pycache__`/ELF/`/tmp` leftovers; append `verification/AUDIT_LOG.md`; close via `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with decl count, module SHAs, `3x -I` hash, standalone PASS, `audit-check PASS`) + `swarm_wait`.
