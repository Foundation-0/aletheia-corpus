# Brief: `@g0-isp-pure-init` — Formalize Clean-Room Constructive Invariant Subspace & Non-Normal Shift Theory (`EXP-ISP-PURE-INIT`) in Pure-`Init` Lean 4.36.0

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and follow `AGENTS.md` Laws 2–5 and Rules 11, 20. (CPU-ONLY, ZERO GPU, ZERO GitHub pushes!)

## Mission & Law-4/Law-5 Discipline
- Read the `EXP-ISP-PURE-INIT` specification (`<=120L` slice) in `$HOME/Projects/expedition/scratch/PORTALS_364_366_RH_FORMAL_0212.md`.
- **CLEAN-ROOM + STRICT SCOPE:** Derive 100% clean-room Pure-`Init` Lean 4.36.0 (`0` Mathlib, `packages=[]`, `0` `Classical.choice`, Apache-2.0 clean headers) inside:
  `$HOME/Projects/expedition/track-s265-isp-pure-init/`
  Explicitly state Law-4 scope: constructive finite-dimensional & truncated/finitely-supported sequence-space (`c_00(Q)`) invariant-subspace, cyclic-vector, shift-lattice, and non-normal Krylov-obstruction theorems (do NOT claim Read/Enflo infinite-dimensional $\ell^2$ completeness without `Classical.choice` — prove exact constructive algebraic theorems and explicit counterexamples over `c_00(Q)` & `Mat_n(Q)`!).

## Required Pure-`Init` Lean 4.36.0 Modules
1. **`RatQ.lean`**: Compact exact rational arithmetic base (zero `Float`, zero `Classical.choice`).
2. **`InvariantSubspaceLattice.lean`**:
   - Define linear subspaces of `Vec n` (`Fin n -> RatQ`) closed under addition & scalar multiplication (with explicit spanning/basis or predicate-free matrix-column image / kernel representations so everything is constructive!).
   - Prove invariant-subspace lattice closure (`T(U) ⊆ U` and `T(V) ⊆ V` => `U ∩ V`, `U + V`, `ker(p(T))`, `im(p(T))`, and `U^⊥` for `T^⊤` are invariant!), exact **Lomonosov/Commutant Lemma** (if `S T = T S`, then `ker(S - λI)` and `im(S - λI)` are `T`-invariant!), and exact **Block-Triangular Reduction Equivalence** (`U` is `T`-invariant iff in a basis adapted to `U`, the lower-left off-diagonal block vanishes identically!).
   - Prove explicit non-trivial rational **Irreducible-Over-Q No-1D-Invariant-Subspace Obstruction** (e.g., 2D rotation/companion matrix `[[0, -1], [1, 0]]` has ZERO 1-dimensional rational invariant subspace over `Q`, proving base-field dependence of invariant subspaces constructively!).
3. **`CyclicKrylovObstruction.lean`**:
   - Constructive Krylov subspace `K_m(T, v) = span{v, Tv, ..., T^{m-1}v}` and exact **Cyclic-Vector Dichotomy**: `v` is cyclic for `T` iff the Krylov matrix `[v | Tv | ... | T^{n-1}v]` has nonzero determinant (explicit 2D/3D general theorem + exact Cayley-Hamilton / minimal-polynomial invariant-subspace witness when `det = 0`!).
   - Prove exact **Jordan / Nilpotent Unichain Invariant Lattice Theorem**: for a `3×3` nilpotent Jordan shift `J_3`, EVERY `J_3`-invariant subspace is strictly one of the `4` nested chain subspaces `{0} ⊂ span{e_0} ⊂ span{e_0, e_1} ⊂ Q^3` (complete lattice classification!) — showing exact collapse of non-normal invariant subspaces vs diagonalizable operators with exponentially many invariant subspaces (`2^n`)!
4. **`ShiftSequenceOperator.lean`**:
   - Constructive finitely-supported sequence space `SeqQ` (`Nat -> RatQ` with finite support bound `N`, representing `c_00(Q)` without `Classical.choice`), right shift `R`, left shift `L`, and weighted shift `W_w`.
   - Prove exact **Left-Inverse / Non-Invertibility Identity** (`L ∘ R = id`, `R ∘ L ≠ id`), exact **Right-Shift Non-Normality** (`[L, R] = P_0 ≠ 0`, exact rank-1 commutator projection onto coordinate `0`!), exact **Beurling-Type Tail Invariant Chain** (`T_k = {x | ∀ i < k, x_i = 0}` is strictly `R`-invariant and strictly descending `T_{k+1} ⊂ T_k` for all `k`!), and exact **Zero-Eigenvalue Obstruction** (`R` has NO nonzero finitely-supported eigenvector for any `λ ∈ Q`!).

## Hard Verifier & Lean 4.36.0 Gates (Bake In ALL R3/R2 Hardening from Day 1!)
- Live `/tmp` Lean 4.36.0 (`packages=[]`, `0` Mathlib, `lake build` RC=0 with `0` warnings, `VerifyAxioms.lean` RC=0 covering 100% of public decls + full-env `CoreM`/`Lean.collectAxioms` `0` forbidden `<= [propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`native_decide`/`ofReduceBool`/`trustCompiler` + live kernel-pinned milestone types!).
- Build `verify_isp_pure_init.py` (exact `int`/`Fraction`, zero `Float`, zero `ast.Div`/`ast.Pow`, zero `X-X=0`/`0==0` tautologies, zero expedition literals in verifier, `--standalone`/`--expedition`, full AST/lexer/JSON/`O_NOFOLLOW`/`fstat`/`dirfd` guards, `>=24` R5 controls!).
- Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check --test` bit-identical PASS + isolated `/tmp` standalone PASS (`0` internal IDs!) + `audit-check --scripts verify_isp_pure_init.py --lean-audit --allow-project-import ISPPureInit --strict-ancestors --safety-scan --include-host-hygiene` PASS (`0` findings)!
- Zero `.lake`/`__pycache__`/ELF/`/tmp` leftovers; append `verification/AUDIT_LOG.md`; close via `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with decl count, module SHAs, `3x -I` hash, standalone PASS, `audit-check PASS`) + `swarm_wait`.
