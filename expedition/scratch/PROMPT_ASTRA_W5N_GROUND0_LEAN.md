You are an autonomous frontier formal-verification mathematician executing a Pure-`Init` `[]`-axiom Lean `4.36.0` theorem wave for `Foundation-0/ground0`.

- **Local Workspace Setup:** Clone `Foundation-0/ground0` from the local cached mirror (or `git clone --no-hardlinks` from an existing local `ground0` checkout under `[REDACTED_SECRET:unix_home_path]/Projects/` — check `[REDACTED_SECRET:unix_home_path]/Projects/ground0` or `find [REDACTED_SECRET:unix_home_path]/Projects -maxdepth 2 -name "ground0*"` first; NEVER modify any existing checkout!) into `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5n-ground0-lean`, and create a fresh branch `feat/exact-cert-foundations-lean` from `origin/main` (or latest local `main`). **DO NOT push, DO NOT open a PR, DO NOT call `gh`.**
- **Lean Toolchain & Lock Discipline (MANDATORY):**
  - Inspect `lean-toolchain`, `lakefile.lean` / `lakefile.toml`, and existing modules + `ground0` registry/CI scripts first so your new module layout, `ground0` manifest/JSON registration (if used by the repo), and theorem hygiene match `Foundation-0/ground0` 100%!
  - **CRITICAL LOCK:** Wrap EVERY `lake build` and `leanchecker --fresh` command in:
    `flock -w 900 /tmp/astra_lean_pool.lock env LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 CUDA_VISIBLE_DEVICES="" ...`
  - **ZERO Mathlib / ZERO `Std` / ZERO axioms:** Pure Lean 4 `Init` only! EVERY public theorem MUST have literal `[]` axioms (NO `propext`, NO `Classical.choice`, NO `Quot.sound`, NO `Lean.ofReduceBool`, NO `Lean.trustCompiler`, NO `sorry`, NO `axiom`, NO `native_decide`).
  - **ZERO unused `Prop` binders** in any theorem statement (every hypothesis binder in every public theorem MUST actually be used in the proof or be structurally eliminated — inspect and audit 0 unused `Prop` hypotheses!).
  - **NEVER** run `leanchecker --help` (it has no `--help` flag). Verify the built modules with `$HOME/.local/bin/leanchecker --fresh <ModuleName>` (`RC=0`!) inside the `flock` lock!

### Mission — Build `ExactCertFoundations/` (`>= 120` Deep, Non-Trivial Pure-`Init` `[]`-Axiom Lean `4.36.0` Theorems!)
Formalize the exact algebraic backbone unifying our exact-certificate suites across **5 cohesive Pure-`Init` modules** (using clean exact integer/rational pairs `(num, den)` with `den > 0` or exact ring structures over `Int` so everything compiles axiom-free in `Init` with zero `Quot.sound` or `propext`!):

1. **`SymplecticCore.lean` — Exact $2\times 2$ & $4\times 4$ Symplectic Group, Bracket Invariance & Exact Integrators:**
   - Exact $2\times 2$ symplectic matrices over `Int` (`a*d - b*c = 1`, `J = [[0,1],[-1,0]]`): prove `Sᵀ J S = J ↔ det S = 1`, closure under multiplication, transpose, and explicit inverse `[[d,-b],[-c,a]]`, exact invariance of the symplectic 2-form `ω(S u, S v) = ω(u, v)`, exact trace-preservation under conjugation, and exact Cayley–Hamilton identity `S² - (tr S) S + I = 0`.
   - Exact $4\times 4$ block symplectic form `J₄ = [[0, I₂], [-I₂, 0]]`: prove `J₄ᵀ = -J₄`, `J₄² = -I₄`, block shear/scaling/symplectic-rotation closure in `Sp(4, ℤ)`, and exact symplectic bracket invariance on `ℤ⁴`.
   - **Exact Velocity Verlet & Implicit Midpoint Integrator Theorems:** prove over `Int` (cleared denominators) that the 1-step Velocity Verlet map `(q, p) ↦ (q + h p - h² k q / 2, ...)` and the 1-step rational Cayley/Midpoint map preserve the exact symplectic area `ω` identically AND preserve their exact discrete modified Hamiltonian `H_mod(q, p)` identically for ALL steps `n : Nat` (by induction on `n`!), plus prove explicit **Euler area growth** `ω(E u, E v) = (1 + h² ω₀²) ω(u, v)` showing Euler is strictly non-symplectic for `h ω₀ ≠ 0`!

2. **`UltrametricCore.lean` — Exact Non-Archimedean Valuations, Ultrametric Geometry & Contraction Uniqueness:**
   - Abstract exact valuation axioms on an arbitrary type (`v(x+y) ≥ min(v(x), v(y))`, `v(-x) = v(x)`, symmetry) + concrete integer $p$-adic valuation witness on `Int`:
   - Prove the **Strict-Equality Dichotomy** (`v(x) < v(y) → v(x+y) = v(x)` and symmetric case), the **Ultrametric Isosceles Triangle Theorem** (for any `x, y, z`, the two minimum pairwise valuations are equal — i.e., every non-Archimedean triangle is isosceles with longest sides equal!), **Ultrametric Ball Dichotomy** (any two ultrametric balls either are disjoint or one is contained in the other; every point inside a ball is its center!), and **Hensel Modular Lifting Uniqueness** (if `f(a) ≡ 0 (mod p^k)` and `gcd(f'(a), p) = 1`, the lifted root modulo `p^(2k)` is uniquely determined by the Newton step!).

3. **`TransportCouplingCore.lean` — Exact Kantorovich Weak Duality, Complementary Slackness & Lossless Speculative Decoding:**
   - Over exact `Int` finite sums (`Fin n` or `List` exact sums, avoiding `Quot.sound`!):
     - Prove **Kantorovich Weak Duality**: for any nonnegative transport plan `π` with marginals `a, b` and dual potentials `u, v` satisfying `u_i + v_j ≤ c_{ij}`, `∑ π_{ij} c_{ij} ≥ ∑ a_i u_i + ∑ b_j v_j`.
     - Prove **Complementary Slackness Optimality**: if `π_{ij} > 0 → u_i + v_j = c_{ij}`, then `∑ π_{ij} c_{ij} = ∑ a_i u_i + ∑ b_j v_j`, certifying global optimality over ALL feasible transport plans!
     - Prove **Maximal Coupling & Speculative Decoding Exact Losslessness**: over exact integer scaled distributions `p, q : Fin n → Int` (`∑ p_i = ∑ q_i = D > 0`, `p_i, q_i ≥ 0`), prove:
       1. `∑ min(p_i, q_i) + ∑ max(p_i - q_i, 0) = D`,
       2. `∑ max(p_i - q_i, 0) = ∑ max(q_i - p_i, 0)` (exact TV symmetry!),
       3. **Lossless Residual Acceptance Identity**: `min(p_i, q_i) + max(p_i - q_i, 0) = p_i` pointwise and in exact cleared-denominator form `(D - α) * p_i = (D - α) * min(p_i, q_i) + (D - α) * res_num_i` where `α = ∑ min(p_j, q_j)`, proving speculative decoding with residual resampling produces the **exact** target distribution `p` with `0` TV error!
       4. Prove **Wrong-Redraw Defect Identity**: redrawing from `p` instead of the residual gives exact pointwise bias `(D - α) * (p_i - q_i)`? (Verify exact algebraic formula: `min(p_i, q_i) + (1 - α/D) p_i - p_i = min(p_i, q_i) - (α/D) p_i`, which is nonzero whenever `p ≠ q` and `0 < α < D`!).

4. **`ContextualityInfoCore.lean` — Exact Mermin–Peres Magic Square, GHZ Parity Obstruction & Exact Algebraic Divergences:**
   - **Mermin–Peres `3×3` Magic Square Theorem (Pure-`Init` `[]`-axiom proof!):**
     - Define sign values `Sign := Bool` (or `Int` restricted to `{-1, +1}`). Prove that for ANY `3×3` grid `v : Fin 3 → Fin 3 → Int` with every entry in `{-1, +1}`, the product of all 3 row products EQUALS the product of all 3 column products (`∏_r (∏_c v r c) = ∏_c (∏_r v r c)`), hence it is **strictly impossible** for all 3 row products to be `+1` and column products to be `(+1, +1, -1)`!
     - Prove the exact **Tight Classical Bound `5/6`**: construct an explicit assignment satisfying `5` of the `6` parity equations AND prove no assignment satisfies `6/6`!
   - **Mermin 3-Qubit GHZ Local-Hidden-Variable Obstruction:**
     - Prove that for ANY `x₁, x₂, x₃, y₁, y₂, y₃ ∈ {-1, +1}`, `(x₁ x₂ x₃)(x₁ y₂ y₃)(y₁ x₂ y₃)(y₁ y₂ x₃) = +1 ≠ -1`, AND prove the exact classical Mermin-polynomial bound `|x₁ x₂ x₃ - x₁ y₂ y₃ - y₁ x₂ y₃ - y₁ y₂ x₃| ≤ 2` vs the quantum eigenvalue `4`!
   - **Bell–CHSH Classical Bound `|S| ≤ 2`:**
     - Prove for ANY `a₀, a₁, b₀, b₁ ∈ {-1, +1}` that `-2 ≤ a₀ b₀ + a₀ b₁ + a₁ b₀ - a₁ b₁ ≤ 2`, AND prove the exact algebraic **Tsirelson Sum-of-Squares identity** over `Int` / `ℤ[√2]` (`a + b√2` pairs with exact ring multiplication!): `4√2 - 2(A₀ B₀ + A₀ B₁ + A₁ B₀ - A₁ B₁) = ...` for commuting involutions (`A_i² = B_j² = 1`)!
   - **Exact Algebraic $\chi^2$-Divergence Nonnegativity & Data-Processing Contraction** (via Cauchy–Schwarz over `Int`!).

5. **`AttentionMonoidCore.lean` — Exact Online-Softmax / FlashAttention Monoid Associativity & Sharp KV-Eviction Error Bound:**
   - Define the exact rational/integer **Online-Softmax Accumulator Monoid** `(L, O)` (and max-shifted scaled monoid `(m, L, O)` over exact positive weights) and prove **exact associativity** `((a ⊕ b) ⊕ c) = (a ⊕ (b ⊕ c))`, **left/right identity**, and **arbitrary partition / tile-size invariance** by structural induction on list splits (`foldl` over arbitrary chunkings = unchunked sum)!
   - Prove **Exact RoPE `SO(2)` Orthogonality & Group Homomorphism** over `Int` (cleared rational-circle `(c, s)` with `c² + s² = d²`): norm preservation `‖R x‖² = d² ‖x‖²`, exact `R(a) R(b) = R(a+b)`, exact `R(a)ᵀ R(b) = R(b-a)` (relative-position invariance!), and exact additive `k`-bias linearity `R(u + b) = R(u) + R(b)`!
   - Prove the **Exact Closed-Form KV-Cache Eviction Perturbation Identity**: for exact weights `p_i ≥ 0` summing to `D`, evicted subset mass `E = ∑_{j∈Evict} p_j < D`, full numerator `O = ∑ p_i v_i`, kept numerator `O_S = ∑_{i∈Keep} p_i v_i`, prove identically over `Int`:
     `D * O_S - (D - E) * O = ∑_{j∈Evict} p_j * (O - D * v_j)`
     and derive the exact sharp magnitude bound `|D * O_S - (D - E) * O| ≤ E * max_{j∈Evict} |O - D * v_j|`!

### Verification, Registry & Hygiene Gates (100% Mandatory)
1. Inspect `Foundation-0/ground0` scripts/CI (e.g., axiom audit, unused-binder checker, manifest/registry check) and make sure your branch passes **EVERY** repo CI script cleanly!
2. Verify EVERY public theorem prints `depends on axioms: []` (zero axioms!) via an automated Lean check script, AND verify `0` unused `Prop` binders across all new modules.
3. Run `flock -w 900 /tmp/astra_lean_pool.lock env LEAN_NUM_THREADS=1 lake build` AND `flock -w 900 /tmp/astra_lean_pool.lock env LEAN_NUM_THREADS=1 $HOME/.local/bin/leanchecker --fresh <AllNewModules>` — MUST exit `RC=0`!
4. Keep peak RSS clean, NO absolute `/home/` paths in tracked files, NO internal wave/track IDs, clean `apros`-style README/docstrings, clean git commit on branch `feat/exact-cert-foundations-lean`.
5. **Final Receipt:** Write a compact (`<= 30` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5N_GROUND0_LEAN_DEC11.md` with repo path, branch, commit SHA, exact public theorem count (`[]` axioms), unused-binder count (`0`), `leanchecker --fresh` `RC=0` confirmation, list of modules & flagship theorems, and `ground0` CI script status.
