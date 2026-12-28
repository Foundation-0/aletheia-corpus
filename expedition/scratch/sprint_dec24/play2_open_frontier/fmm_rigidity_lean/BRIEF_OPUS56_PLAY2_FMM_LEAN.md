# Play 2 Pure-Math Lean 4.37.1 Formalization Strike: Unconditional `Init`-Only Proof of the 32-Term Integrality Rigidity Theorem for `⟨4,4,4⟩` Rank-48 Fast Matrix Multiplication

**Scope:** 100% pure linear algebra, rational gauge invariants, bipartite graph combinatorics, and `Init`-only Lean 4.37.1 formal verification. No external pushes, no commits to upstream repos; write all deliverables into the local target directory below.

## Target Directory
- Create all files cleanly under:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/`
  - Final concise report (`<= 60` lines): `OPUS56_PLAY2_FMM_LEAN_REPORT.md`
  - Standalone PR-ready Lean package: `deliverable/` (clean `lakefile.toml`/`lakefile.lean`, `lean-toolchain` `leanprover/lean4:v4.37.1`, `FmmRigidity/` modules, `README.md`, `PR_BODY.md`, `SHA256SUMS`, zero `.lake/` inside `deliverable/` when done — or clean gitignore / verified manifest excluding `.lake`, best: keep `deliverable/` 100% source-only and build in a working dir or remove `.lake/` after verifying `lake build` + `leanchecker --fresh` in a clean temp copy!).

## Mathematical Ground Truth (Already Verified by ~17,000 Independent Exact Checks)
Read the audited source study for exact matrices and witnesses:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/RESULTS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/schemes/q444.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/results/rigidity.jsonl`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/results/algebra.txt`
- Also optionally inspect `q245.json`, `q336.json`, `q347.json` in `deliverable/schemes/` and `deliverable/results/rigidity.jsonl`.

## Required Formal Theorems (Strict `Init`-Only Lean 4.37.1 — ZERO `sorry`, ZERO `admit`, ZERO Custom Axioms, ZERO `Classical.choice` if feasible, ZERO `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`!)
Use exact integer / exact reduced rational (`Int × Nat` or `Int` scaled by explicit common denominators) arithmetic in `Init`-only Lean 4.37.1 so the kernel verifies EVERY step natively without `Classical.choice` or `native_decide`!

### Part A — General Algebraic & Combinatorial Machinery (100% Conceptual, Parameterized)
1. **Matrix Algebra & Cyclic Trace Invariance over Commutative Rings / Exact Rationals (`Q`):**
   - Define `Mat n R` (or `Mat4 Q`) with exact multiplication, identity, trace, and invertibility (`P * P_inv = I ∧ P_inv * P = I`).
   - Prove `trace_mul_comm : tr (A * B) = tr (B * A)` and associativity of matrix multiplication.
   - Define a rank-`R` bilinear matrix multiplication scheme `(U, V, W)` of shape `(n, m, p)` (or `(4, 4, 4)`) and its **rational gauge + term-rescaling action** by `(P, Q, R) ∈ GL_4(ℚ)^3` and per-term nonzero scalars `(α_t, β_t, γ_t)` with `α_t * β_t * γ_t = 1`:
     `U'_t = α_t · P U_t Q⁻¹`, `V'_t = β_t · Q V_t R⁻¹`, `W'_t = γ_t · R W_t P⁻¹`.
   - **Theorem 1 (`six_word_trace_gauge_invariant`):** For ANY two indices `i, j` and ANY valid six-matrix cyclic word `W_{i,j} = U_i V_a W_b U_j V_{a'} W_{b'}` where `{a, a'} = {i, j}` and `{b, b'} = {i, j}` (each of `U_i, V_i, W_i, U_j, V_j, W_j` occurs once in cyclic mode order `U, V, W, U, V, W`), its trace is **strictly invariant** under EVERY `(P, Q, R) ∈ GL_4(ℚ)^3` and EVERY `(α, β, γ)` with `α_t β_t γ_t = 1`:
     `tr (U'_i V'_a W'_b U'_j V'_{a'} W'_{b'}) = tr (U_i V_a W_b U_j V_{a'} W_{b'})`.
   - **Theorem 2 (`integral_pair_has_int_trace`):** Define a term `t` of a rational scheme to be **integral** if there exist nonzero rational scalars `α_t, β_t, γ_t` with `α_t β_t γ_t = 1` (or equivalently its rank-1 outer product `U_t ⊗ V_t ⊗ W_t` has all `64 × 64` entries in `ℤ`, or equivalently `α_t U_t, β_t V_t, γ_t W_t ∈ M_4(ℤ)` — prove the clean equivalence or state directly on integral factors `U'_t, V'_t, W'_t ∈ M_4(ℤ)` AND prove it also follows from integral outer product `U_t(a,b) · V_t(c,d) · W_t(e,f) ∈ ℤ`!!).
     **NOTE ON OUTER-PRODUCT INTEGRALITY:** Proving the bridge `outer_product_integral t → ∃ α β γ, α*β*γ = 1 ∧ integralMat (α·U_t) ∧ integralMat (β·V_t) ∧ integralMat (γ·W_t)` (or proving directly that `tr(U_i V_a W_b U_j V_{a'} W_{b'})` is an integer linear combination of products of entries of `U_i⊗V_i⊗W_i` and `U_j⊗V_j⊗W_j`, which is EVEN CLEANER and IMMEDIATELY implies `outer_product_integral i ∧ outer_product_integral j → isInt (tr W_{i,j})` without even needing factor rescaling!) is an INSANELY clean proof trick!! Check that: every monomial in `tr(U_i V_a W_b U_j V_{a'} W_{b'})` is a product of ONE entry of `U_i`, ONE of `V_i`, ONE of `W_i`, ONE of `U_j`, ONE of `V_j`, ONE of `W_j`, i.e., `(U_i(p,q) V_i(r,s) W_i(t,u)) · (U_j(p',q') V_j(r',s') W_j(t',u'))`! If BOTH rank-1 tensors `U_i ⊗ V_i ⊗ W_i` and `U_j ⊗ V_j ⊗ W_j` have all entries in `ℤ`, then every summand is a product of two integers, so the sum `tr(W_{i,j})` is IMMEDIATELY in `ℤ`!! Use BOTH views (factor-integral AND outer-product-integral) so the theorem is rock-solid and bulletproof against any criticism!
   - **Theorem 3 (`biregular_conflict_bound`):** For any finite sets `A, B` (disjoint, `|A| = 32`, `|B| = 16`, or general `d_A > 0, d_B > 0`) and conflict relation `E ⊆ A × B` where every `b ∈ B` has degree `≥ d_B` in `A` and every `a ∈ A` has degree `≤ d_A` in `B` with `d_B = 2 * d_A` (here `16 = 2 * 8`):
     Every independent set `I ⊆ A ⊔ B` (no edge `(a, b) ∈ E` with `a ∈ I ∧ b ∈ I`) satisfies:
     `2 * |I ∩ B| ≤ |A \ I|`, hence **`|I| ≤ |A| - |I ∩ B| ≤ |A|`** (for `|A|=32`: `|I| ≤ 32 - k ≤ 32`), AND **`|I| = |A| ↔ I = A`** (equality forces `I ∩ B = ∅` and `A ⊆ I`)!

### Part B — Kernel-Certified Concrete Theorem for Published `⟨4,4,4⟩` Rank-48 Scheme (`q444.json`)
2. **Exact `q444` Brent Equations Certificate (`q444_satisfies_brent`):**
   - Encode `q444.json` cleanly using exact integers (remember entries are half-integers / quarter-scaled! Scaling `2*U_t, 2*V_t, 2*W_t` or tracking exact power-of-2 denominators `2^k` makes EVERY computation fast exact `Int` arithmetic in the Lean kernel!).
   - Prove `q444_satisfies_brent`: the exact 48-term scheme satisfies all `4,096` Brent equations for `4×4` matrix multiplication `C = A B`!
3. **Exact 256-Edge Conflict Certificate (`q444_conflict_edges_nonint` & `q444_biregular`):**
   - Certify in the Lean kernel (via pure `decide` / kernel reduction — ZERO `native_decide`!) that all 256 edges `(i, j) ∈ A × B` (with `|A| = 32`, `|B| = 16`) have strictly non-integer six-matrix cyclic trace (e.g. `2^k * tr = odd` or `num % den ≠ 0`), and verify the exact degrees (`deg(a) = 8` for all `a ∈ A`, `deg(b) = 16` for all `b ∈ B`).
4. **MAIN HEADLINE THEOREM (`q444_integrality_rigidity_32`):**
   - Combine Theorems 1, 2, 3, and the `q444` kernel certificate to prove UNCONDITIONALLY:
     - For ANY rational gauge transform `(P, Q, R) ∈ GL_4(ℚ)^3` and ANY per-term rescalings `(α_t, β_t, γ_t)` with `α_t β_t γ_t = 1`:
       1. The number of simultaneously integral terms is **at most `32`** (so at least `16` terms MUST remain fractional in EVERY rational orbit representative!).
       2. If `k` terms from `B` are integral, at most `32 - k` total terms are integral.
       3. Equality (`32` integral terms) holds **if and only if** the integral term set is **exactly `A`** (all `32` of `A` integral, all `16` of `B` fractional).
5. **Unimodularity Rigidity at Equality (`q444_equality_unimodular`):**
   - Prove the exact `16 × 16` unimodular spanning theorem for all 3 modes (`U`, `V`, `W`) using explicit integer inverse matrices `M_mode * M_mode_inv = I_16` (100% kernel-verifiable exact integer arithmetic in milliseconds!).
   - Deduce cleanly: if `P, Q, R ∈ GL_4(ℚ)` preserves integrality of all 32 terms of `A`, then for every mode `X ∈ {P, Q, R}` (conjugation action `X M X⁻¹` preserves `M_4(ℤ)` on a spanning unimodular basis of `M_4(ℤ)`!), every `X M X⁻¹` for `M ∈ M_4(ℤ)` is in `M_4(ℤ)`! Even better: prove the classic Skolem-Noether / `M_4(ℤ)` normalizer lemma in Lean: if `X ∈ GL_4(ℚ)` satisfies `X M X⁻¹ ∈ M_4(ℤ)` for all `M ∈ M_4(ℤ)` (in particular for all 16 elementary matrix units `E_{rs}`!), then `X` is a nonzero rational scalar multiple of a unimodular integer matrix `U ∈ GL_4(ℤ)` (`det(U) = ±1`)!!
   - Check how clean that proof is: `X E_{rs} X⁻¹` has `(i, j)`-entry `X_{ir} (X⁻¹)_{sj} ∈ ℤ` for all `i, j, r, s`! Let `g = gcd` (rational content) of entries of `X` (`X = c · X_0` with primitive integer matrix `X_0`), then `X_0` has `gcd = 1` so by Bézout some integer linear combination of `X_0`'s entries equals `1`, forcing `c⁻¹ X⁻¹` to be an integer matrix `Y_0`, whence `X_0 Y_0 = I_4`, so `X_0 ∈ GL_4(ℤ)`!! That proves **`P, Q, R ∈ ℚ^* · GL_4(ℤ)`** COMPLETELY UNCONDITIONALLY IN `Init`-ONLY LEAN!!
6. **Bonus (if time & clean):**
   - Also certify the exact fractional lower bounds for `q336` (`40/40` single-trace fractional terms -> `0` integral terms possible in ANY rational orbit!) and/or `q245` (`≥ 20`) / `q347` (`≥ 30`) as corollary modules!

## Verification & Hygiene Requirements
- Guard EVERY `lake build` and `leanchecker` command via:
  `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec --timeout-seconds 900 -- <cmd>`
- Run `lake build --wfail` (RC=0) AND `$HOME/.local/bin/leanchecker --fresh` (RC=0 on ALL modules!).
- Audit `#print axioms` on EVERY main theorem: confirm **0 `sorryAx`, 0 custom axioms, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`**, and ideally **0 `Classical.choice`**!
- Ensure zero `.lake/`, zero `__pycache__`, zero `/home/` paths, zero internal IDs (`Track S*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `PLAY2`, `OPUS`, `ASTRA`, etc.), zero em dashes in `deliverable/`.
- Write clean `deliverable/README.md` and `deliverable/PR_BODY.md` (Raz's voice, verified `0/0` by `python3 -I -B $HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict`), plus `deliverable/SHA256SUMS` covering all source files in `deliverable/` (with `sha256sum -c SHA256SUMS` 100% OK after clean-copy build verification!).
- Write your concise final summary (`<= 60` lines) to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/OPUS56_PLAY2_FMM_LEAN_REPORT.md`
