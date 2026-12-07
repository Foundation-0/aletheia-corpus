# Independent Blinded Technical Audit — `GLGaugeTheory` (Pure-`Init` Lean 4.36.0) & Exact-Q Verifier

**Audit Verdict: `NEEDS-FIX`** — **P0: 0 | P1: 2 | P2: 12**

**Headline outcome: STANDS.** The Stage-1 scientific claim (`overall_pass: true`, `N0`, 315/315 decls ≤ `[propext, Quot.sound]`) is *not* falsified by anything I found. All 220 theorem statements are mathematically sound, non-vacuous, and honestly scoped; every exact-Q oracle number I could re-derive by hand reproduced **exactly**. The two P1s are verifier gate-semantics and packaging defects, not mathematics.

**Method constraint honored:** single reviewer, `read_file`/`grep_search`/`glob` only. **Zero shell commands, zero Python, zero writes/edits.** Consequently I could **not** recompute SHA-256, could **not** run `lake build`/`#print axioms`, and could **not** confirm `ast_nodes_scanned: 15858`. Those four items are marked *unverified-by-construction* below rather than asserted.

---

## 1. Coverage Manifest

All **12 files / 7,984 lines / 26 slices**, each ≤450 lines, contiguous, no gaps, no truncation.

| File | Slices read (1-based) | Lines | Status |
| :--- | :--- | ---: | :--- |
| `STAGE1_REPORT.md` | 1–69 | 69 | ✅ |
| `STAGE1_VERDICT.json` | 1–186 | 186 | ✅ |
| `lean/lean-toolchain` | 1–1 | 1 | ✅ |
| `lean/lakefile.toml` | 1–7 | 7 | ✅ |
| `lean/lake-manifest.json` | 1–6 | 6 | ✅ |
| `lean/GLGaugeTheory.lean` | 1–7 | 7 | ✅ |
| `lean/VerifyAxioms.lean` | 1–332 | 332 | ✅ |
| `lean/GLGaugeTheory/FieldQ.lean` | 1–435, 436–870, 871–1305, 1306–1734 | 1,734 | ✅ |
| `…/BilinearGLGaugeObstruction.lean` | 1–400, 401–800, 801–1197 | 1,197 | ✅ |
| `…/HankelRankLowerBound.lean` | 1–350, 351–700, 701–956 | 956 | ✅ |
| `…/KroneckerWalshSpectral.lean` | 1–400, 401–800, 801–1200, 1201–1556 | 1,556 | ✅ |
| `verify_gl_gauge.py` | 1–400, 401–800, 801–1200, 1201–1600, 1601–1933 | 1,933 | ✅ |

*Tooling note (not a defect):* `read_file` reports `N+1` total lines per file (trailing-newline artifact), uniformly across all 12. Manifest counts are the `wc -l` convention and are correct.

### Count / SHA consistency — independently recomputed by grep

| Claim | Source of truth | My independent count | Result |
| :--- | :--- | :--- | :---: |
| `total_explicit_decls: 315` | `^theorem ` = **220**; `^(def\|abbrev\|structure\|inductive) ` = **95** | 220 + 95 = **315** | ✅ |
| `total_theorems: 220` | grep `^theorem ` across 4 modules | **220** | ✅ |
| `VerifyAxioms.lean` 1-to-1 | grep `^#print axioms ` | **315** (exact match) | ✅ |
| FieldQ `169 / 127` | 42 non-theorem (enumerated) + 127 | **169 / 127** | ✅ |
| Bilinear `37 / 22` | 15 non-theorem + 22 | **37 / 22** | ✅ |
| Hankel `40 / 26` | 14 non-theorem + 26 | **40 / 26** | ✅ |
| Kronecker `69 / 45` | 24 non-theorem + 45 | **69 / 45** | ✅ |
| `core_theorems_verified_count: 44` | `EXPECTED_CORE_THEOREMS` tuple, `verify_gl_gauge.py:46–91` | **44**, all present in modules | ✅ |
| `lean_files_count: 6` | glob | **6** | ✅ |
| `manifest_packages_count: 0` | `lake-manifest.json:3` `"packages": []` | **0** | ✅ |
| Lakefile keys `{defaultTargets,globs,lean_lib,name,version}` | `lakefile.toml:1–7` | exact set | ✅ |
| Toolchain `leanprover/lean4:v4.36.0` | `lean-toolchain:1` | exact | ✅ |
| `source_files_checked: 10` | 1 `.py` + 9 `lean/` files | **10** | ✅ |
| Live split `185+23+1+106` | `STAGE1_VERDICT.json:88–91` | = **315** (self-consistent) | ⚠ arithmetic ✅, distribution **unverifiable without Lean** |
| Report ↔ verdict SHA ledger (10 entries) + payload + 2 anchors | `STAGE1_REPORT.md:11–14, 60–69` vs `STAGE1_VERDICT.json:158–186` | byte-identical strings | ✅ |
| Actual SHA-256 digests; `ast_nodes_scanned: 15858`; `lake_build_rc/verify_axioms_rc = 0` | — | **NOT VERIFIABLE** under no-execution rule | ⛔ disclosed |

**Forbidden-token sweep (code, not comments):** grep for `sorry|admit|native_decide|set_option|Classical.choice|ofReduceBool|trustCompiler|^axiom |^instance |^open |^variable ` across all 4 modules → **10 hits, all inside `--`/`/- -/` comments** (`FieldQ.lean:4,13,586,822,876`; `Bilinear…:5`; `Hankel…:5,27,185`; `Kronecker…:5`). **Zero in code.** ✅
**Leak sweep:** `/home/`, `/Users/`, `backward(` across `src/` → **0 matches**. ✅

### Independent exact-Q re-derivations (by hand, no execution)

| Oracle value | My recomputation | Result |
| :--- | :--- | :---: |
| `parseval_exact_energy = 40840` | Σsig² per row x=0..3: 560 + 4932 + 12720 + 22628 = **40840** | ✅ exact |
| `thm5_zero_eigenvalue… = 26` | k=0:4, k=1:7, k=2:7, k=3:8 → **26** | ✅ exact (but see **P2-09**) |
| `scaled_o2_procrustes_tight_min = 9` | R=I (t=0,sign=+1), s=5/2 → 2·(9/4+9/4) = **9** = (4−1)²; attained ⇒ factor 2 **tight** | ✅ exact |
| `o2_grid_samples_checked = 144` | 9 t-values × 2 signs × 8 s-values = **144** | ✅ |
| `R5_S2 = 65025/256` | (16 − 1/16)² = (255/16)² = **65025/256** | ✅ exact |
| `R5_S4 = −2` | 121/4 + 0 + 9/2 + 9/4 = 37; 37 − 39 = **−2** | ✅ exact |
| `orthogonal_pairs = 1024`, `dim = 32`, `eigenmodes = 32` | 32², 4·2³, 4·8 | ✅ |
| `iso flip ['1','4'] → ['16','4']`; `W3 err 4`, `e1ᵀM3e1 = −1` | diag(4,1) pullback; ‖diag(0,−2)‖²=4 | ✅ |
| Hankel ranks 3, 5, 4, 8, 12; `R5_S3` rank 1 | Vandermonde/periodic-partner/direct-sum arguments | ✅ |
| `fourier4_parseval_int` identity | tested v=(1,0,0,0),(1,1,1,1),(1,2,3,4) → 4, 16, 120 both sides | ✅ |

---

## 2. Per-Module Mathematical Audit

### 2.1 `FieldQ.lean` — 169 decls / 127 theorems — **SOUND**

| Declaration / group | Line | Assessment |
| :--- | ---: | :--- |
| `OrderedCharZeroField` (15 axioms) | 14–37 | ✅ Minimal, consistent. `inv` unconstrained at 0 (standard); `lt_total` gives constructive trichotomy; `zero_lt_one`+`lt_mul_pos`+`lt_add_left` yield char-0. No `div` field — `sub`/`le` derived. |
| `eq_or_ne_zero`, `ofNat_pos/ne_zero`, `two_pos`, `pow_two_pos/ne_zero` | 156, 388–401, 439–447 | ✅ Decidable equality derived from order, **not** `Classical.em`. `d=0` case of `pow_two_pos` returns `zero_lt_one` (2⁰=1) — correct. |
| `sq_le_one_bounds`, `neg_le_neg_of_le` | 180–190, 350–368 | ✅ **Hand-traced both `rw` chains.** `lt_add_right a b c` yields `lt (add a c) (add b c)`; LHS `add zero one → one` via `zero_add`. Both close correctly (I initially mis-derived these and re-verified). |
| `two_sq_sum_identity` / `two_sq_sum_ge_diff_sq` | 449–578 | ✅ 2((t−a)²+(t−b)²) = (a−b)² + (2t−a−b)²; expanded both sides independently — exact. This is the engine of the Procrustes bound. |
| `QFrac` + `eqv_refl/symm/trans` | 590–622 | ✅ `hden : 0 < den` enforced structurally; `eqv_trans` cancels via `Int.eq_of_mul_eq_mul_right` with `den ≠ 0`. No choice. |
| `QFrac.inv` | 637–641 | ✅ **`inv 0 = 0` is a constructive convention, not `Classical.choice`.** `ofNat 0 → zero`, `ofNat (k+1) → ⟨den,k+1⟩`, `negSucc k → ⟨−den,k+1⟩`. All 3 branches correct. |
| `QFrac.inv_resp` (9 sign cases) | 683–759 | ✅ Exhaustive `ofNat/negSucc × ofNat/negSucc`; mixed-sign cases discharged by strict sign contradiction. Correct. |
| `QRat := Quot QFrac.eqv`; `qrat_exact` | 823, 828–836 | ✅ **Soundness proved constructively** via `Quot.lift` into `Prop` + `propext`. No `Quot.exact` (Mathlib), no choice. |
| `QRat.add/mul/lt` respectfulness | 841–874 | ✅ `funext` + `Quot.ind` + `Quot.sound`/`propext`. Correct two-sided lifting. |
| `qField` (all 15 fields) | 877–1129 | ✅ Each proved by `Quot.ind` + integer arithmetic. `mul_inv_cancel` derives `a.num ≠ 0` from `x ≠ 0` constructively. Satisfiability witness genuine. |
| `finSum` algebra (congr/zero/add/smul/neg/sub/const/nonneg/le/ge_term/ge_two_terms/swap) | 1179–1327 | ✅ `Fin 0` bases use `Fin.elim0` (correct, not `sorry`). `ge_two_terms` needs `p ≠ q` — all 4 index cases covered incl. the `p=q=last` contradiction. |
| `kronDelta`, `finSum_kronDelta_left/right` | 1329–1417 | ✅ `Nat.decEq`-based (computable). `n=0` base via `Fin.elim0`. |
| `Mat`, `matMul_assoc`, `matTranspose_mul`, id/sub/scale laws | 1439–1592 | ✅ Associativity via `finSum_swap`; all index types check. |
| `HasOrthonormalCols` / `IsOrthogonal` / `IsInvertiblePair` | 1471–1481 | ✅ Two-sided for square; `IsInvertiblePair` requires both `A Ainv = I` and `Ainv A = I`. `d=0` vacuous-but-true (harmless). |
| `frobSq_orth_left` / `frobSq_orth_right` | 1594, 1649 | ✅ Full expansion + `finSum_swap` + delta collapse. `d=0` gives 0=0 (correct). Right version via transpose — valid. |
| `orth_diag_entry_bounds` | 1726–1733 | ✅ Uses only column-orthonormality: `R_kk² ≤ Σ_m R_mk² = 1` ⇒ `−1 ≤ R_kk ≤ 1`. Correct and minimal. |

**Vacuity/degeneracy:** none found. No theorem has conclusion `True`; no impossible hypothesis; `n=0`/`d=0` bases are all legitimately handled.

### 2.2 `BilinearGLGaugeObstruction.lean` — 37 decls / 22 theorems — **SOUND**

| Theorem | Line | Assessment |
| :--- | ---: | :--- |
| `bilinearReadout_eq_matrixForm` | 26 | ✅ `xᵀ(WW'ᵀ)y = (Wᵀx)·(W'ᵀy)`; triple-sum interchange correct. |
| `gl_dual_factorization_invariant` | 67 | ✅ `(WA)(W'A⁻ᵀ)ᵀ = W A Ainv W'ᵀ = WW'ᵀ` using `hinv.1`. **Exact, no scaling slack.** |
| `gl_dual_bilinear_readout_invariant` | 98 | ✅ Lifts matrix identity through the bilinear form for all `x,y`. |
| `gl_left_dual_bilinear_invariant` | 114 | ✅ `(AU)ᵀ(A⁻ᵀV) = Uᵀ(Ainv A)ᵀV = UᵀV` using `hinv.2`; `htr` correctly uses `kronDelta_symm`. Both conjuncts proved. |
| `symmetric_gram_psd` | 174 | ✅ Symmetry + `sqNorm_nonneg`. `x=0` gives 0≤0 (trivial instance of a universal claim, not vacuity). |
| `asymmetric_indefinite_not_gram` | 189 | ✅ Negative quadratic mode ⇒ **no** `UUᵀ=M` in **any** dimension `k`. Hypothesis satisfiable (witness supplies it). Actually more general than its name (needs only indefiniteness, not asymmetry) — harmless strengthening. |
| `balanced_diag_gauge_iff_orthogonal` | 210 | ✅ Genuine **iff**. `x²=x⁻² ⇒ x⁴=1 ⇒ (x²−1)(x²+1)=0` with `x²+1>0` ⇒ `x²=1`. For diagonal `A`, entrywise condition ⟺ `AᵀA=A⁻¹A⁻ᵀ`. `hne` required and used. |
| `scaled_orth_diag_col_expansion` | 290 | ✅ col-k error `= s² + σ_k² − 2sσ_k R_kk`. Verified expansion. |
| `…_col_ge_sub_sq_nonneg` / `…_nonpos` | 357 / 390 | ✅ `s≥0` uses `R_kk≤1`; `s≤0` reduces via `−R` (still orthonormal) and `−s`. Both sign branches covered — **no gap at `s=0`** (handled separately at 476). |
| `unscaled_orth_procrustes_diag_lower_bound` | 434 | ✅ `Σ_k(1−σ_k)² ≤ ‖R−diag σ‖²`. Uses only `HasOrthonormalCols` (weaker than prose's `O(d)`) — strengthening. |
| `scaled_orth_procrustes_diag_lower_bound` | 452 | ✅ `(σ_p−σ_q)² ≤ 2‖sR−diag σ‖²` for **any** `s`, `p≠q`, `σ≥0`. Three-way `lt_total s 0` split. **Factor 2 tight** (min 9 attained). |
| `scaled_orth_procrustes_svd_obstruction` | 493 | ✅ **SVD existence is NOT assumed unconditionally.** `U,V,σ` are explicit parameters with `IsOrthogonal`/`σ≥0` hypotheses and `A := U diag(σ) Vᵀ` is *defined* from them. Strips `W` (orthonormal cols), conjugates by `Uᵀ`/`V`, `R' = UᵀRV ∈ O(d)`. Prose "lifted to SVD-factored gauges" is **accurate**. |
| `scaled_orth_procrustes_strictly_positive` | 594 | ✅ `σ_p≠σ_q ⇒ 0 < ‖sR−D‖²`; cancels 2 via `inv_pos_of_pos` + `inv_mul_cancel`. Correct. |
| `oblique_quotient_zero_error` / `whitened_procrustes_zero_error` | 613 / 631 | ✅ `(WA)A⁻¹=W`; `(W D_X)(D_X⁻¹R₀D_Y) = W R₀ D_Y`. Exact zero, no orthonormality needed. |
| `readoutPullbackSqDist_gl_gauge_invariant` | 682 | ✅ Invariance for **all** `(u,v)` via transposed `gl_dual_factorization_invariant`. |
| `isoSqDist_orth_right_invariant` | 765 | ✅ `W↦WR` leaves all isotropic distances fixed even with `W'` unrotated. |
| `isotropic_nn_inversion_under_gl_gauge` | 854 | ✅ Mathematically correct: `α,β,r₁,r₂>0`, `r₁<r₂`, `βr₂<αr₁` ⇒ readout+pullback invariant, 1-NN strictly flips. ⚠ **Formal content is 1-NN, one query, two candidates — not general mKNN** (see **P2-07**). |
| `isotropic_vs_readout_separation_witness_q` | 991 | ✅ All 5 conjuncts genuine: `A=diag(4,1)`, bound 9, oblique 0, flip 1→4 / 16→4, `W3` iso-identical but readout err 4 and `e1ᵀM3e1=−1` ⇒ not Gram. Non-vacuous. |

### 2.3 `HankelRankLowerBound.lean` — 40 decls / 26 theorems — **SOUND**

| Theorem | Line | Assessment |
| :--- | ---: | :--- |
| `RowsLinearlyIndependent` / `HasFactorizationOfDim` | 17 / 23 | ✅ Standard, non-degenerate definitions (`∃ L R, H = LRᵀ`). |
| `fin_exists_or_forall_zero` | 29 | ✅ Constructive `Prop` dichotomy by recursion on `m`; `m=0` via `Fin.elim0`. **0 `Classical.choice`.** |
| `skipIdx*`, `finSum_split_at`, `liftPivotVec*` | 54–186 | ✅ All index edge cases (`p=last`, `p<last`, `i.val+1` bounds) explicitly discharged with `omega`. |
| `exists_nontrivial_left_kernel_of_gt` | 188 | ✅ **Constructive rank-nullity.** `d=0` base: `c ≡ 1`, needs `0<m` from `hm` ✓. Pivot branch: Gaussian elimination on last column with `inv piv`, `piv≠0` from dichotomy. Zero-column branch: drops column, `d<m'+1`. Non-vacuous, no choice. |
| `hankel_factor_rank_lower_bound` | 291 | ✅ `m ≤ d` by `Nat.decLe` case split + kernel vector contradiction. `m=0` trivially true. Indexing correct. |
| `vandermonde_rows_linearly_independent` | 335 | ✅ Shift-elimination `c'_r = c_r(x_r−x_m)`; `m=0` via `Fin.elim0`; last coefficient recovered from column `j=0`. Arbitrary `m`. |
| `polyEval_eq_finSum`, `polyDeflate_spec`, `polyDeflate_zero_imp` | 416, 451, 487 | ✅ Horner ↔ `finSum`; synthetic division `P(x)−P(r) = (x−r)Q(x)`; `m=0` bases correct. |
| `poly_zero_of_distinct_roots` | 520 | ✅ Degree `<m` vanishing at `m` distinct nodes ⇒ all coeffs 0. Uses `x_j≠r₀` from `PairwiseDistinct`. |
| `expHankel_rows_linearly_independent` / `expHankel_dim_lower_bound` | 557 / 604 | ✅ `H = Vᵀ diag(w) V` argument; `hw : ∀r, w_r≠0` and `hdist` both **required and used** ⇒ `m≤d`. Zero-weight degeneracy correctly excluded. |
| `repeated_node_hankel_rank_one` | 615 | ⚠ Proves `HasFactorizationOfDim … 1` = rank **≤ 1**, not "exact rank-1" (rank 0 if `Σw=0`). See **P2-08**. Construction `(Σw)λ^i · λ^j` is correct. |
| `periodic_mod_zero_iff`, `periodicPartner` | 643, 640 | ✅ Involution `(P−(P−i)%P)%P = i`; `j=0` and `j=k+1` cases split; `q=1` forced from `i+j<2P`. `hP : 0<P` **required** — `P=0` correctly excluded. |
| `periodicHankel_rows_linearly_independent` / `…_dim_lower_bound` | 686 / 731 | ✅ Each row has exactly one 1 at `partner(i)` ⇒ `c_i=0`. `P≤d`. |
| `blockDiag_rows_linearly_independent` / `…_dim_lower_bound` | 765 / 885 | ✅ Both off-diagonal blocks vanish; `finSum_append` splits correctly; `m1+m2 ≤ d`. |
| `trivial_dim_m_factorization` | 894 | ✅ Matching upper bound `d=m` via `L=I, R=Hᵀ` — makes the lower bounds **sharp**, not one-sided. |
| `hankel_rank_witness_q` | 918 | ✅ `d<3 ⇒ ¬fac`, `d=3` fac; `d<12 ⇒ ¬fac`, `d=12` fac; repeated-node `d=1`. `hdist3` all 9 pairs explicit. Non-vacuous. |

### 2.4 `KroneckerWalshSpectral.lean` — 69 decls / 45 theorems — **SOUND**

| Theorem | Line | Assessment |
| :--- | ---: | :--- |
| `Cube`, `consBit_eta`, `tailBit_consBit`, `cubeSum*` | 16–129 | ✅ **`d=0` correct**: `Cube 0` is a singleton, `cubeSum F 0 f = f (Fin.elim0)`. `cubeSum_const` gives `2^d·c` with `2⁰=1` ✓. |
| `cubeEq_true_imp_eq`, `cubeDelta*`, `cubeSum_cubeDelta` | 186, 214–306 | ✅ Computable `Bool` equality → propositional equality by induction; delta sifting correct at `d=0`. |
| `walshChar_sq_eq_one`, `walshChar_symm` | 322, 337 | ✅ `ψ_S(a)²=1`, `ψ_S(a)=ψ_a(S)`. |
| `walshChar_orthogonality` | 359 | ✅ `Σ_a ψ_S ψ_T = 2^d δ_{S,T}`. All 4 leading-bit cases; `d=0` base `1·1 = 1·1` ✓. **Scaling convention consistent (unnormalized).** |
| `walsh_inversion` | 512 | ✅ `Σ_S ĝ(S)ψ_S(x) = 2^d g(x)` — matches the unnormalized forward transform. |
| `walsh_parseval` | 539 | ✅ `Σ_S ĝ(S)² = 2^d Σ_a g(a)²`. Correct `2^d` (not `2^{2d}`) — consistent with inversion. |
| `binary_spin_factorization` | 577 | ✅ `α=(v₊+v₋)/2`, `β=(v₊−v₋)/2`; all 4 `Bool` pairs; uses `inv_mul_cancel 2` with `2≠0`. Exact. |
| `walshChar_empty` / `walshChar_singleton` | 634 / 645 | ✅ `ψ_∅=1`, `ψ_{r}(a)=bitSign(a_r)`; `d=0` singleton case via `Fin.elim0`. |
| `jAttr_walsh_eigenvalue` | 697 | ✅ `Σ_b ψ_S(b) = 2^d δ_{S,∅} ψ_S(a)` (ψ_∅(a)=1 makes RHS consistent). |
| `kAttr_walsh_eigenvalue` | 717 | ✅ Eigenvalue `2^d Σ_r β_r δ_{S,{r}}`. |
| `kAttr_walsh_singleton_eigenvalue` | 761 | ✅ `2^d β_r`; injectivity of `r ↦ cubeSingleton d r` proved via `congrFun … r`. |
| `kAttr_walsh_nonsingleton_zero` | 798 | ✅ `|S|≠1 ⇒ 0`. `d=0`: hypothesis vacuous but `kAttrOp = finSum 0 = 0` ⇒ conclusion still true. Consistent. |
| `IsOrthogonalBasis` / `SatisfiesParseval` | 826 / 831 | ⚠ Neither requires `normSq k ≠ 0`; docstring at 872 claims "nonzero squared norms". See **P2-10**. Concrete nondegeneracy *is* proved (`fourier4_normSq_ne_zero:1151`). |
| `kronecker_fourier_walsh_orthogonality` | 840 | ✅ `(normSq_k·2^d)·δ_kl·δ_ST`. Correct Kronecker factorization. |
| `kronecker_fourier_walsh_parseval` | 875 | ✅ Reduces to Walsh-Parseval on `g_k(a)=Σ_x f(x,a)Φ_k(x)` then `hparse`. Only `2^d≠0` needed (proved). Sound. |
| `portal362_thm5_kronecker_pmi_eigenbasis` | 960 | ✅ **Eigenvalue formula independently re-derived**: `2^d λ_k δ_{S,∅} + N·2^d δ_{k,0}Σ_rβ_rδ_{S,{r}} + A₀N·2^d δ_{k,0}δ_{S,∅}` — matches term-for-term. `hN:0<N` required for `⟨0,hN⟩`. ⚠ Name says "eigenbasis" but hypotheses give only eigenvectors (see **P2-10**). No symmetry/circulant assumption on `Kt` — correctly general. |
| `fourier4_orthogonal` | 1160 | ✅ All 16 `(k,l)` pairs explicit; norms `[4,2,2,4]` verified by hand. |
| `fourier4_parseval_int` | 1249 | ✅ Denominator-free `Int` identity; spot-checked 3 vectors. |
| `fourier4_parseval` | 1277 | ✅ `SatisfiesParseval` over any ordered char-0 field; `inv4·2 = inv2` proved by cancellation. |
| `circ4_fourier4_eigenbasis` | 1406 | ✅ All 16 `(k,x)` cases; eigenvalues `[a+2b+c, a−c, a−c, a−2b+c]` verified. |
| `fourier4_walsh_kronecker_thm5` | 1506 | ✅ Bundles orthogonality + Parseval + Thm-5 diagonalization; `hdc` by `rfl`, `hmean0` proved for k=1,2,3. **This is where the genuine eigenbasis property is established.** |

---

## 3. Verifier, Lexer, AST, Strict-JSON & R5 Audit

### 3.1 Lean lexer — `lex_clean_lean_source` (`verify_gl_gauge.py:435–634`)
✅ Nested `/- -/` via `block_depth`; `--` line comments; `"…"` with escapes; `r"…"`/`r#"…"#` with hash-count matching; `s!"…"`/`ident!"…"`; char literals `'x'`/`'\n'`/`'\''` guarded by `not _is_lean_ident_char(src[i-1])` (so `a'` is not misread). **Newline count preserved in every branch** ⇒ diagnostic line numbers accurate. Unterminated string/raw-string/comment all raise typed errors.
✅ **Every regex/token/decl scan runs on `cleaned`, never raw** — verified at `:709` (imports), `:735–741` (`#eval`/`Grind.BVDecide`/`decide (config :=`/`@[`/`; theorem`), `:744` (token sweep), `:760` (signatures), `:783` (decls), `:886` (`VerifyAxioms`). Raw source is used **only** for the hidden-Unicode/guillemet checks (`:697–700`), which is correct.
⚠ Interp-brace mode (`:551–585`) is comment/string-blind — **P2-05**.

### 3.2 Prop normalization & signature extraction (`:636–706`, `:760–777`)
✅ Catches `let/letI/have/haveI/suffices/open` in signatures; `_root_.`; wrapping parens; `(P : Prop)`; `show Prop from`; `set_option`/`leanOptions` (token-banned); `decide (config := …)`; `Grind.BVDecide`; `;`-chained decls; `@[` attributes.
⚠ Vacuity test is `ret_prop != "True"` only (`:776`) — misses `True ∧ True`, `∀ x : Fin 0, …`; last-depth-0-colon heuristic mislocates the return type when the statement contains a binder colon (`∃ c : T, True`). `show <P> from` for `P ≠ Prop` unhandled (`:656`). **P2-03**. *No such theorem exists in this package* (grep `: True|True ∧|∧ True` → 0 in Lean).
⚠ `decl_pat.match(line)` on the **unstripped** line (`:792`) and `end ` → `ns_prefix = ""` (`:790`) — **P2-04**. Not triggered here.

### 3.3 `VerifyAxioms.lean` & live check (`:920–1015`)
✅ **315 `#print axioms` lines ↔ 315 source decls**, exact set equality enforced twice (`:895` static, `:975` live). Duplicate entries rejected (`:893`); duplicate output rejected (`:958,:966`); **any** unrecognized output line raises (`:971`). `ax_set ⊆ {propext, Quot.sound}` (`:983`) ⇒ `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler` all rejected. Toolchain (`:838`), lakefile key whitelist (`:808–835`), `packages=[]` (`:845`) enforced.
✅ **Cannot silently drop or shadow a declaration**: dropping breaks set equality; shadowing would break `LEAN_DUPLICATE_DECL` (`:876`) or the live name set. Structure projections are intentionally omitted and **disclosed** in the header (`VerifyAxioms.lean:4–6`).
✅ `lake build` targets `globs = ["GLGaugeTheory","GLGaugeTheory.*"]`; `VerifyAxioms.lean` is outside the lib and run separately via `lake env lean` — correct separation.
⚠ `classical_choice_count`/`sorry_ax_count`/`reduce_bool_or_compiler_count` **hardcoded `0`** at `:1008–1010` — **P2-02**.

### 3.4 Filesystem / TOCTOU (`:170–263`, `:364–419`)
✅ `_open_parent_dirfd_nofollow` (`:170`) does a **full ancestor walk from `/`**, `O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC` per segment — not leaf-only. Rejects `.`/`..`/empty segments.
✅ `atomic_write_lf_utf8` (`:230`): `O_CREAT|O_EXCL|O_NOFOLLOW`, `fsync`, `os.replace` with `src_dir_fd`/`dst_dir_fd`, temp cleanup on failure.
✅ `_copy_regular_tree_to_tmp` (`:364`): `followlinks=False`, per-entry symlink rejection, `O_EXCL` writes, `_is_under_tmpdir` guard. `_remove_tmp_tree` (`:406`): `topdown=False`, symlink-aware, tmpdir-guarded.
✅ CRLF rejected at `:225`, `:265`, `:696`, `:810`, `:1414`.
⚠ Post-read `fstat` (`:218–220`) checks `S_ISREG` + `st_ino` + `st_dev` but **not `st_size` / `st_mtime_ns`** — **P2-01**.

### 3.5 Strict JSON (`:265–357`)
✅ `object_pairs_hook` dup-key rejection; `parse_constant` rejects `NaN/Infinity/-Infinity`; `allow_nan=False` on emit; `1e999` → `JSON_NON_FINITE_FLOAT`; `1e-999` → `JSON_FLOAT_UNDERFLOW` (stripped-mantissa test); `-0.0` → `JSON_NEG_ZERO` via `math.copysign`; `MAX_INT_DIGITS=1000` guard **before** `int()`; lone `\r` rejected.
✅ `strict_json_eq` (`:341`) uses `type(a) is type(b)` ⇒ `True == 1` and `False == 0` correctly rejected (asserted at `:1817`); `zip(..., strict=True)`; non-finite floats → `False`.
✅ `payload_sha256` computed over the body **before** the key is inserted (`:1573–1574`) and re-checked with the key stripped (`:1690–1696`) — self-consistent, no circularity.

### 3.6 AST / hygiene (`:1396–1459`)
✅ 0 bare `ast.Assert`; float/complex **literals** banned; `float/complex/eval/exec/compile/__import__/getattr/setattr/delattr/globals/locals/vars/dir/breakpoint/round/divmod` banned as `Name` calls; `shutil/runpy/socket/multiprocessing/concurrent/code/pty/webbrowser/urllib/http/importlib/operator/ctypes/pickle` banned; relative & star imports banned; `read_text/write_text/read_bytes/write_bytes/copy/copy_into/move/move_into/lchmod` banned as attribute calls (catches chained `Path(...).resolve().read_text()`); `.lake`/`__pycache__`/ELF/banned-ext/symlink rejection; `LEAK_NEEDLES` built by concatenation to avoid self-detection.
✅ **0-float confirmed by inspection**: every `/` operand is a `Fraction` (`q_mat_inv:1085`, `q_mat_rank:1108`, stereo `c`/`sn` at `:1146–1147`); `math` used only for `isfinite`/`copysign` in JSON validation (`:294,296,353,355`), never in the oracle; `_q()` requires `type(x) is int`.
⚠ `ast.BinOp(Div)` not banned ⇒ a future `1/2` would pass — **P2-06**. Unguarded `raw.decode("utf-8")` at `:1415` — **P2-11**.

### 3.7 R5 controls
✅ **4/4 scientific controls** (`:1330–1389`) all domain-valid and independently reproduced: S1 isotropic `O(2)` zero error; S2 balance collapse `65025/256` vs `0`; S3 repeated-node rank 1; S4 non-orthogonal Parseval defect `−2` (asserted `≠ 0`, a genuine negative control).
✅ **17/17 negative/tamper controls** — counted `passed.append` T1…T17 (`:1745–1868`): sorry, axiom, `native_decide`, `import Lean`, sig-`let`, dropped `#print axioms`, non-empty packages, `moreLeanArgs`, **live `sorryAx`**, JSON dup-key, JSON numeric/type guards, CRLF, symlink, static-mode honest disclosure, verdict tamper, report tamper, ELF.
✅ T14 (`:1828–1835`) explicitly asserts static mode yields `UNVERIFIED_STATIC_ONLY`, `overall_pass=False`, and the report contains "were **NOT** executed" — **no silent static-mode pass**.
⚠ No negative control for the vacuity detector or for lexer comment/string masking.

---

## 4. Enumerated Findings

### P0 — none
No integrity leak, no invalidated kill gate, no verdict falsification, no `sorry`/smuggled axiom, no float contamination, no vacuous theorem.

---

### P1-01 — `--check` exits 0 on a non-passing verdict (gate fail-open)
- **`verify_gl_gauge.py:1909–1925`** (contrast `:1906`)
- **Root cause:** `--generate` returns `0 if verdict["overall_pass"] else 1` (`:1906`), but the `--check`/`--test` path ends in an unconditional `return 0` (`:1925`). `verify_verdict_and_report_parity` only checks *self-consistency*, not `overall_pass`.
- **Impact:** `python3 verify_gl_gauge.py --static-lean --check` against a static-mode verdict exits **0** while `overall_pass: false` and `KG_4_1 = UNVERIFIED_STATIC_ONLY`. This state is provably reachable — T14 (`:1828`) constructs exactly it. A CI gate keyed on exit code would treat an unverified-live package as passing. The JSON/report are honest, so this is a semantics defect, not falsification; the shipped live-mode artifact is unaffected.
- **Fix:** at `:1925`, `return 0 if (not do_check or verdict["overall_pass"]) else 1` (hoist `verdict` out of the `if do_check:` block), mirroring `:1906`.

### P1-02 — Verifier hard-depends on two non-shipped anchor files (rerun/release blocker)
- **`verify_gl_gauge.py:1462–1469`, `:1478`, `:40–41`**
- **Root cause:** `track_dir = arm_dir.parent`; `verify_prereg_anchors` unconditionally reads `PREREG_Q129.md` and `PRIOR_ART_AND_GAP_AUDIT_Q129.md` and compares to pinned `EXPECTED_*_SHA256`. `glob` over the snapshot confirms **neither file exists** anywhere in the delivered tree (only the 12 audited files are present).
- **Impact:** `--generate`, `--check` **and** `--test` all abort before any mathematics runs (`SYMLINK_OR_NON_REGULAR`/`IO_OPEN_ERROR`). The snapshot cannot be re-verified standalone, and a public checkout cannot run the verifier at all. Expected for an arm-level blinded snapshot, but a genuine portability defect. **The `lean/` library itself is fully self-contained (`packages=[]`) and unaffected.**
- **Fix:** ship both anchors alongside the arm, or make anchor verification an explicit opt-in flag (`--anchors <dir>`) that is skipped-with-disclosure when absent, recording `anchors_verified: false` in the payload rather than raising.

---

### P2-01 — Incomplete post-read `fstat` invariant
**`verify_gl_gauge.py:218–220`.** Checks `S_ISREG`, `st_ino`, `st_dev` but not `st_size`/`st_mtime_ns`. An in-place, same-inode rewrite during the read loop is undetectable (replacement via `rename` *is* caught). **Fix:** add `st_pre.st_size == st_post.st_size and st_pre.st_mtime_ns == st_post.st_mtime_ns` to the `FILE_REPLACED` require.

### P2-02 — Gate-enforced counters reported as hardcoded constants
**`verify_gl_gauge.py:1008–1010`** (`classical_choice_count`/`sorry_ax_count`/`reduce_bool_or_compiler_count` = `0`), **`:1453–1458`** (hygiene zeros), **`:1190`** (`readout_pullback_preserved: True`), **`:1385–1388`** (`pass: True`), rendered as measurements at **`:1591–1592`**. Each is *correct by construction* (a preceding `require` raises on violation), so nothing is falsified — but the report presents literals as observations, and relaxing `PERMITTED_AXIOMS` would leave the report printing `0`. **Fix:** derive the counts from `parsed_decls` / the walk instead of literals.

### P2-03 — Vacuity detector is narrow and colon-heuristic is fragile
**`verify_gl_gauge.py:776`**, **`:656`**, **`:766–775`**. Only literal `True` is rejected; `True ∧ True`, `True ∨ False`, `∀ x : Fin 0, …` pass. `show <P> from` handled only for `P = Prop`. The "last depth-0 colon" rule mislocates the return type for `∃ c : T, True`. **Not exploitable here** — grep confirms no vacuous theorem in any module. **Fix:** normalize conjunctions/disjunctions and reject any component `True`; locate the return type by scanning from the signature end at depth 0 past binders.

### P2-04 — Declaration extraction is indentation- and namespace-fragile
**`verify_gl_gauge.py:792`** (`decl_pat.match(line)` on the unstripped line) and **`:790`** (`end ` resets `ns_prefix` to `""` rather than restoring the enclosing namespace). An indented decl would be silently uncounted; nested namespaces would mis-qualify. **Not triggered** (all 315 decls at column 0, single namespace). **Fix:** match on `s` (stripped) and maintain a namespace stack.

### P2-05 — Interpolated-string brace mode is comment/string-blind
**`verify_gl_gauge.py:551–585`**, interacting with `:497–503`. Inside `{…}` the lexer tracks only brace depth; `--`/`/-` are processed *before* the brace branch, and a `}` inside a nested string/comment desynchronizes the masker. **No interpolated strings exist in this package**, so this is latent. **Fix:** recurse into the full lexer while inside an interpolation.

### P2-06 — "0-float" AST audit does not ban integer true-division
**`verify_gl_gauge.py:1422–1444`.** `banned_calls` covers `float(...)` and float literals, but `ast.BinOp(op=ast.Div)` on two `int`s is unchecked, as are attribute-form numeric calls (`math.sqrt`, `builtins.float`). A future `1/2` would silently introduce a float and pass hygiene. **Verified clean today** — all `/` operands are `Fraction`. **Fix:** ban `ast.Div` outside a `Fraction`-typed allowlist, or require `from __future__`-style static typing evidence; add `math.sqrt/floor/ceil/trunc` to the attribute ban.

### P2-07 — Prose says "mKNN"; formal content is 1-NN
**`BilinearGLGaugeObstruction.lean:854–957`** vs **`STAGE1_REPORT.md:32`**, **`STAGE1_VERDICT.json:38`** (`KG_4_2…mknn`), **`verify_gl_gauge.py:1631`**. The theorem proves a strict nearest-neighbour inversion for **one query (the origin), two candidates, k=1**. The docstring at `:848` is honest ("Isotropic 1-NN Inversion"); the report/gate label generalizes to "mKNN". **Fix:** say "isotropic 1-NN inversion (mKNN mechanism witness)" in report/gate text, or add a genuine `k`-NN ranking theorem.

### P2-08 — "exact rank-1" vs formally proved rank ≤ 1
**`HankelRankLowerBound.lean:615–628`** (`repeated_node_hankel_rank_one`), docstring `:612–614`, report **`STAGE1_REPORT.md:33`**. The conclusion is `HasFactorizationOfDim F m m 1`, i.e. rank **≤ 1**; rank is 0 when `finSum weights = 0` (or `lam = 0`, `m ≥ 1`). The concrete R5_S3 instance (weights 1, λ=2) genuinely has rank 1. **Fix:** rename to `repeated_node_hankel_rank_le_one` and say "rank ≤ 1 (rank 1 for nonzero total weight)".

### P2-09 — "26 cross/higher-order zero modes" mislabel + singular test instance
**`verify_gl_gauge.py:1300–1327`**, **`STAGE1_VERDICT.json:132`**, **`STAGE1_REPORT.md:47`**. My enumeration of the 26: k=0/|S|≥2 → 4; k=1,S≠∅ → 7; k=2,S≠∅ → 7; k=3,S≠∅ → 7 (= **25** cross/higher-order); plus **(k=3, S=∅)**, a *principal* mode whose eigenvalue `8·(a−2b+c)` vanishes only because `circ4(5,2,−1)` was chosen **singular** (`a−2b+c = 5−4−1 = 0`). **Fix:** relabel as "26 zero-eigenvalue modes (25 cross/higher-order + 1 degenerate Nyquist-DC)", and add a non-singular `circ4` instance (e.g. `a=5,b=2,c=1`) so the zero-eigenvalue control is not parameter-coincidental.

### P2-10 — "eigenbasis" / "nonzero norms" prose stronger than hypotheses
**`KroneckerWalshSpectral.lean:960–975`** (`portal362_thm5_kronecker_pmi_eigenbasis`) assumes only `heig`, `hdc`, `hmean0` — no independence/completeness of `Phi`, so it proves *eigenvector*, not *eigenbasis*. **`:872`** docstring claims "nonzero squared norms `normSq`" but **`:875–880`** has no such hypothesis (`SatisfiesParseval:831` doesn't require it either). Both are harmless (the concrete `fourier4_walsh_kronecker_thm5:1506` supplies orthogonality + Parseval + `fourier4_normSq_ne_zero:1151`, establishing a true eigenbasis). **Fix:** rename the general theorem `…_eigenvector` and drop/qualify the "nonzero norms" clause.

### P2-11 — Unguarded UTF-8 decode breaks the typed-error contract
**`verify_gl_gauge.py:1415`** (`text = raw.decode("utf-8")`). A non-UTF-8 file raises a bare `UnicodeDecodeError`, which `main`'s handler (`:1930`) does not catch → traceback and exit **1** instead of a typed `VerificationError` and exit **2**. Fail-closed, but inconsistent with `read_lf_utf8:227–230`, which wraps it properly. **Fix:** reuse `read_lf_utf8` or wrap in `VerificationError("INVALID_UTF8", …)`.

### P2-12 — Release packaging gaps
**Snapshot-wide.** (a) **No `LICENSE` file** despite `SPDX-License-Identifier: Apache-2.0` in all 6 `.lean` files and the `.py` — Apache-2.0 §4 requires conveying the license text. (b) **No `README`**. (c) `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` carry no SPDX header. (d) Internal-only references with no public citation: "Portal 361/362", "Track S261 / EXP-Q129", "Q129 Arm 3B/3C/3D" (`Bilinear…:985`), and the `aletheia audit-check` CLI (`STAGE1_VERDICT.json:19`). (e) `--test` silently requires `lake`/`lean` on `PATH` (T9, `:1798–1804`) — undeclared. (f) `ALLOWED_LAKEFILE_KEYS` (`:130`) forbids adding a `license` field. **Fix:** add `LICENSE` + `README`, cite or replace the Portal references, document the Lean toolchain prerequisite for `--test`, and permit a `license` key.

---

## 5. Public Open-Source Release Readiness

**Classification: `BLOCKED`** (for a clean public release *as delivered*) — driven by **P1-02** and **P2-12**, not by mathematics.

| Component | Readiness | Evidence |
| :--- | :--- | :--- |
| **`lean/` library (6 files)** | **READY_WITH_MINOR_NOTES** | Self-contained, `packages=[]`, toolchain pinned, SPDX headers present, 0 Mathlib / 0 `Classical.choice` / 0 `sorry`. Needs `LICENSE`, `README`, public citations for "Portal 361/362", and the P2-07/08/10 docstring corrections. |
| **`verify_gl_gauge.py`** | **BLOCKED** | Cannot execute at all without the two unshipped anchor files (**P1-02**); `--check` exit-code fail-open (**P1-01**); undeclared Lean dependency for `--test`. |
| **Host-path hygiene** | **READY** | 0 `/home/`, `/Users/`, `backward(` hits; `Path(__file__).resolve().parent` and `tempfile.gettempdir()` are portable; `LEAK_NEEDLES` self-avoidance is correctly implemented. |
| **Legal** | **BLOCKED** | Apache-2.0 declared but license text not distributed. |

**Minimum unblock set:** ship `LICENSE` + the two anchor `.md` files (or gate them behind an opt-in flag), fix `:1925` to honour `overall_pass`, add a `README` documenting the Lean 4.36.0 prerequisite. The remaining P2s are hardening/labeling and do not block.

---

## 6. Explicit Verification Limits

Under the commission's no-execution rule I did **not** run `lake build`, `lean`, `#print axioms`, `python3`, or any hash computation. Therefore the following remain **asserted-by-artifact, not independently confirmed**:

1. All 12 SHA-256 digests and `payload_sha256: c33b231c…` — I confirmed only that the report ledger and verdict block are **string-identical** and that the payload hash is structurally self-consistent (hashed before key insertion, re-checked with key stripped).
2. `lake_build_rc = 0`, `verify_axioms_rc = 0`, and the axiom distribution `185 / 23 / 1 / 106` — sums to 315 ✅, but the split requires live Lean.
3. `ast_nodes_scanned = 15858`.
4. Kernel acceptance of every proof term. I hand-verified the mathematics and the non-trivial `rw` chains (notably `sq_le_one_bounds`, `neg_le_neg_of_le`, `two_sq_sum_identity`, `QFrac.inv_resp`, `exists_nontrivial_left_kernel_of_gt`, and the Thm-5 eigenvalue formula) and found **no** type mismatch or gap; this is strong static evidence but is not a substitute for the isolated live build, which the commission states is checked separately.

**Bottom line:** the mathematics is clean and the headline `PASS`/`N0` outcome stands. Fix the two P1s (exit-code semantics, shipped anchors) and add `LICENSE`/`README` before public registration; the twelve P2s are hardening and prose-precision items.
