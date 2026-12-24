/- Reading edition
Collects identities for the normalized exponential, monomial evaluation under sums and
products, block embeddings of r×r matrices into larger index sets, and coordinate behavior
of theta points under shifts and pullbacks.
-/

import P.MixedShimura.D.DefectInductionForHeightBounds

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem ex_add5 (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, Complex.exp_add]
theorem ex_sum6 {ι : Type} (s : Finset ι) (f : ι → ℂ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  simp only [ex, Finset.mul_sum, Complex.exp_sum]
theorem ex_nat_mul2 (n : ℕ) (a : ℂ) : ex (n * a) = ex a ^ n := by
  rw [ex, ex, ← Complex.exp_nat_mul]; congr 1; ring
theorem is_algebraic_of_subfield_le {E E' : Subfield ℂ} (h : E ≤ E') {t : ℂ} (ht : IsAlgebraic E t) : IsAlgebraic E' t := by
  obtain ⟨P, hP, e⟩ := ht
  exact ⟨P.map (Subfield.inclusion h), (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hP,
    by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact e⟩
theorem isAlgebraic_of_mem2 {E : Subfield ℂ} {t : ℂ} (h : t ∈ E) : IsAlgebraic E t := isAlgebraic_algebraMap (⟨t, h⟩ : E)
theorem coordinate_ratio_mem {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) (c₀ c : κ) : x c / x c₀ ∈ kerFixedField K x :=
  (le_sup_right : _ ≤ kerFixedField K x) (Subfield.subset_closure ⟨c₀, c, rfl⟩)
def monomialEval2 {κ : Type} (x : κ → ℂ) (β : κ →₀ ℕ) : ℂ := β.prod fun k e => x k ^ e
theorem monomialValue_add2 {κ : Type} (x : κ → ℂ) (β γ : κ →₀ ℕ) : monomialEval2 x (β + γ) = monomialEval2 x β * monomialEval2 x γ :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem monomialValue_sum {κ ι : Type} (x : κ → ℂ) (s : Finset ι) (f : ι → κ →₀ ℕ) : monomialEval2 x (∑ i ∈ s, f i) = ∏ i ∈ s, monomialEval2 x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomialEval2]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, monomialValue_add2, ih]
theorem monomial_eval_map_domain {κ κ' : Type} (x : κ' → ℂ) (f : κ → κ') (β : κ →₀ ℕ) : monomialEval2 x (β.mapDomain f) = monomialEval2 (fun k => x (f k)) β :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem monomial_eval_mul {κ : Type} (x t : κ → ℂ) (β : κ →₀ ℕ) : monomialEval2 (fun k => x k * t k) β = monomialEval2 x β * monomialEval2 t β := by
  simp only [monomialEval2, Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
theorem monomial_ratio_mem_fixedField {M : ℕ} {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) (K : Subfield ℂ) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r)
    {β β' : PreservesUpper g r M →₀ ℕ} (h : IsWeightCompatible 𝔲 β β') : monomialEval2 (co M T) β / monomialEval2 (co M T) β' ∈ kerFixedField K (D.θ T) := by
  classical
  obtain ⟨γ, e, h0, hj⟩ := D.gen T hT {β, β'} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [⟨rfl, fun _ _ => rfl⟩, h, ⟨h.1.symm, fun S hS => (h.2 S hS).symm⟩, ⟨rfl, fun _ _ => rfl⟩])
  obtain ⟨j, e1⟩ := hj β (by simp)
  obtain ⟨j', e2⟩ := hj β' (by simp)
  have n0 : monomialEval2 (co M T) γ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (h0 k hk)
  rw [← mul_div_mul_right _ _ n0, ← monomialValue_add2, ← monomialValue_add2, e1, e2, monomialValue_sum, monomialValue_sum, ← Finset.prod_div_distrib]
  exact prod_mem fun i _ => coordinate_ratio_mem K (D.θ T) (j' i) (j i)
theorem weightCompatible_mapDomain {r' M : ℕ} {𝔲 : Sub r} {otherSub : Sub r'} (f : PreservesUpper g r M → PreservesUpper g r' M)
    (hf : ∀ S' ∈ otherSub, ∃ S ∈ 𝔲, ∀ k, pairIndicator (f k).1 ⬝ᵥ S' *ᵥ pairIndicator (f k).1 = pairIndicator k.1 ⬝ᵥ S *ᵥ pairIndicator k.1)
    {β β' : PreservesUpper g r M →₀ ℕ} (h : IsWeightCompatible 𝔲 β β') : IsWeightCompatible otherSub (β.mapDomain f) (β'.mapDomain f) := by
  have dg : ∀ γ : PreservesUpper g r M →₀ ℕ, (γ.mapDomain f).degree = γ.degree := fun γ =>
    Finsupp.sum_mapDomain_index (h := fun _ e => e) (fun _ => rfl) fun _ _ _ => rfl
  refine ⟨by rw [dg, dg, h.1], fun S' hS' => ?_⟩
  obtain ⟨S, hS, e⟩ := hf S' hS'
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring),
    Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
  simp only [e]; exact h.2 S hS

section
variable {n : ℕ} {R : Type} [CommRing R] {A : Matrix (Fin r) (Fin (r + n)) R}
  (hA : ∀ i j, A i j = if Fin.castAdd n i = j then 1 else 0)
include hA
theorem castAdd_mulVec (x : Fin (r + n) → R) : A *ᵥ x = fun i => x (Fin.castAdd n i) := by
  ext i; simp [mulVec, dotProduct, hA]
theorem quadratic_form_pull (S : Matrix (Fin r) (Fin r) R) (x : Fin (r + n) → R) :
    x ⬝ᵥ (Aᵀ * S * A) *ᵥ x = (fun i => x (Fin.castAdd n i)) ⬝ᵥ S *ᵥ fun i => x (Fin.castAdd n i) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, castAdd_mulVec hA]
theorem projection_mul_mul_transpose (Y : Matrix (Fin (r + n)) (Fin (r + n)) R) : A * Y * Aᵀ = Y.submatrix (Fin.castAdd n) (Fin.castAdd n) := by
  ext i j; simp [mul_apply, hA]
theorem mul_transpose_eq_one : A * Aᵀ = 1 := by
  have := projection_mul_mul_transpose hA 1
  rwa [Matrix.mul_one, submatrix_one _ (Fin.castAdd_injective _ _)] at this
theorem sandwich_transpose_cancel (S : Matrix (Fin r) (Fin r) R) : A * (Aᵀ * S * A) * Aᵀ = S := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_transpose_eq_one hA, Matrix.one_mul, Matrix.mul_assoc, mul_transpose_eq_one hA, Matrix.mul_one]
end
theorem embedMatrix_apply (n : ℕ) (i : Fin r) (j) : leftProjMatrix r n i j = if Fin.castAdd n i = j then 1 else 0 := rfl
theorem realMatrix_embed_apply (n : ℕ) (i : Fin r) (j) : realMatrix (leftProjMatrix r n) i j = if Fin.castAdd n i = j then 1 else 0 := by
  simp only [realMatrix, map_apply, embedMatrix_apply]; split_ifs <;> simp
theorem complex_embed_apply (n : ℕ) (i : Fin r) (j) : local_rules (realMatrix (leftProjMatrix r n)) i j = if Fin.castAdd n i = j then 1 else 0 := by
  simp only [local_rules, map_apply, realMatrix_embed_apply]; split_ifs <;> simp
theorem castAdd_ne_natAdd2 {n : ℕ} (i : Fin r) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd r j := by
  simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega
theorem exists_restricted_index {n : ℕ} (o : UpperIndex (r + n)) : ∃ o₁ : UpperIndex r, ∀ i, pairIndicator o (Fin.castAdd n i) = pairIndicator o₁ i := by
  rcases o with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, fun _ => rfl⟩
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b => exact ⟨some ⟨(a, b), h⟩, fun i => by simp [pairIndicator]⟩
    | right b => exact ⟨some ⟨(a, a), le_rfl⟩, fun i => by simp [pairIndicator, castAdd_ne_natAdd2]⟩
  | right a =>
    induction b using Fin.addCases with
    | left b => exact ⟨some ⟨(b, b), le_rfl⟩, fun i => by simp [pairIndicator, castAdd_ne_natAdd2]⟩
    | right b => exact ⟨none, fun i => by simp [pairIndicator, castAdd_ne_natAdd2]⟩
theorem exists_index_extension_by_zero (n : ℕ) (o₁ : UpperIndex r) : ∃ o : UpperIndex (r + n), (∀ i, pairIndicator o (Fin.castAdd n i) = pairIndicator o₁ i) ∧
    ∀ j, pairIndicator o (Fin.natAdd r j) = 0 := by
  rcases o₁ with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨some ⟨(Fin.castAdd n a, Fin.castAdd n b), h⟩, fun i => by simp [pairIndicator],
      fun j => by simp [pairIndicator, (castAdd_ne_natAdd2 _ _).symm]⟩
theorem indexVector_zero_or_one (o : UpperIndex r) (j : Fin r) : pairIndicator o j = 0 ∨ pairIndicator o j = 1 := by
  rcases o with _ | o
  · exact Or.inl rfl
  · simp only [pairIndicator, Option.elim]; split_ifs <;> simp

theorem add_symm_block_coords (l : auxiliaryForms) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) {S : CoordinateFamily r} (hS : S.IsSymm) :
    T + idempotent_combination_mul g S ∈ siegelBlockMatrices g r ∧ tau2 (T + idempotent_combination_mul g S) = tau2 T ∧ lowerUnit (T + idempotent_combination_mul g S) = lowerUnit T ∧
      hSignSq (T + idempotent_combination_mul g S) = hSignSq T + S := by
  obtain ⟨-, a, -, b⟩ := (l.hSymmetricInput g r).1 T hT
  obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results, slotLabels, -⟩ := (l.hSymmetricInput g r).2.1 (tau2 T) hT.2 (lowerUnit T) (hSignSq T + S) (a.add hS)
  rw [b]; exact ⟨c1, c2, finiteness_branch_of_auxiliary_results, slotLabels⟩
theorem pull_coords (l : auxiliaryForms) {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    pull D T ∈ siegelBlockMatrices g r' ∧ tau2 (pull D T) = tau2 T ∧ lowerUnit (pull D T) = lowerUnit T * realMatrix D ∧
      hSignSq (pull D T) = (local_rules (realMatrix D))ᵀ * hSignSq T * local_rules (realMatrix D) := by
  have a : (hSignSq T)ᵀ = hSignSq T := ((l.hSymmetricInput g r).1 T hT).2.1
  obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results, slotLabels, -⟩ := (l.hSymmetricInput g r').2.1 (tau2 T) hT.2 (lowerUnit T * realMatrix D) ((local_rules (realMatrix D))ᵀ * hSignSq T * local_rules (realMatrix D))
    (by simp only [Matrix.IsSymm, transpose_mul, transpose_transpose, a, Matrix.mul_assoc])
  exact ⟨c1, c2, finiteness_branch_of_auxiliary_results, slotLabels⟩
theorem theta_coord_copyIndex (l : auxiliaryForms) (b1 : hBOne) {n M : ℕ} {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (w : Fin n → ℂ) {o : UpperIndex (r + n)}
    {o₁ : UpperIndex r} (h : ∀ i, pairIndicator o (Fin.castAdd n i) = pairIndicator o₁ i) (c : LayeredIndex g M) : co M (copyIndex T w) (o, c) = co M T (o₁, c) *
      ∏ j, ex ((pairIndicator o (Fin.natAdd r j) : ℂ) * (w j * pairIndicator o (Fin.natAdd r j)) / 2) := by
  obtain ⟨p1, p2, hPairSpec, hPairConclusion⟩ := pull_coords l (leftProjMatrix r n) hT
  obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results, slotLabels⟩ := add_symm_block_coords l p1 (isSymm_diagonal (Fin.addCases (fun _ => 0) w))
  rw [copyIndex, (((b1 g (r + n)).1 _ c1).2.2.2 M (o, c)).1, (((b1 g r).1 _ hT).2.2.2 M (o₁, c)).1, c2, finiteness_branch_of_auxiliary_results, slotLabels, p2, hPairSpec, hPairConclusion,
    ← mulVec_mulVec, castAdd_mulVec (realMatrix_embed_apply n), add_mulVec, dotProduct_add, quadratic_form_pull (complex_embed_apply n), add_div, ex_add5, ← ex_sum6, mul_assoc]
  simp only [h]
  congr 3
  simp [dotProduct, mulVec_diagonal, Fin.sum_univ_add, Finset.sum_div]

theorem mem_generated_lie_normalizer (l : auxiliaryForms) (𝔢 : Sub r) {A : MatrixFamily (g + r) ℚ} (h : IsParabolicInfinitesimal A) : A ∈ (modular_uniform_below_budget g 𝔢).normalizer := by
  obtain ⟨h1, c, hc⟩ := h
  obtain ⟨a, v, S, ha, -, rfl⟩ := ((l.hML2 g r).2.1 ℚ _ (-c)).1 ⟨h1, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun y hy => ?_
  obtain ⟨S', hS', rfl⟩ := ((l.hML2 g r).2.2.1 𝔢 y).1 hy
  refine ((l.hML2 g r).2.2.1 𝔢 _).2 ⟨(2 * c) • S', 𝔢.smul_mem _ hS', ?_⟩
  rw [Ring.lie_def, ((l.hML2 g r).1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 ha (by simp [IsInfinitesimallySymplectic])]
  simp [scaledBoxBudget]
theorem generated_lie_mono {𝔲 otherSub : Sub r} (h : 𝔲 ≤ otherSub) : modular_uniform_below_budget g 𝔲 ≤ modular_uniform_below_budget g otherSub :=
  LieSubalgebra.lieSpan_mono fun _ ⟨S, a, b⟩ => ⟨S, h a, b⟩
theorem lie_transform_mono {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) {𝔩 liePrime : Lie (g + r)} (h : 𝔩 ≤ liePrime) : bracket2 D 𝔩 ≤ bracket2 D liePrime :=
  LieSubalgebra.lieSpan_mono fun _ ⟨c, a, v, S, x, y⟩ => ⟨c, a, v, S, h x, y⟩

theorem linearIndependent_log_coords {n : ℕ} {κ : Fin n → ℂ} (h : AlgebraicIndependent ℚ κ) {w : ℕ → Fin n → ℂ}
    (hw : ∀ k j, ex (w k j / 2) = κ j + k) : LinearIndependent ℚ fun p : ℕ × Fin n => w p.1 p.2 := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  have key : ∀ (s : Finset (ℕ × Fin n)) (a : ℕ × Fin n → ℤ), ∑ i ∈ s, a i • w i.1 i.2 = 0 → ∀ i ∈ s, a i ≤ 0 := by
    intro s a e i hi
    by_contra hn
    have e1 : ∑ p ∈ s, ((a p).toNat : ℂ) * (w p.1 p.2 / 2) = ∑ p ∈ s, ((-a p).toNat : ℂ) * (w p.1 p.2 / 2) := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← zero_div (2 : ℂ), ← e, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have : ((a p).toNat : ℂ) - ((-a p).toNat : ℂ) = a p := by exact_mod_cast Int.toNat_sub_toNat_neg (a p)
      rw [← sub_mul, this, zsmul_eq_mul]; ring
    have e2 := congrArg ex e1
    simp only [ex_sum6, ex_nat_mul2, hw] at e2
    have hProdPowEq : (∏ p ∈ s, (X p.2 + C (p.1 : ℚ)) ^ (a p).toNat : MvPolynomial (Fin n) ℚ) =
        ∏ p ∈ s, (X p.2 + C (p.1 : ℚ)) ^ (-a p).toNat :=
      algebraicIndependent_iff_injective_aeval.1 h (by simpa using e2)
    have hEvalEq := congrArg (eval fun j => if j = i.2 then -(i.1 : ℚ) else 1) hProdPowEq
    simp only [map_prod, map_pow, map_add, eval_X, eval_C] at hEvalEq
    rw [Finset.prod_eq_zero hi (by simp; omega)] at hEvalEq
    refine Finset.prod_ne_zero_iff.2 (fun p _ => ?_) hEvalEq.symm
    by_cases hp : p = i
    · rw [hp, show (-a i).toNat = 0 by omega, pow_zero]; exact one_ne_zero
    refine pow_ne_zero _ ?_
    split_ifs with h2
    · intro h3
      have : (p.1 : ℚ) = i.1 := by linarith
      exact hp (Prod.ext (by exact_mod_cast this) h2)
    · positivity
  intro s a e i hi
  have h1 := key s a e i hi
  have h2 := key s (-a) (by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, e, neg_zero]) i hi
  simp only [Pi.neg_apply] at h2
  omega

theorem exists_shift_with_generated_lie_le (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) {n : ℕ} {X' : CoordinateFamily (g + r)} (hX : X' ∈ siegelBlockMatrices g r) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm)
    (E : Fin n → ReducedFourVertexData r ℚ) {w : ℕ → Fin n → ℂ} (hw : LinearIndependent ℚ fun p : ℕ × Fin n => w p.1 p.2)
    (hs : ∀ k, (∑ j, w k j • local_rules (realMatrix (E j))).IsSymm) :
    ∃ k, modular_uniform_below_budget g (Submodule.span ℚ (Set.range E)) ≤ specialHull 𝔲 (X' + idempotent_combination_mul g (∑ j, w k j • local_rules (realMatrix (E j)))) := by
  by_contra hn
  simp only [not_exists] at hn
  let U : Set ℂ := insert 1 (Set.range (fun p : Fin r × Fin r => hSignSq X' p.1 p.2) ∪
    Set.range fun p : SymplecticIndex g × Fin r => (lowerUnit X' p.1 p.2 : ℂ))
  have fU : U.Finite := ((Set.finite_range _).union (Set.finite_range _)).insert 1
  have key : ∀ k, ∃ β : Fin n → ℚ, β ≠ 0 ∧ ∑ j, β j • w k j ∈ Submodule.span ℚ U := fun k => by
    obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results, slotLabels⟩ := add_symm_block_coords l hX (hs k)
    have hk := hn k
    generalize X' + idempotent_combination_mul g (∑ j, w k j • local_rules (realMatrix (E j))) = X at c1 c2 finiteness_branch_of_auxiliary_results slotLabels hk
    obtain ⟨v₀, s₀, hs₀, hw₀⟩ := (l.subvarSpec g r X c1).1
    have hLiftSpec : IsLowFixingSymplectic (jacobiBlockMatrix 1 v₀ s₀) := (((l.hOptimalInput g r).1 ℚ).1 _).2 ⟨1, one_mem _, v₀, s₀, hs₀, rfl⟩
    obtain ⟨-, t1, t2, -⟩ := l.subvar g r _ hLiftSpec
    have m1 := ((l.hMFourth g r X c1).2.2.2 _ hLiftSpec).1
    have A1 := (((l.hMatrixInput g r).2.2 _ m1).2.2.2.2.2 𝔲 hu).1
    have hMemSup : lowerRightBlock2 g r ∈ specialHull 𝔲 (rationalSymplecticAction (jacobiBlockMatrix 1 v₀ s₀) X) := (le_sup_left : _ ≤ specialHull 𝔲 _) hw₀
    obtain ⟨subalgebra, le, eq, -⟩ := (l.subvarSpec g r _ m1).2.2.1 _ A1.2.1 (LieSubalgebra.le_normalizer _ hMemSup)
    have hSubalgebraSpec := (((l.subvarSpec g r _ m1).2.1 _ _ _ subalgebra).1.1 (eq hMemSup ▸ A1)).2.2
    obtain ⟨j₀, hj⟩ : ∃ j, E j ∉ two_pow_mono (specialHull 𝔲 (rationalSymplecticAction (jacobiBlockMatrix 1 v₀ s₀) X)) := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      refine hk fun A hA => (t2 𝔲 X c1 A).2 (le ?_)
      obtain ⟨S, hS, e⟩ := ((l.hML2 g r).2.2.1 _ _).1 ((t1 _ A).1 hA)
      exact LieSubalgebra.subset_lieSpan ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S,
        Submodule.span_le.2 (Set.range_subset_iff.2 hc) hS, e⟩
    obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem hj
    let Λ : CoordinateFamily r →ₗ[ℂ] ℂ := ∑ a, ∑ b, (f (single a b 1) : ℂ) • Matrix.entryLinearMap ℂ ℂ a b
    have lambdaAux : ∀ Y, Λ Y = ∑ a, ∑ b, f (single a b 1) • Y a b := fun Y => by
      simp [Λ, LinearMap.sum_apply, Rat.smul_def]
    have hLambdaCast : ∀ S : ReducedFourVertexData r ℚ, Λ (S.map (Rat.cast : ℚ → ℂ)) = f S := fun S => by
      conv_rhs => rw [matrix_eq_sum_single S]
      simp only [lambdaAux, map_sum, map_apply, Rat.smul_def]
      push_cast
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [show single a b (S a b) = S a b • single a b (1 : ℚ) by simp, map_smul, smul_eq_mul]; push_cast; ring
    have hComplexOfRealMatrix : ∀ S : ReducedFourVertexData r ℚ, local_rules (realMatrix S) = S.map (Rat.cast : ℚ → ℂ) := fun S => by ext; simp [local_rules, realMatrix]
    have z : Λ (hSignSq (rationalSymplecticAction (jacobiBlockMatrix 1 v₀ s₀) X)) = 0 := by
      refine (Submodule.span_le (p := LinearMap.ker Λ)).2 ?_ hSubalgebraSpec
      rintro _ ⟨S, hS, rfl⟩
      have : f S = 0 := f2 hS
      simp [hLambdaCast, this]
    obtain ⟨x1, hWitnessSpec, -⟩ := (l.hSymmetricInput g r).1 X c1
    have hLiftAtOne := ((l.hSymmetricInput g r).2.1 (tau2 X) c1.2 (lowerUnit X) (hSignSq X) hWitnessSpec).2.2.2.2 1 (one_mem _) v₀ s₀ hs₀
    have hToROne : toR (1 : MatrixFamily g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
    rw [x1, ((G.f.hLTwo g).2.2.1 _).1, hToROne, Matrix.one_mul] at hLiftAtOne
    have hCorrectedMatrixSymm : (local_rules (realMatrix s₀ + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix v₀) (lowerUnit X))).IsSymm :=
      ((hs₀.map _).add ((((l.hML2 g r).1 ℝ 0 0 0 0 0 (realMatrix v₀) (lowerUnit X) 0 0).2.2.2.1).smul _)).map _
    rw [hLiftAtOne, ((l.hSymmetricInput g r).2.1 (tau2 X) c1.2 _ _ (hWitnessSpec.add hCorrectedMatrixSymm)).2.2.2.1, slotLabels, finiteness_branch_of_auxiliary_results, map_add, map_add, map_sum] at z
    refine ⟨fun j => f (E j), fun h => f1 (congrFun h j₀), ?_⟩
    have e : ∑ j, f (E j) • w k j = -(Λ (hSignSq X') + Λ (local_rules (realMatrix s₀ + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix v₀) (lowerUnit X')))) := by
      simp only [map_smul, hComplexOfRealMatrix, hLambdaCast, smul_eq_mul] at z
      simp only [Rat.smul_def, mul_comm _ (w k _)]
      linear_combination z
    have hRatMulEntryMemSpan : ∀ (q : ℚ) i b, ((q : ℂ) * (lowerUnit X' i b : ℂ)) ∈ Submodule.span ℚ U := fun q i b => by
      rw [← Rat.smul_def]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr ⟨(i, b), rfl⟩)))
    have hRealJ : J (Fin g) ℝ = realMatrix (J (Fin g) ℚ) := by
      ext (i | i) (j | j) <;> simp [realMatrix, J, one_apply, apply_ite]
    rw [e, lambdaAux, lambdaAux]
    refine neg_mem (add_mem (sum_mem fun a _ => sum_mem fun b _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inr (Or.inl ⟨(a, b), rfl⟩)))) (sum_mem fun a _ => sum_mem fun b _ =>
        Submodule.smul_mem _ _ ?_))
    have e2 : local_rules (realMatrix s₀ + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix v₀) (lowerUnit X')) a b = s₀ a b • (1 : ℂ) +
        (∑ j, ∑ i, ((2⁻¹ * J (Fin g) ℚ i j * v₀ j b : ℚ) : ℂ) * (lowerUnit X' i a : ℂ) -
          ∑ j, ∑ i, ((2⁻¹ * J (Fin g) ℚ i j * v₀ i a : ℚ) : ℂ) * (lowerUnit X' j b : ℂ)) := by
      simp only [local_rules, scaledBoxBudget, hRealJ, realMatrix, map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, mul_apply,
        transpose_apply, smul_eq_mul, Rat.smul_def, Finset.sum_mul, mul_sub, Finset.mul_sum]
      push_cast
      congr 2
      · ring
      all_goals exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e2]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (sub_mem (sum_mem fun _ _ => sum_mem fun _ _ => hRatMulEntryMemSpan _ _ _) (sum_mem fun _ _ => sum_mem fun _ _ => hRatMulEntryMemSpan _ _ _))
  choose β b1 b2 using key
  have li : LinearIndependent ℚ fun k => ∑ j, β k j • w k j := by
    rw [linearIndependent_iff'] at hw ⊢
    intro s a e k hk
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (b1 k)
    have := hw (s ×ˢ Finset.univ) (fun p => a p.1 * β p.1 p.2) (by
      rw [Finset.sum_product, ← e]
      simp only [Finset.smul_sum, mul_smul]) (k, j) (by simp [hk])
    exact (mul_eq_zero.1 this).resolve_right hj
  have := fU.to_subtype
  have := LinearIndependent.finite_of_le_span_finite _ li U (Set.range_subset_iff.2 b2)
  exact not_finite ℕ
end MixedShimura2
