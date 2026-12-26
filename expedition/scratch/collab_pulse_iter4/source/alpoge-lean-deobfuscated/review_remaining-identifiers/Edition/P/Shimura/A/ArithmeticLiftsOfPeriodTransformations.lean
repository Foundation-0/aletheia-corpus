/- Reading edition
Combines block congruences, positive definite forms and intertwining identities to
construct integral lifts of compatible arithmetic transformations of period points.
-/

import P.Shimura.E.EquivarianceOfProjectiveEmbeddings

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.ProjectiveVarieties2
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S Kronecker
open Siegel2 (SymplecticIndex IsInfinitesimallySymplectic MatrixFamily hcLe2 intToRat SubFamily EventuallyOnPositiveMultiples)
open MixedShimura2 (toSubmodule2 scaledBoxBudget matrixBlock jacobiBlockMatrix e3 IsPowerProductForm ReducedFourVertexData tau2 local_rules FixesLowVectors IsLowFixingSymplectic)
variable {n g r : ℕ} {D : ActionCompatibilityData n} {μ₀ μ μ' : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲)

theorem main_of_finiteness_inputs {β δ} (h : ∀ x, ∃ y, e.ρ y * β = β * e.ρ x ∧ e.α *ᵥ y = δ *ᵥ e.α *ᵥ x) : ∃ γ, IsTranslationBound e β δ γ := by
  choose y p q using h
  have c : ∀ k, (of fun i k => y (Pi.single k 1) i) *ᵥ Pi.single k 1 = y (Pi.single k 1) := fun k => mulVec_single_one _ k
  refine ⟨of fun i k => y (Pi.single k 1) i, toLin'.injective ((Pi.basisFun ℚ _).ext fun k => ?_), fun x =>
    LinearMap.congr_fun (f := LinearMap.mulRight ℚ β ∘ₗ e.ρ ∘ₗ mulVecLin _) (g := LinearMap.mulLeft ℚ β ∘ₗ e.ρ)
      ((Pi.basisFun ℚ _).ext fun k => ?_) x⟩
  · simp only [Pi.basisFun_apply, toLin'_apply, ← mulVec_mulVec, c, q]
  · simp only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply, c]; exact p _
theorem eventually_integral_of_translation_bound : EventuallyOnPositiveMultiples fun M => ∀ β β' δ γ, IsTranslationBound e β δ γ → β * β' = 1 → Support2 M (β - 1) → Support2 2⁻¹ β' → Support2 M (δ - 1) → Support2 1 γ := by
  obtain ⟨l, hl⟩ := (e.ρ.prod e.α.mulVecLin).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun x y h => inj e (congrArg Prod.fst h) (congrArg Prod.snd h))
  obtain ⟨N, hN, h1⟩ := exists_pos_of_eventually_div (linear_preserves_congruence (f := fun X => of fun i (_ : Unit) => (l ∘ₗ .inl ℚ _ _) X i)
    ⟨fun _ _ => by rw [map_add]; rfl, fun _ _ => by rw [map_smul]; rfl⟩ one_pos)
  refine eventually_mono (eventually_and2 (linear_preserves_congruence (f := fun X : SquareMatrix B.D.n ℚ => LinearMap.toMatrix' (l ∘ₗ .inr ℚ _ _) * X * e.α)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos) (eventually_forall_finite fun k => linear_preserves_congruence
      (f := fun X => X * e.ρ (Pi.single k 1) - e.ρ (Pi.single k 1) * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ (Nat.mul_pos hN two_pos)))
    ?_
  rintro M - ⟨h2, h3⟩ β β' δ γ h i p p' q
  suffices Support2 (1 : ℕ) (γ - 1) by simpa using this.one2.add one_supported_on_one
  intro j k
  have := LinearMap.congr_fun hl ((γ - 1) *ᵥ Pi.single k 1)
  change l (e.ρ _, e.α.mulVecLin _) = _ at this
  rw [← Prod.fst_add_snd (_, _), map_add] at this
  convert add_mem (h1 _ (((h3 k _ p).mul p').mono 1 (by simp)) j ()) (h2 _ q j k) using 1
  have c1 : ∀ v, e.ρ ((γ - 1) *ᵥ v) = ((β - 1) * e.ρ v - e.ρ v * (β - 1)) * β' := fun v => by
    rw [show (β - 1) * e.ρ v - e.ρ v * (β - 1) = (e.ρ (γ *ᵥ v) - e.ρ v) * β by rw [sub_mul (e.ρ _), h.2]; noncomm_ring, mul_assoc, i, mul_one,
      sub_mulVec, one_mulVec, map_sub]
  have c2 : ∀ v, (LinearMap.toMatrix' (l ∘ₗ .inr ℚ _ _) * (δ - 1) * e.α) *ᵥ v = l (0, e.α *ᵥ (γ - 1) *ᵥ v) := fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← toLin'_apply (LinearMap.toMatrix' _), toLin'_toMatrix', sub_mulVec, sub_mulVec, mulVec_sub, h.flagWeightsSatisfy_of_poly,
      one_mulVec, one_mulVec]; rfl
  exact .trans (by simp) ((congrFun this j).symm.trans (congrArg₂ (· + ·) (congrArg (fun X => l (X, 0) j) (c1 _))
    ((congrFun (c2 _) j).symm.trans (congrFun (mulVec_single_one _ k) j))))
def FirstAuxIndex : Matrix (SymplecticIndex g × SymplecticIndex g) (Fin n) ℚ :=
  LinearMap.toMatrix' (⟨⟨vec, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ symplecticBlock e)
theorem vectorized_block_mulVec (x : Vec2 n ℚ) : FirstAuxIndex e *ᵥ x = vec (symplecticBlock e x * J (Fin g) ℚ) := by rw [← toLin'_apply, FirstAuxIndex, toLin'_toMatrix']; rfl
theorem cast_kronecker_block_diagonal {a b : Type} (X : Matrix a a ℚ) (Y : Matrix b b ℚ) :
    hqMem3 ℝ (fromBlocks (X ⊗ₖ X) 0 0 Y) = fromBlocks (hqMem3 ℝ X ⊗ₖ hqMem3 ℝ X) 0 0 (hqMem3 ℝ Y) := by
  ext (i | i) (j | j) <;> simp [hqMem3]
theorem kronecker_block_sub_one_supported {a b : Type} [DecidableEq a] [DecidableEq b] {q} {X : Matrix a a ℚ} {Y : Matrix b b ℚ} (p : Support2 q (X - 1)) (p' : Support2 1 X)
    (h : Support2 q (Y - 1)) : Support2 q (fromBlocks (X ⊗ₖ X) 0 0 Y - 1) := by
  rw [← fromBlocks_one, ← one_kronecker_one]
  rintro (i | i) (j | j)
  · convert add_mem (mem_zmultiples_of_eq_mul (q' := q) 1 (by simp) (mul_mem_zmultiples_mul (p i.1 j.1) (p' i.2 j.2)))
      (mem_zmultiples_of_eq_mul 1 (by simp) (mul_mem_zmultiples_mul (one_supported_on_one i.1 j.1) (p i.2 j.2))) using 1
    change X i.1 j.1 * X i.2 j.2 - (1 : Matrix a a ℚ) i.1 j.1 * (1 : Matrix a a ℚ) i.2 j.2 = _
    simp only [Matrix.sub_apply]; ring
  exacts [sub_mem (zero_mem _) (zero_mem _), sub_mem (zero_mem _) (zero_mem _), h i j]
variable (a : OptimalSubvarietyInputs) (h₀ : μ₀ ∈ periodPoints2 D)
include a
section
variable {e} {F : Fin r → Matrix (Fin n) (SymplecticIndex g) ℚ} (hF : IsColumnSplitting e F)
include hF
theorem IsColumnSplitting.exists_intertwiner_iff_commutes {A : MatrixFamily g ℚ} : (∃ u : SquareMatrix n ℚ, ∀ j, A * valClosure e j = valClosure e j * u) ↔ ∀ i j, A * (valClosure e i * F j) = valClosure e i * F j * A := by
  refine ⟨fun ⟨u, h⟩ i j => ?_, fun h => ?_⟩
  · rw [← mul_one (_ * A), ← hF.1, Finset.mul_sum, ← Matrix.mul_assoc, h, Finset.sum_eq_single j (fun k _ o => ?_) (by simp)]
    all_goals rw [mul_assoc, ← Matrix.mul_assoc A, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (valClosure e i) (F j), hF.2.2]
    exacts [by rw [if_pos rfl, column_mul_grade_one_projection e a], by simp [o.symm]]
  · rcases isEmpty_or_nonempty (Fin r) with o | ⟨⟨k⟩⟩
    · exact ⟨0, o.elim⟩
    · refine ⟨F k * A * valClosure e k, fun j => ?_⟩
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, Matrix.mul_assoc, hF.2.2, if_pos rfl, column_mul_grade_one_projection e a]
include h₀
theorem IsColumnSplitting.column_section_commutes_period (m : μ ∈ hermitianDomain2 D μ₀) (i j) : hqMem3 ℝ (valClosure e i * F j) * hcLe2 (tau2 (e.σ μ).1) = hcLe2 (tau2 (e.σ μ).1) * hqMem3 ℝ (valClosure e i * F j) :=
  matrix_ext_of_map_dual_eq fun φ => by
    rw [map_rat_matrix_mul, map_dual_mul_ratCast, period_probe_eq_leading_block e a m]
    refine ((hF.exists_intertwiner_iff_commutes a).1 ⟨(ad D.L ℚ (φ ∘ realScaledPeriod μ) - slotDegree D ℚ (φ ∘ realScaledPeriod μ) • 1) * hMulBound6 D ℚ, fun j => matrix_ext_of_mul_vec fun v => ?_⟩ i j).symm
    conv_lhs => rw [← column_mul_grade_one_projection e a]
    simp only [← mulVec_mulVec, (mul_translation_block_eq_iff e).1 (transformedAction e a h₀ _ (projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one v)).1), sub_mulVec, smul_mulVec, one_mulVec]
end
theorem neg_symplectic_mul_period_posDef (m : μ ∈ hermitianDomain2 D μ₀) : (hqMem3 ℝ (-J (Fin g) ℚ) * hcLe2 (tau2 (e.σ μ).1)).PosDef := by
  rw [show hqMem3 ℝ (-J (Fin g) ℚ) = -hqMem3 ℝ (J (Fin g) ℚ) from Matrix.ext fun _ _ => Rat.cast_neg _, cast_symplectic_form, neg_mul]
  exact ((a.G.f.hCoefficientNorm g).1 _ (sigma_coordinates e m).1.1.2).2.2.1
include h₀
theorem block_posDef_and_intertwining (m : μ ∈ hermitianDomain2 D μ₀) {θ} (h : θ = fromBlocks (hcLe2 (tau2 (e.σ μ).1) ⊗ₖ hcLe2 (tau2 (e.σ μ).1)) 0 0 (twistMatrix B.D.L (e.σ μ).2)) :
    (hqMem3 ℝ (fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-killingMatrix2 B.D.L ℚ)) * θ).PosDef ∧
      θ * hqMem3 ℝ (fromRows (FirstAuxIndex e) e.α) = hqMem3 ℝ (fromRows (FirstAuxIndex e) e.α) * (1 + (2 : ℝ)⁻¹ • ad D.L ℝ (realScaledPeriod μ) ^ 2) := by
  subst h
  have sq : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} {A : Matrix ι (Fin n) ℝ}, N * A = A * ad D.L ℝ (realScaledPeriod μ) →
      (1 + (2 : ℝ)⁻¹ • N ^ 2) * A = A * (1 + (2 : ℝ)⁻¹ • ad D.L ℝ (realScaledPeriod μ) ^ 2) := fun h => by
    simp only [pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  constructor
  · simp only [cast_kronecker_block_diagonal, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul]
    refine posDef_fromBlocks_diag3 ((neg_symplectic_mul_period_posDef e a m).kronecker (neg_symplectic_mul_period_posDef e a m)) ?_
    rw [show hqMem3 ℝ (-killingMatrix2 B.D.L ℚ) = -hqMem3 ℝ (killingMatrix2 B.D.L ℚ) from Matrix.ext fun _ _ => Rat.cast_neg _, S.ratCastMatrix_killing, neg_mul]
    exact (connectedComponentIn_subset _ _ (sigma_coordinates e m).1.2).2
  · rw [show hqMem3 ℝ (fromRows (FirstAuxIndex e) e.α) = fromRows (hqMem3 ℝ (FirstAuxIndex e)) (hqMem3 ℝ e.α) by ext (i | i) j <;> rfl, fromBlocks_mul_fromRows, fromRows_mul]
    simp only [Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [← sq (N := 1 ⊗ₖ hcLe2 (tau2 (e.σ μ).1) + hcLe2 (tau2 (e.σ μ).1) ⊗ₖ 1) (matrix_ext_of_map_dual_eq fun φ => ?_)]
      · congr 1
        simp only [pow_two, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one, ((a.G.f.hCoefficientNorm g).1 _ (sigma_coordinates e m).1.1.2).1, tau2]
        rw [← neg_one_smul ℝ (1 : MatrixFamily g ℝ), kronecker_smul, smul_kronecker, one_kronecker_one]
        module
      · rw [map_rat_matrix_mul, map_dual_mul_ratCast, S.functional_comp_ad_mulVec, show Matrix.map _ φ = 1 ⊗ₖ (hcLe2 (tau2 (e.σ μ).1)).map φ + (hcLe2 (tau2 (e.σ μ).1)).map φ ⊗ₖ 1 by
          ext; simp [one_apply, apply_ite φ], period_probe_eq_leading_block e a m]
        refine matrix_ext_of_mul_vec fun v => ?_
        simp only [← mulVec_mulVec, vectorized_block_mulVec, add_mulVec, kronecker_mulVec_vec, (bracket_block_components e a h₀ _ _).1, mul_assoc, symplectic_form_mul_transpose (rho_block_decomposition e a _).2.1, ← vec_add]
        congr 1
        simp [sub_mul, sub_eq_add_neg, add_mul, mul_assoc]
    · rw [← sq (N := ad B.D.L ℝ (hqMem3 ℝ e.α *ᵥ realScaledPeriod μ)) (matrix_ext_of_map_dual_eq fun φ => by rw [map_rat_matrix_mul, map_dual_mul_ratCast, S.functional_comp_ad_mulVec, S.functional_comp_ad_mulVec, dual_comp_ratCast_mulVec, (e.monoElt _).2.1]),
        alpha_real_scaled_period e m, ad_smul, smul_pow, smul_smul, twistMatrix]
      norm_num
theorem eventually_lift_symplectic_and_translation_blocks : EventuallyOnPositiveMultiples fun M => ∀ μ ∈ hermitianDomain2 D μ₀, ∀ μ' ∈ hermitianDomain2 D μ₀, ∀ (γ : SubFamily g) δ, PureShimura2.IsAut2 B.D.L B.D.y₀ δ → Siegel2.CongruentMod M γ.1 1 → sameValueAt M δ.1 1 →
    hqMem3 ℝ (intToRat γ.1) * hcLe2 (tau2 (e.σ μ).1) = hcLe2 (tau2 (e.σ μ').1) * hqMem3 ℝ (intToRat γ.1) → (e.σ μ').2 = act2 δ (e.σ μ).2 → ∀ x,
      (∃ y, symplecticBlock e y = intToRat γ.1 * symplecticBlock e x * (intToRat γ.1)⁻¹ ∧ e.α *ᵥ y = castMap2 δ *ᵥ e.α *ᵥ x) ∧ intToRat γ.1 * translationBlock e x ∈ LinearMap.range (translationBlock e) := by
  obtain ⟨F, hF⟩ := exists_column_splitting e a
  refine eventually_mono (eventually_and2 (congruence_preserves_column_span (fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-killingMatrix2 B.D.L ℚ)) ?_ (fromRows (FirstAuxIndex e) e.α))
    (eventually_forall_finite fun i => eventually_forall_finite fun j => eventually_commute_of_intertwining (-J (Fin g) ℚ) (valClosure e i * F j))) ?_
  · rw [fromBlocks_transpose, ← kroneckerMap_transpose, transpose_neg, transpose_neg, killing_matrix_transpose, J_transpose]
    ext (i | i) (j | j) <;> simp
  rintro M - ⟨h, h'⟩ μ m μ' m' γ δ d p q c y x
  have s := ((a.G.f.hLTwo g).2.1 γ).1
  have s' : (intToRat γ.1)ᵀ * -J (Fin g) ℚ * intToRat γ.1 = -J (Fin g) ℚ := by rw [mul_neg, neg_mul, SymplecticGroup.mem_iff'.1 s]
  have p : Support2 M (intToRat γ.1 - 1) := supportedOn_sub_one_of_dvd p
  constructor
  · obtain ⟨u, hu⟩ := h (fromBlocks (intToRat γ.1 ⊗ₖ intToRat γ.1) 0 0 (castMap2 δ)) (fromBlocks (intToRat γ⁻¹.1 ⊗ₖ intToRat γ⁻¹.1) 0 0 (castMap2 δ⁻¹)) _ _ _ _
      (by simp [fromBlocks_multiply, ← mul_kronecker_mul, (rational_symplectic_mul_inv γ).1, (rational_matrix_mul_inv δ).1, -SymplecticGroup.coe_inv]) (kronecker_block_sub_one_supported p (int_cast_supported_on_one _) (supportedOn_sub_one_of_dvd q))
      (.matrixBlock (((int_cast_supported_on_one _).tensor2 (int_cast_supported_on_one _)).mono 1 (by simp)) supportedOn_zero supportedOn_zero (int_cast_supported_on_one _))
      (by simp only [fromBlocks_transpose, ← kroneckerMap_transpose, fromBlocks_multiply, ← mul_kronecker_mul, s', transpose_zero,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rw [mul_neg, neg_mul, (hLe4 d).killingMatrix2 (rational_matrix_mul_inv δ).1])
      (block_posDef_and_intertwining e a h₀ m rfl).1 (block_posDef_and_intertwining e a h₀ m' rfl).1 (block_posDef_and_intertwining e a h₀ m rfl).2 (block_posDef_and_intertwining e a h₀ m' rfl).2 (by
        simp only [cast_kronecker_block_diagonal, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, c]
        rw [y, act2, ← cast_rational_matrix_eq_int_cast, (hRatioBound5.1 (hLe4 d)).twistMatrix (g' := hqMem3 ℝ (castMap2 δ⁻¹)) (by rw [← ratCastMatrix_mul2, (rational_matrix_mul_inv δ).1, ratCastMatrix_one]), mul_assoc, ← ratCastMatrix_mul2,
          (rational_matrix_mul_inv δ).2, ratCastMatrix_one, mul_one])
    rw [fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at hu
    simp only [Matrix.zero_mul, add_zero, zero_add] at hu
    refine ⟨u *ᵥ x, ?_, by rw [mulVec_mulVec, ← hu.2, mulVec_mulVec]⟩
    have := congrArg (· *ᵥ x) hu.1
    simp only [← mulVec_mulVec, vectorized_block_mulVec, kronecker_mulVec_vec, vec_inj] at this
    rw [SymplecticGroup.inv_eq_symplectic_inv _ s]
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ + symplecticBlock e (u *ᵥ x) * J_squared (Fin g) ℚ
  · obtain ⟨u, hu⟩ := (hF.exists_intertwiner_iff_commutes a).2 fun i j => h' i j _ _ _ _ (rational_symplectic_mul_inv γ).1 p (int_cast_supported_on_one _) s' (neg_symplectic_mul_period_posDef e a m') (hF.column_section_commutes_period a h₀ m i j) (hF.column_section_commutes_period a h₀ m' i j) c
    exact ⟨u *ᵥ x, ((mul_translation_block_eq_iff e).2 fun j => by rw [mulVec_mulVec, hu, mulVec_mulVec]).symm⟩
theorem grade_two_translation_lift {s} (h : s ∈ G D ℚ 2) : IsTranslationBound e (jacobiBlockMatrix 1 0 (hOrderAux e s)) 1 (1 + ad D.L ℚ s) := by
  refine ⟨by rw [Matrix.mul_add, (e.monoElt s).2.1, alpha_eq_zero_of_positive_grade e h, ad_zero]; simp, fun x => ?_⟩
  rw [add_mulVec, one_mulVec, ad_mul_vec_antisymm, ad_mulVec_of_grade_two (weight_zero_or_degree_one h₀) x h, ← neg_smul, map_add, map_smul, rho_eq_block_matrix e a h₀ x, complex_rho_grade_two_blocks e a h,
    ((a.l.hML2 g r).1 ℚ _ _ _ _ _ _ _ _ _).1, powAct a (one_mem _) _ _ _ _ _ (rho_block_decomposition e a x).2.1]
  simp [scaledBoxBudget]
theorem dual_apply_sum_mul_eval : EventuallyOnPositiveMultiples fun M => ∀ μ ∈ hermitianDomain2 D μ₀, ∀ μ' ∈ hermitianDomain2 D μ₀, ∀ (β : SubFamily (g + r)) δ, FixesLowVectors β → PureShimura2.IsAut2 B.D.L B.D.y₀ δ →
    Siegel2.CongruentMod M (MixedShimura2.castBlock β.1) 1 → (∀ i j, (M : ℤ) ∣ β.1 (e3 g r (.inl i)) (.inr (Fin.natAdd g j))) → sameValueAt M δ.1 1 →
      e.σ μ' = (Siegel2.act2 β.1 (e.σ μ).1, act2 δ (e.σ μ).2) → ∃ γ, Support2 1 γ ∧ IsTranslationBound e (intToRat β.1) (castMap2 δ) γ := by
  refine eventually_mono (eventually_and2 (eventually_and2 (eventually_lift_symplectic_and_translation_blocks e a h₀) (eventually_integral_of_translation_bound e)) (Q := (2 ∣ ·)) ⟨2, two_pos, fun _ _ h => h⟩)
    ?_
  rintro M - ⟨⟨h, h'⟩, k, hk⟩ μ m μ' m' β δ p d c1 c2 hCompat w
  obtain ⟨-, γ, b, c, e1, e2⟩ := (a.l.hOptimalInput g r).2.2.1 β p
  have s := ((a.G.f.hLTwo g).2.1 γ).1
  have hb : Support2 M (b.map (Int.cast : ℤ → ℚ)) := by
    rw [← (congrArg (submatrixLinearMap _ _) e2).trans (submatrix_vector_block ..)]
    exact supportedOn_of_dvd (Z := β.1.submatrix _ _) c2
  have hc := int_cast_supported_on_one c
  generalize b.map (Int.cast : ℤ → ℚ) = b, c.map (Int.cast : ℤ → ℚ) = c at e2 hb hc
  have key := fun (φ : ℂ →ₗ[ℚ] ℚ) t A v S (u : e.ρ (φ ∘ ((2 * I) • μ)) = toSubmodule2 t A v S) (i : IsInfinitesimallySymplectic A) => blocks_eq_of_rho_eq e a (x := φ ∘ ((2 * I) • μ'))
    ((IsUnit.of_mul_eq_one _ (e2 ▸ (rational_symplectic_mul_inv β).1)).mul_right_cancel (.trans (by
      have := congrArg (Matrix.map · φ) (graph_equivariant_under_action a p (sigma_coordinates e m).1.1).2
      simp only [map_rat_matrix_mul, map_dual_mul_ratCast, show Siegel2.act2 β.1 (e.σ μ).1 = _ from (congrArg Prod.fst w).symm, (sigma_coordinates e m).2.2, (sigma_coordinates e m').2.2, map_scalar_extension] at this
      rwa [← e2, ← u]) (powAct a s b ((2 : ℚ)⁻¹ • c) t v S i)))
  replace h := h μ m μ' m' γ δ d (e1 ▸ c1) hCompat (matrix_ext_of_map_dual_eq fun φ => by
    rw [map_rat_matrix_mul, map_dual_mul_ratCast, period_probe_eq_leading_block e a m, period_probe_eq_leading_block e a m', show symplecticBlock e (φ ∘ realScaledPeriod μ') = _ from (key (φ ∘ₗ reLm.restrictScalars ℚ) _ _ _ _ (rho_eq_block_matrix e a h₀ _)
      (rho_block_decomposition e a _).2.1).1, inv_eq_right_inv (rational_symplectic_mul_inv γ).1, mul_assoc, (rational_symplectic_mul_inv γ).2, mul_one]; rfl) (congrArg Prod.snd w)
  have r1 : ∀ x, ∀ v ∈ LinearMap.range (translationBlock e), symplecticBlock e x * v ∈ LinearMap.range (translationBlock e) := by
    rintro x _ ⟨y, rfl⟩
    exact ⟨_, by rw [← transformedAction e a h₀ x (projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one y)).1, (blocks_of_graded_projections e a y).2.1]⟩
  have r2 : ∀ v ∈ LinearMap.range (translationBlock e), ∀ v' ∈ LinearMap.range (translationBlock e), scaledBoxBudget v v' ∈ LinearMap.range (hOrderAux e) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, by rw [← pairing_eq_central_block_of_bracket e a h₀ (projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one x)).1 (projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one y)).1, (blocks_of_graded_projections e a y).2.1, (blocks_of_graded_projections e a x).2.1]⟩
  obtain ⟨φ, q⟩ := exists_uniform_period_probe e a
  obtain ⟨-, hAddEq, hKeyAux⟩ := key φ _ _ _ _ (q μ m _ rfl).1 (by simp [IsInfinitesimallySymplectic])
  simp only [mul_zero, zero_mul, Matrix.zero_mul, sub_zero, one_smul, (pairing_zero_left_right_and_self _).2.1, smul_zero, mul_one, smul_smul] at hAddEq hKeyAux
  have hBMemRange : b ∈ LinearMap.range (translationBlock e) := by
    rw [← sub_eq_iff_eq_add'.2 hAddEq]; exact sub_mem ⟨_, rfl⟩ (h _).2
  obtain ⟨z, hz⟩ : (2 : ℚ)⁻¹ • c ∈ LinearMap.range (hOrderAux e) := Submodule.smul_mem _ _ (by
    rw [mul_inv_cancel₀ two_ne_zero, one_smul] at hKeyAux
    rw [← sub_eq_iff_eq_add'.2 hKeyAux]; exact sub_mem ⟨_, rfl⟩ (add_mem ⟨_, rfl⟩ (r2 _ hBMemRange _ (h _).2)))
  rw [← (blocks_of_graded_projections e a z).2.2] at hz
  have hZSpec := rho_inv_mul_rho (D := D) z
  generalize BinaryPolynomial2 D ℚ *ᵥ z = z at hz hZSpec
  obtain ⟨u, hu⟩ := main_of_finiteness_inputs e (β := jacobiBlockMatrix (intToRat γ.1) b 0) (δ := castMap2 δ) fun x => by
    obtain ⟨⟨y, hYSpec, y2⟩, hSubmoduleMem⟩ := h x
    obtain ⟨v, hVEq⟩ := add_mem (sub_mem hSubmoduleMem (r1 y _ hBMemRange)) (Submodule.smul_mem _ (-slotDegree D ℚ x) hBMemRange)
    obtain ⟨t, ht⟩ := sub_mem (add_mem (LinearMap.mem_range_self _ x) (r2 _ hBMemRange _ hSubmoduleMem)) (Submodule.smul_mem _ (2 : ℚ)⁻¹ (r2 _ hBMemRange _ (r1 y _ hBMemRange)))
    obtain ⟨u, u1, hUSpec⟩ := mk e a (-slotDegree D ℚ x) y v t
    exact ⟨u, by rw [rho_eq_block_matrix e a h₀ x, powAct a s _ _ _ _ _ (rho_block_decomposition e a x).2.1, u1, hVEq, ht, hYSpec, smul_zero, add_zero], hUSpec.trans y2⟩
  have e3 : jacobiBlockMatrix 1 0 (hOrderAux e z) * jacobiBlockMatrix (intToRat γ.1) b 0 = intToRat β.1 := by
    rw [(((a.l.hOptimalInput g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, e2, hz]; simp [scaledBoxBudget]
  have hDiffHalfBound : Support2 2⁻¹ (jacobiBlockMatrix 1 (0 : IsPowerProductForm g r ℚ) (hOrderAux e z) - 1) :=
    block_transform_sub_one_supported (by simpa using supportedOn_zero) supportedOn_zero (by simpa using supportedOn_zero) (by simpa [hz] using hc.scaleChain 2⁻¹)
  have hAdOneBound : Support2 1 (ad D.L ℚ z) := by
    have := e.localShiftPoint z hZSpec fun i j => by
      obtain ⟨k, hk⟩ := hDiffHalfBound i j
      rw [complex_rho_grade_two_blocks e a hZSpec, show toSubmodule2 0 0 0 (hOrderAux e z) i j = (jacobiBlockMatrix 1 (0 : IsPowerProductForm g r ℚ) (hOrderAux e z) - 1) i j by
        obtain ⟨i, rfl⟩ := (MixedShimura2.e3 g r).surjective i
        obtain ⟨j, rfl⟩ := (MixedShimura2.e3 g r).surjective j
        rcases i with i | i | i <;> rcases j with j | j | j <;> simp [jacobiBlockMatrix, toSubmodule2, matrixBlock, one_apply], ← hk]
      simp [mul_left_comm]
    intro i j
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_mem fun k _ => ⟨(z k).num * D.L.c k i j, by simp [Rat.coe_int_num_of_den_eq_one (this k)]⟩
  refine ⟨_, (one_supported_on_one.add hAdOneBound).realSquareMatrix (h' _ (intToRat β⁻¹.1 * jacobiBlockMatrix 1 0 (hOrderAux e z)) _ _ hu (mul_eq_one_comm.1 (by rw [mul_assoc, e3, (rational_symplectic_mul_inv β).2]))
    (block_transform_sub_one_supported (supportedOn_sub_one_of_dvd (e1 ▸ c1)) hb ((hb.translateWitt.realSquareMatrix symplectic_form_supported_one).realSquareMatrix (int_cast_supported_on_one _)) (supportedOn_zero.sub2 ((((hb.translateWitt.realSquareMatrix symplectic_form_supported_one).mul hb).scaleChain _).mono k ?_)))
    ((int_cast_supported_on_one _).mul_of_left_integral ?_) (supportedOn_sub_one_of_dvd hCompat)), by simpa [e3] using (grade_two_translation_lift e a h₀ hZSpec).mul hu⟩
  · rw [hk]; push_cast; ring
  · simpa using hDiffHalfBound.add (one_supported_on_one.mono 2 (by simp))
end MixedShimura3.ProjectiveVarieties2
