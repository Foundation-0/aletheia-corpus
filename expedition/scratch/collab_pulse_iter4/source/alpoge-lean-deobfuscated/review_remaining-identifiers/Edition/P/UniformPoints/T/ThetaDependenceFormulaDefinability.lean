/- Reading edition
Shows that the binary polynomial condition is equivalent to an encoded chart witness and
that this and the theta dependence conditions are uniformly definable formulas over
families of complex parameters.
-/

import P.UniformPoints.B.BlockCoordinateFormulaDefinability
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints2.PointCountEncoding
open MvPolynomial Complexes.FirstOrder3 SmoothHypersurfaces2.Vojta.Definable2
open SmoothHypersurfaces2.Vojta (HasBoundedRationalExpression HasBoundedAlgebraicRelation GridBoundary HasBoundedImplicitDerivative RestrictsWithDiagonal base_scale_input scaledAndReciprocalFamily)

section cmFieldPropertiesProof
variable {ι : Type} [Fintype ι] {s r : ℕ} (n : ℕ) (y : ι → ℂ) (η : Fin s ⊕ Fin r → ℂ) (m : ℕ) (f : ℂ) (a : Fin n → ℂ) (η' q : Option (Fin r) → ℂ)
def HasJacobianChartIdentity (A B : MvPolynomial (Option (Fin r)) ℂ) (i : Fin r) (v : Fin r → Fin r → ℂ) : Prop := q (some i) = 0 ∧
  (∀ j, ∃ v', HasBoundedImplicitDerivative n (Sum.elim a (η' ∘ some)) (η (.inr j)) (Sum.elim v' (v · j))) ∧ eval η' B = η' (some i) * eval η' A * f * (Matrix.of v).det ^ m
def HasBoundedChartPresentation : Prop := (∀ l, HasBoundedAlgebraicRelation n y (a l)) ∧ (∀ o, HasBoundedAlgebraicRelation n y (q o)) ∧ (∀ o, HasBoundedRationalExpression n (Sum.elim a η) (η' o)) ∧ (∀ o, HasBoundedRationalExpression n (Sum.elim a η') (η o)) ∧
  (∃ χ, IsThetaSystemPolynomial n y χ ∧ Irreducible χ ∧ eval η' χ = 0 ∧ eval q χ = 0 ∧ eval q (pderiv none χ) ≠ 0) ∧
  ∃ A, IsThetaSystemPolynomial n y A ∧ ∃ B, IsThetaSystemPolynomial n y B ∧ eval q B ≠ 0 ∧ ∃ i v, HasJacobianChartIdentity n η m f a η' q A B i v
theorem exists_binary_poly_iff_chart_witness : (∃ a η' q, HasBoundedChartPresentation n y η m f a η' q) ↔ encodedChartWitness n y η m f :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    ⟨fun ⟨h1, h2, h3, h4, ⟨χ, c1, c2, hCount10, hCoeffLe20, hDegLe74⟩, A, hWeight25, B, hBound96, h5, i, v, hFinal44⟩ => ⟨χ, A, B, i, v, h1, fun o => ⟨h2 o, h3 o⟩, h4, c1, hWeight25, hBound96, c2, hCount10, hCoeffLe20, hDegLe74, h5, hFinal44⟩,
      fun ⟨χ, A, B, i, v, h1, h2, h4, c1, hWeight25, hBound96, c2, hCount10, hCoeffLe20, hDegLe74, h5, hFinal44⟩ =>
        ⟨h1, fun o => (h2 o).1, fun o => (h2 o).2, h4, ⟨χ, c1, c2, hCount10, hCoeffLe20, hDegLe74⟩, A, hWeight25, B, hBound96, h5, i, v, hFinal44⟩⟩
end cmFieldPropertiesProof

structure ChartFormulaInputs (Γ : EncodedContext) (n m s r : Γ.α → ℕ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) (f : Γ.α → ℂ) (c : ∀ a, Fin (n a) → ℂ) (η' q : ∀ a, Option (Fin (r a)) → ℂ) : Prop where
  hn : bigN Γ n
  hm : bigN Γ m
  hs : bigN Γ s
  hr : bigN Γ r
  hη : Vec2 Γ η
  hf : AdmissibleSubspaceSequence Γ f
  hc : Vec2 Γ c
  hDefinable8 : Vec2 Γ η'
  hq : Vec2 Γ q

variable {Γ : EncodedContext} {ι κ : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)] [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] {n m s r : Γ.α → ℕ} {y : ∀ a, ι a → ℂ}
  {η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ} {f : Γ.α → ℂ} {c : ∀ a, Fin (n a) → ℂ} {η' q : ∀ a, Option (Fin (r a)) → ℂ} (K : Complexes.FirstOrder3.GaloisBasis)
include K
theorem isFormula_exists_square_site (t : IsPrimrecBoundedIndex Γ ι) (t' : IsPrimrecBoundedIndex Γ κ) (hn : bigN Γ n) (hy : Vec2 Γ y) {Φ : ∀ a, MvPolynomial (κ a) ℂ → Prop}
    (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ P : ∀ z, MvPolynomial (κ (σ z)) ℂ, IsDefinablePolynomialFamily Δ P → IsFormula Δ fun z => Φ (σ z) (P z)) : IsFormula Γ fun a => ∃ P, IsThetaSystemPolynomial (n a) (y a) P ∧ Φ a P := by
  have w := isType_fin_arrow2 K (isType_option2 K t') hn
  refine isFormula_congr (isFormula_exists_vector K w (Φ := fun a x => (∀ l, HasBoundedAlgebraicRelation (n a) (y a) (x l)) ∧ Φ a (polyOfCoeffs9 x)) fun Δ σ μ x hx => ?_)
    fun _ => ⟨fun ⟨x, h1, h2⟩ => ⟨_, ⟨x, h1, rfl⟩, h2⟩, fun ⟨_, ⟨x, h1, e⟩, h2⟩ => ⟨x, h1, e ▸ h2⟩⟩
  have t₁ := is_index_comp K μ t
  have t₂ := is_index_comp K μ t'
  have w₁ := is_index_comp K μ w
  have n₁ := is_nat_comp K μ hn
  have y₁ := flattenMatrix K μ hy
  have a1 := is_formula_forall_bounded_annihilator K t₁ w₁ n₁ y₁ hx
  have p := isPolyFamily_wordPoly K t₂ n₁ hx
  have a2 := h Δ σ μ _ p
  exact (isFormula_and2 K a1 a2 :)

variable (D : ChartFormulaInputs Γ n m s r η f c η' q)
include D
theorem dominated_restrict_along_map {Δ : EncodedContext} {σ : Δ.α → Γ.α} (μ : HomogeneousSelfMap Γ Δ σ) : ChartFormulaInputs Δ (fun z => n (σ z)) (fun z => m (σ z)) (fun z => s (σ z)) (fun z => r (σ z)) (fun z => η (σ z))
    (fun z => f (σ z)) (fun z => c (σ z)) (fun z => η' (σ z)) fun z => q (σ z) :=
  ⟨(is_nat_comp K μ D.hn :), (is_nat_comp K μ D.hm :), (is_nat_comp K μ D.hs :), (is_nat_comp K μ D.hr :), (flattenMatrix K μ D.hη :), (is_scalar_comp K μ D.hf :), (flattenMatrix K μ D.hc :), (flattenMatrix K μ D.hDefinable8 :), (flattenMatrix K μ D.hq :)⟩
theorem isFormula_theta_dependence {A B : ∀ a, MvPolynomial (Option (Fin (r a))) ℂ} (hA : IsDefinablePolynomialFamily Γ A) (hB : IsDefinablePolynomialFamily Γ B) {i : ∀ a, Fin (r a)} (hi : Datum2 Γ i) {v : ∀ a, Fin (r a) → Fin (r a) → ℂ} (hWitness : weights5 Γ v) :
    IsFormula Γ fun a => HasJacobianChartIdentity (n a) (η a) (m a) (f a) (c a) (η' a) (q a) (A a) (B a) (i a) (v a) := by
  have yr := isType_fin K D.hr
  have hTypeFin := isType_fin K D.hn
  have yo := isType_option2 K yr
  have hScaleChain := scaleChain K hTypeFin yr
  have hIndexSome := isIndex_some K hi
  have a1 := is_formula_eq_zero K (isScalar_apply K D.hq hIndexSome)
  have z := is_vector_sum_elim K hTypeFin D.hc (admissible_comp_some K D.hDefinable8)
  have e := is_vector_comp_inr K D.hη
  have hv' : Vec2 Γ fun a (p : Fin (r a) × Fin (r a)) => v a p.1 p.2 := hWitness
  have a2 : IsFormula Γ fun a => ∀ j, ∃ v', HasBoundedImplicitDerivative (n a) (Sum.elim (c a) (η' a ∘ some)) (η a (.inr j)) (Sum.elim v' (v a · j)) :=
    isFormula_forall_index K yr (Φ := fun a j => ∃ v', HasBoundedImplicitDerivative (n a) (Sum.elim (c a) (η' a ∘ some)) (η a (.inr j)) (Sum.elim v' (v a · j))) fun Δ σ μ j hj => by
      have n₁ := is_index_comp K μ hTypeFin
      refine isFormula_exists_vector K n₁ (Φ := fun w v' => HasBoundedImplicitDerivative (n (σ w)) (Sum.elim (c (σ w)) (η' (σ w) ∘ some)) (η (σ w) (.inr (j w))) (Sum.elim v' (v (σ w) · (j w)))) fun Θ θ μ' v' hx => ?_
      have M := computable_comp3 K μ μ'
      have s₂ := is_index_comp K M hScaleChain
      have y₂ := is_index_comp K M hTypeFin
      have n₂ := is_nat_comp K M D.hn
      have z₂ := flattenMatrix K M z
      have j₂ := isIndex_comp K μ' hj
      have e₂ := isScalar_apply_comp K M e j₂
      have v₂ := flattenMatrix K M hv'
      have v₃ := admissible_fix_second_index K v₂ j₂
      have hSubmodule := is_vector_sum_elim K y₂ hx v₃
      have a := isFormula_boundedRelative K s₂ n₂ z₂ e₂ hSubmodule
      exact a
  have d := (SmoothHypersurfaces2.Vojta.definable_closure_properties K).2.2.2 Γ r (fun a p => v a p.1 p.2) D.hr hv'
  have a3 := isFormula_scalar_eq K (isScalar_eval K yo hB D.hDefinable8) (isScalar_mul K (isScalar_mul K (isScalar_mul K (isScalar_apply K D.hDefinable8 hIndexSome) (isScalar_eval K yo hA D.hDefinable8)) D.hf) (isScalar_pow K d D.hm))
  have a := isFormula_and2 K a1 (isFormula_and2 K a2 a3)
  exact a
theorem isFormula_exists_theta_dependence {A B : ∀ a, MvPolynomial (Option (Fin (r a))) ℂ} (hA : IsDefinablePolynomialFamily Γ A) (hB : IsDefinablePolynomialFamily Γ B) :
    IsFormula Γ fun a => ∃ i v, HasJacobianChartIdentity (n a) (η a) (m a) (f a) (c a) (η' a) (q a) (A a) (B a) i v := by
  have yr := isType_fin K D.hr
  refine isFormula_exists_index K yr fun Δ σ μ i hi => ?_
  have y₁ := is_index_comp K μ yr
  refine isFormula_exists_matrix K y₁ y₁ fun Θ θ μ' v hWitness => ?_
  have M := computable_comp3 K μ μ'
  have D' := dominated_restrict_along_map K D M
  have A' := is_polynomial_comp K M hA
  have B' := is_polynomial_comp K M hB
  have i' := isIndex_comp K μ' hi
  have a := isFormula_theta_dependence K D' A' B' i' hWitness
  exact a
theorem isFormula_binary_polynomial (t : IsPrimrecBoundedIndex Γ ι) (hy : Vec2 Γ y) : IsFormula Γ fun a => HasBoundedChartPresentation (n a) (y a) (η a) (m a) (f a) (c a) (η' a) (q a) := by
  have yr := isType_fin K D.hr
  have hTypeFin := isType_fin K D.hn
  have yo := isType_option2 K yr
  have ye := scaleChain K (isType_fin K D.hs) yr
  have a1 := is_formula_forall_bounded_annihilator K t hTypeFin D.hn hy D.hc
  have a2 := is_formula_forall_bounded_annihilator K t yo D.hn hy D.hq
  have a3 := isFormula_forall_rational_expr K (scaleChain K hTypeFin ye) yo D.hn (is_vector_sum_elim K hTypeFin D.hc D.hη) D.hDefinable8
  have hChainResult := isFormula_forall_rational_expr K (scaleChain K hTypeFin yo) ye D.hn (is_vector_sum_elim K hTypeFin D.hc D.hDefinable8) D.hη
  have hSquareSite := isFormula_exists_square_site K t yo D.hn hy (Φ := fun a χ => Irreducible χ ∧ eval (η' a) χ = 0 ∧ eval (q a) χ = 0 ∧ eval (q a) (pderiv none χ) ≠ 0) fun Δ σ μ χ hχ => by
    have D' := dominated_restrict_along_map K D μ
    have o := is_index_comp K μ yo
    have hAnalytic50 := ((K.right_base_of_compatible_forms Δ _ o).2 χ hχ).2.2
    have hFormula10 := is_formula_eq_zero K (isScalar_eval K o hχ D'.hDefinable8)
    have hTendsto := is_formula_eq_zero K (isScalar_eval K o hχ D'.hq)
    have d := isPolyFamily_pderiv K o hχ (isIndex_none K (Γ := Δ) (ι := fun z => Fin (r (σ z))))
    have hTendstoAux := isFormula_negation K (is_formula_eq_zero K (isScalar_eval K o d D'.hq))
    have a := isFormula_and2 K hAnalytic50 (isFormula_and2 K hFormula10 (isFormula_and2 K hTendsto hTendstoAux))
    exact a
  have hSquareSiteAux := isFormula_exists_square_site K t yo D.hn hy (Φ := fun a A => ∃ B, IsThetaSystemPolynomial (n a) (y a) B ∧ eval (q a) B ≠ 0 ∧ ∃ i v, HasJacobianChartIdentity (n a) (η a) (m a) (f a) (c a) (η' a) (q a) A B i v) fun Δ σ μ A hA => by
    have t₁ := is_index_comp K μ t
    have o₁ := is_index_comp K μ yo
    have n₁ := is_nat_comp K μ D.hn
    have y₁ := flattenMatrix K μ hy
    have a := isFormula_exists_square_site K t₁ o₁ n₁ y₁ (Φ := fun z B => eval (q (σ z)) B ≠ 0 ∧
      ∃ i v, HasJacobianChartIdentity (n (σ z)) (η (σ z)) (m (σ z)) (f (σ z)) (c (σ z)) (η' (σ z)) (q (σ z)) (A z) B i v) fun Θ θ μ' B hB => by
      have M := computable_comp3 K μ μ'
      have D' := dominated_restrict_along_map K D M
      have o := is_index_comp K M yo
      have A' := is_polynomial_comp K μ' hA
      have hAnalytic50 := isFormula_negation K (is_formula_eq_zero K (isScalar_eval K o hB D'.hq))
      have hFormula10 := isFormula_exists_theta_dependence K D' A' hB
      have a := isFormula_and2 K hAnalytic50 hFormula10
      exact a
    exact a
  have a := isFormula_and2 K a1 (isFormula_and2 K a2 (isFormula_and2 K a3 (isFormula_and2 K hChainResult (isFormula_and2 K hSquareSite hSquareSiteAux))))
  exact a
omit D in
theorem isFormula_encoded_chart_witness (t : IsPrimrecBoundedIndex Γ ι) (hn : bigN Γ n) (hm : bigN Γ m) (hs : bigN Γ s) (hr : bigN Γ r) (hy : Vec2 Γ y) (hη : Vec2 Γ η) (hf : AdmissibleSubspaceSequence Γ f) :
    IsFormula Γ fun a => encodedChartWitness (n a) (y a) (η a) (m a) (f a) := by
  have hTypeFin := isType_fin K hn
  have yo := isType_option2 K (isType_fin K hr)
  refine isFormula_congr ?_ fun a => exists_binary_poly_iff_chart_witness (n a) (y a) (η a) (m a) (f a)
  refine isFormula_exists_vector K hTypeFin fun Δ₁ σ₁ m₁ c hc => ?_
  have o₁ := is_index_comp K m₁ yo
  refine isFormula_exists_vector K o₁ fun Δ₂ σ₂ m₂ η' hDefinable8 => ?_
  have o₂ := is_index_comp K m₂ o₁
  refine isFormula_exists_vector K o₂ fun Δ σ m₃ q hq => ?_
  have M₂ := computable_comp3 K m₂ m₃
  have M := computable_comp3 K m₁ M₂
  have t' := is_index_comp K M t
  have y' := flattenMatrix K M hy
  have D : ChartFormulaInputs Δ (fun z => n (σ₁ (σ₂ (σ z)))) (fun z => m (σ₁ (σ₂ (σ z)))) (fun z => s (σ₁ (σ₂ (σ z)))) (fun z => r (σ₁ (σ₂ (σ z)))) (fun z => η (σ₁ (σ₂ (σ z))))
      (fun z => f (σ₁ (σ₂ (σ z)))) (fun z => c (σ₂ (σ z))) (fun z => η' (σ z)) q :=
    ⟨(is_nat_comp K M hn :), (is_nat_comp K M hm :), (is_nat_comp K M hs :), (is_nat_comp K M hr :), (flattenMatrix K M hη :), (is_scalar_comp K M hf :), (flattenMatrix K M₂ hc :), (flattenMatrix K m₃ hDefinable8 :), hq⟩
  have a := isFormula_binary_polynomial K D t' y'
  exact a
end UniformPoints2.PointCountEncoding

theorem UniformPoints2.PointCountEncoding.encoded_chart_formula_of_digit_sum (closure6 : Complexes.FirstOrder3.GaloisBasis) : UniformPoints2.encodedWitnessFirstOrder := fun _ _ _ _ t _ _ _ _ _ _ _ hn hm hs hr hy hη hf => UniformPoints2.PointCountEncoding.isFormula_encoded_chart_witness closure6 t hn hm hs hr hy hη hf
