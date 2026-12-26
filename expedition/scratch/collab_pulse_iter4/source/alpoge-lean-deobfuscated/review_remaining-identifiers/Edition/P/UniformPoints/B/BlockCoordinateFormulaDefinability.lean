/- Reading edition
Establishes closure properties of admissible complex families, such as zero, division and
reindexing, and uses them to show Gram determinant bounds, padded tensors and block
coordinates are definable formulas.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.Hypersurfaces.D.DefinablePolynomialPredicates
import P.Hypersurfaces.D.DefinableFunctionClosure
import P.Hypersurfaces.D.DefinabilityOfDiagonalRestrictions
import P.Hypersurfaces.D.DefinabilityOfJacobianCertificates
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints2.PointCountEncoding
open MvPolynomial Complexes.FirstOrder3 SmoothHypersurfaces2.Vojta.Definable2
open SmoothHypersurfaces2.Vojta (HasBoundedRationalExpression HasBoundedAlgebraicRelation GridBoundary HasBoundedImplicitDerivative RestrictsWithDiagonal base_scale_input scaledAndReciprocalFamily)

def HasImplicitDerivativeRestriction {p c : ℕ} (b m : ℕ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ) (v : Fin c → Fin p → Fin p → ℂ) : Prop :=
  (∀ j, base_scale_input (u j) (v j) ≠ 0 ∧ ∀ i, HasBoundedImplicitDerivative b τ (u j i) fun a => v j a i) ∧ RestrictsWithDiagonal b (fun _ : Unit => (0 : ℂ)) (fun j => scaledAndReciprocalFamily (base_scale_input (u j) (v j) ^ m / f) τ (u j) 1) fun _ _ => 0
def HasBoundedTensorPresentation {ι : Type} [Fintype ι] {p c : ℕ} (E b n m : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ) : Prop :=
  CertificateConditions E b m τ u f ∧ HasBoundedRationalExpression n y f ∧ ∀ i, HasBoundedRationalExpression n y (τ i) ∧ ∀ j, HasBoundedRationalExpression n y (u j i)
theorem exists_coefficient_norm_iff_block {ι : Type} [Fintype ι] (E b n : ℕ) (y : ι → ℂ) :
    (∃ m ≤ b, ∃ p ≤ b, ∃ c ≤ b, ∃ (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ), HasBoundedTensorPresentation E b n m y τ u f) ↔ HasRationalCertificate E b n y :=
  ⟨fun ⟨m, _, p, _, c, _, h⟩ => ⟨m, p, c, h⟩, fun ⟨m, p, c, τ, u, f, h⟩ => ⟨m, h.1.2.2.2.1, p, h.1.2.1, c, h.1.2.2.1, τ, u, f, h⟩⟩

variable {Γ : EncodedContext} {ι κ : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)] {E b n m p c : Γ.α → ℕ} {f g : Γ.α → ℂ} (K : Complexes.FirstOrder3.GaloisBasis)
include K
theorem admissible_const_zero : AdmissibleSubspaceSequence Γ fun _ => (0 : ℂ) := isScalar_congr (K.termClosure_of_core.2.1 Γ (fun _ => 0) (index_const (0 : ℤ))) fun _ => Int.cast_zero
theorem admissible_vector_zero : Vec2 Γ fun a (_ : ι a) => (0 : ℂ) := admissible_const_zero K
theorem admissible_div (hf : AdmissibleSubspaceSequence Γ f) (hg : AdmissibleSubspaceSequence Γ g) : AdmissibleSubspaceSequence Γ fun a => f a / g a := SmoothHypersurfaces2.Vojta.JacobianCertificateFormulas.is_scalar_div (SmoothHypersurfaces2.Vojta.definable_closure_properties K) hf hg
theorem isFormula_pos (h : bigN Γ n) : IsFormula Γ fun a => 0 < n a := isFormula_congr (le K (constants6 1) h) fun _ => Nat.succ_le_iff
theorem admissible_fix_second_index {x : ∀ a, ι a × κ a → ℂ} (h : Vec2 Γ x) {j : ∀ a, κ a} (hj : Datum2 Γ j) : Vec2 Γ fun a l => x a (l, j a) :=
  isVector_of_coords2 K (x := fun a l => x a (l, j a)) fun Δ σ μ l hl => by
    have j' := isIndex_comp K μ hj
    have q := isIndex_pair K hl j'
    exact (isScalar_apply_comp K μ h q :)
theorem admissible_comp_some {x : ∀ a, Option (ι a) → ℂ} (h : Vec2 Γ x) : Vec2 Γ fun a => x a ∘ some :=
  isVector_of_coords2 K (x := fun a => x a ∘ some) fun Δ σ μ l hl => by
    have q := isIndex_some K hl
    have a := isScalar_apply_comp K μ h q
    exact a
theorem admissible_binary_values (hp : bigN Γ p) {u : ∀ a, Fin (p a) → ℂ} (hu : Vec2 Γ u) {x : ∀ a, Fin (p a) × Fin (p a) → ℂ} (hx : Vec2 Γ x) : AdmissibleSubspaceSequence Γ fun a => base_scale_input (u a) fun l i => x a (l, i) :=
  SmoothHypersurfaces2.Vojta.JacobianCertificateFormulas.is_scalar_binary_values_input K (SmoothHypersurfaces2.Vojta.definable_closure_properties K) (v := fun a l i => x a (l, i)) hp hu hx
section
variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] (t : IsPrimrecBoundedIndex Γ ι) (t' : IsPrimrecBoundedIndex Γ κ) (hn : bigN Γ n) {y : ∀ a, ι a → ℂ} (hy : Vec2 Γ y) {x : ∀ a, κ a → ℂ} (hx : Vec2 Γ x)
include t t' hn hy hx
theorem is_formula_forall_bounded_annihilator : IsFormula Γ fun a => ∀ w, HasBoundedAlgebraicRelation (n a) (y a) (x a w) :=
  isFormula_forall_index K t' (Φ := fun a w => HasBoundedAlgebraicRelation (n a) (y a) (x a w)) fun Δ σ μ w hw => by
    have t₁ := is_index_comp K μ t
    have n₁ := is_nat_comp K μ hn
    have y₁ := flattenMatrix K μ hy
    have v := isScalar_apply_comp K μ hx hw
    exact (isFormula_boundedAnnihilating K t₁ n₁ y₁ v :)
theorem isFormula_forall_rational_expr : IsFormula Γ fun a => ∀ w, HasBoundedRationalExpression (n a) (y a) (x a w) :=
  isFormula_forall_index K t' (Φ := fun a w => HasBoundedRationalExpression (n a) (y a) (x a w)) fun Δ σ μ w hw => by
    have t₁ := is_index_comp K μ t
    have n₁ := is_nat_comp K μ hn
    have y₁ := flattenMatrix K μ hy
    have v := isScalar_apply_comp K μ hx hw
    exact (isFormula_boundedRelation K t₁ n₁ y₁ v :)
end

section
variable (hb : bigN Γ b) (hm : bigN Γ m) (hp : bigN Γ p) (hc : bigN Γ c) {τ : ∀ a, Fin (p a) → ℂ} (hτ : Vec2 Γ τ) {u : ∀ a, Fin (c a) → Fin (p a) → ℂ} (hu : weights5 Γ u) (hf : AdmissibleSubspaceSequence Γ f)
include hb hm hp hc hτ hu hf
theorem isFormula_gram_bounds {x : ∀ a, Fin (c a) → Fin (p a) × Fin (p a) → ℂ} (hx : weights5 Γ x) : IsFormula Γ fun a => HasImplicitDerivativeRestriction (b a) (m a) (τ a) (u a) (f a) fun j l i => x a j (l, i) := by
  have yp := isType_fin K hp
  have hIsType := isType_fin K hc
  have J : Vec2 Γ fun a j => base_scale_input (u a j) fun l i => x a j (l, i) :=
    isVector_of_coords2 K (x := fun a j => base_scale_input (u a j) fun l i => x a j (l, i)) fun Δ σ μ j hj => by
      have p₁ := is_nat_comp K μ hp
      have u₁ := isMatrix_row K (isMatrix_comp K μ hu) hj
      have x₁ := isMatrix_row K (isMatrix_comp K μ hx) hj
      exact (admissible_binary_values K p₁ u₁ x₁ :)
  have a1 : IsFormula Γ fun a => ∀ j, (base_scale_input (u a j) fun l i => x a j (l, i)) ≠ 0 ∧ ∀ i, HasBoundedImplicitDerivative (b a) (τ a) (u a j i) fun l => x a j (l, i) :=
    isFormula_forall_index K hIsType (Φ := fun a j => (base_scale_input (u a j) fun l i => x a j (l, i)) ≠ 0 ∧ ∀ i, HasBoundedImplicitDerivative (b a) (τ a) (u a j i) fun l => x a j (l, i)) fun Δ σ μ j hj => by
      have p₁ := is_index_comp K μ yp
      have u₁ := isMatrix_row K (isMatrix_comp K μ hu) hj
      have x₁ := isMatrix_row K (isMatrix_comp K μ hx) hj
      have hFieldStep := isFormula_negation K (is_formula_eq_zero K (isScalar_apply_comp K μ J hj))
      have hDeltaProp : IsFormula Δ fun z => ∀ i, HasBoundedImplicitDerivative (b (σ z)) (τ (σ z)) (u (σ z) (j z) i) fun l => x (σ z) (j z) (l, i) :=
        isFormula_forall_index K p₁ (Φ := fun z i => HasBoundedImplicitDerivative (b (σ z)) (τ (σ z)) (u (σ z) (j z) i) fun l => x (σ z) (j z) (l, i)) fun Θ θ μ' i hi => by
          have M := computable_comp3 K μ μ'
          have p₂ := is_index_comp K M yp
          have b₂ := is_nat_comp K M hb
          have τ₂ := flattenMatrix K M hτ
          have hFirstStep := isScalar_apply_comp K μ' u₁ hi
          have x₂ := flattenMatrix K μ' x₁
          have x₃ := admissible_fix_second_index K x₂ hi
          exact (isFormula_boundedRelative K p₂ b₂ τ₂ hFirstStep x₃ :)
      exact (isFormula_and2 K hFieldStep hDeltaProp :)
  have yb := scaleChain K (isType_option2 K yp) (isType_option2 K (scaleChain K yp yp))
  have B : Vec2 Γ fun a (q : Fin (c a) × (Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)))) =>
      scaledAndReciprocalFamily ((base_scale_input (u a q.1) fun l i => x a q.1 (l, i)) ^ m a / f a) (τ a) (u a q.1) 1 q.2 :=
    isVector_of_coords2 K (x := fun a (q : Fin (c a) × (Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)))) =>
      scaledAndReciprocalFamily ((base_scale_input (u a q.1) fun l i => x a q.1 (l, i)) ^ m a / f a) (τ a) (u a q.1) 1 q.2) fun Δ σ μ q hq => by
      have d := (isIndex_prod_iff K).1 hq
      have p₁ := is_nat_comp K μ hp
      have m₁ := is_nat_comp K μ hm
      have f₁ := is_scalar_comp K μ hf
      have τ₁ := flattenMatrix K μ hτ
      have u₁ := isMatrix_row K (isMatrix_comp K μ hu) d.1
      have j₁ := isScalar_apply_comp K μ J d.1
      have s := admissible_div K (isScalar_pow K j₁ m₁) f₁
      have w := SmoothHypersurfaces2.Vojta.JacobianCertificateFormulas.is_vector_implicit_derivative_input K (SmoothHypersurfaces2.Vojta.definable_closure_properties K) p₁ s τ₁ u₁ (isScalar_one K)
      have a := isScalar_apply K w d.2
      exact a
  have a2 := SmoothHypersurfaces2.Vojta.diagonal_restriction_is_formula K (SmoothHypersurfaces2.Vojta.definable_closure_properties K) (hFirstProduct K) Γ (fun _ => Unit) (is_index_unit K) (fun a => Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a))) b c (fun _ _ => 0)
    (fun a j => scaledAndReciprocalFamily ((base_scale_input (u a j) fun l i => x a j (l, i)) ^ m a / f a) (τ a) (u a j) 1) (fun _ _ _ => 0) yb hb hc (admissible_const_zero K) B (admissible_const_zero K)
  have a := isFormula_and2 K a1 a2
  exact a
theorem isFormula_padded_tensor (hE : bigN Γ E) : IsFormula Γ fun a => CertificateConditions (E a) (b a) (m a) (τ a) (u a) (f a) := by
  have yp := isType_fin K hp
  have hIsType := isType_fin K hc
  have a1 : IsFormula Γ fun a => ∀ i, τ a i ≠ 0 := isFormula_forall_index K yp (Φ := fun a i => τ a i ≠ 0) fun Δ σ μ i hi => (isFormula_negation K (is_formula_eq_zero K (isScalar_apply_comp K μ hτ hi)) :)
  have a2 : IsFormula Γ fun a => ∃ v, HasImplicitDerivativeRestriction (b a) (m a) (τ a) (u a) (f a) v := by
    refine isFormula_congr (isFormula_exists_matrix K (isType_prod K yp yp) hIsType (Φ := fun a x => HasImplicitDerivativeRestriction (b a) (m a) (τ a) (u a) (f a) fun j l i => x j (l, i)) fun Δ σ μ x hx => ?_)
      fun _ => ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨v, h⟩ => ⟨fun j q => v j q.1 q.2, h⟩⟩
    have b₁ := is_nat_comp K μ hb
    have m₁ := is_nat_comp K μ hm
    have p₁ := is_nat_comp K μ hp
    have c₁ := is_nat_comp K μ hc
    have τ₁ := flattenMatrix K μ hτ
    have u₁ := isMatrix_comp K μ hu
    have f₁ := is_scalar_comp K μ hf
    have a := isFormula_gram_bounds K b₁ m₁ p₁ c₁ τ₁ u₁ f₁ hx
    exact a
  have a := isFormula_and2 K (isFormula_pos K hp) (isFormula_and2 K (le K hp hb) (isFormula_and2 K (le K hc hb) (isFormula_and2 K (le K hm hb) (isFormula_and2 K (isFormula_boundedGeneric K yp hE hτ) (isFormula_and2 K (isFormula_negation K (is_formula_eq_zero K hf)) (isFormula_and2 K a1 a2))))))
  exact a
theorem isFormula_coefficient_norm [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι) (hE : bigN Γ E) (hn : bigN Γ n) {y : ∀ a, ι a → ℂ} (hy : Vec2 Γ y) :
    IsFormula Γ fun a => HasBoundedTensorPresentation (E a) (b a) (n a) (m a) (y a) (τ a) (u a) (f a) := by
  have yp := isType_fin K hp
  have hSecondStep := isType_prod K (isType_fin K hc) yp
  have a1 := isFormula_padded_tensor K hb hm hp hc hτ hu hf hE
  have a2 := isFormula_boundedRelation K t hn hy hf
  have a3 := isFormula_forall_rational_expr K t yp hn hy hτ
  have hProdStep := isFormula_forall_rational_expr K t hSecondStep hn hy (x := fun a q => u a q.1 q.2) hu
  exact isFormula_congr (isFormula_and2 K a1 (isFormula_and2 K a2 (isFormula_and2 K a3 hProdStep))) fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h i => ⟨h.1 i, fun j => h.2 (j, i)⟩, fun h => ⟨fun i => (h i).1, fun q => (h q.2).2 q.1⟩⟩
end

theorem isFormula_block_coordinate [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι) (hE : bigN Γ E) (hb : bigN Γ b) (hn : bigN Γ n) {y : ∀ a, ι a → ℂ} (hy : Vec2 Γ y) :
    IsFormula Γ fun a => HasRationalCertificate (E a) (b a) (n a) (y a) := by
  refine isFormula_congr ?_ fun a => exists_coefficient_norm_iff_block (E a) (b a) (n a) (y a)
  refine is_formula_exists_nat_le K hb fun Δ₁ σ₁ m₁ m hm => ?_
  have b₁ := is_nat_comp K m₁ hb
  refine is_formula_exists_nat_le K b₁ fun Δ₂ σ₂ m₂ p hp => ?_
  have b₂ := is_nat_comp K m₂ b₁
  refine is_formula_exists_nat_le K b₂ fun deltaSet σ₃ m₃ c hc => ?_
  have p₃ := is_nat_comp K m₃ hp
  have y₃ := isType_fin K p₃
  refine isFormula_exists_vector K y₃ fun vecArg σ₄ m₄ τ hτ => ?_
  have y₄ := is_index_comp K m₄ y₃
  have c₄ := is_index_comp K m₄ (isType_fin K hc)
  refine isFormula_exists_matrix K y₄ c₄ fun matArg σ₅ multiplier u hu => ?_
  refine isFormula_exists_scalar K fun Δ σ mIndex f hf => ?_
  have M₅ := computable_comp3 K multiplier mIndex
  have M₄ := computable_comp3 K m₄ M₅
  have M₃ := computable_comp3 K m₃ M₄
  have M₂ := computable_comp3 K m₂ M₃
  have M := computable_comp3 K m₁ M₂
  have b' := is_nat_comp K M hb
  have m' := is_nat_comp K M₂ hm
  have p' := is_nat_comp K M₃ hp
  have c' := is_nat_comp K M₄ hc
  have τ' := flattenMatrix K M₅ hτ
  have u' := isMatrix_comp K mIndex hu
  have t' := is_index_comp K M t
  have E' := is_nat_comp K M hE
  have n' := is_nat_comp K M hn
  have y' := flattenMatrix K M hy
  have a := isFormula_coefficient_norm K b' m' p' c' τ' u' hf t' E' n' y'
  exact a
end UniformPoints2.PointCountEncoding

theorem UniformPoints2.PointCountEncoding.block_coordinates_first_order_holds (closure6 : Complexes.FirstOrder3.GaloisBasis) : UniformPoints2.blockCoordinatesFirstOrder := fun _ _ _ _ t _ _ _ _ hE hb hn hy => UniformPoints2.PointCountEncoding.isFormula_block_coordinate closure6 t hE hb hn hy
