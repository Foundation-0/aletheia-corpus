/- Reading edition
Establishes formula closure under bounded quantification and proves definability of point
counting hypotheses, block conditions and polynomial tests used in segment outputs.
-/

import P.UniformPoints.T.ThetaDependenceFormulaDefinability
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints2.PointCountEncoding
open MvPolynomial Complexes.FirstOrder3 SmoothHypersurfaces2.Vojta.Definable2
open SmoothHypersurfaces2.Vojta (HasBoundedRationalExpression HasBoundedAlgebraicRelation GridBoundary HasBoundedImplicitDerivative RestrictsWithDiagonal base_scale_input scaledAndReciprocalFamily)

theorem not_forall_eval_zero_iff_ne_zero {σ : Type} (A : MvPolynomial σ ℂ) : (¬ ∀ x, eval x A = 0) ↔ A ≠ 0 :=
  not_congr ⟨fun h => MvPolynomial.funext fun x => (h x).trans (map_zero _).symm, fun h x => by rw [h, map_zero]⟩

variable {Γ : EncodedContext} {n m C N s r u : Γ.α → ℕ} {κ : ∀ a, Fin (C a) → ℂ} {e : Γ.α → ℕ → ℂ} {ξ : ∀ a, Fin (N a) → ℂ} {η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ}
  {f : ∀ a, Option (Fin (r a)) → ℂ} (K : Complexes.FirstOrder3.GaloisBasis)
include K
theorem nat_pair_definable (h : bigN Γ n) (h' : bigN Γ u) : bigN Γ fun a => (n a).pair (u a) := (K.num.1 Γ n u h h').1 Nat.pair Primrec₂.natPair
theorem bounded_forall_is_formula (hn : bigN Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ i, bigN Δ i → IsFormula Δ fun z => Φ (σ z) (i z)) : IsFormula Γ fun a => ∀ i < n a, Φ a i := by
  refine isFormula_congr (isFormula_negation K (is_formula_exists_nat_le K hn (Φ := fun a i => i + 1 ≤ n a ∧ ¬ Φ a i) fun Δ σ μ i hi => ?_))
    fun _ => ⟨fun H i l => by_contra fun z => H ⟨i, l.le, l, z⟩, fun H ⟨i, _, l, z⟩ => z (H i l)⟩
  have n₁ := is_nat_comp K μ hn
  have a1 := le K (isNat_succ hi) n₁
  have a2 := isFormula_negation K (h Δ σ μ i hi)
  exact (isFormula_and2 K a1 a2 :)
theorem prefix_definable (he : Vec2 Γ e) : Vec2 Γ fun a => pre (e a) (n a) :=
  isVector_of_coords2 K (x := fun a => pre (e a) (n a)) fun Δ σ μ i hi => by
    have i' : bigN Δ fun z => (i z).1 := (isIndex_fin_iff K (n := fun z => n (σ z))).1 hi
    have a := isScalar_apply_comp K (ι := fun _ => ℕ) μ he i'
    exact a
theorem point_to_model_definable (hC : bigN Γ C) (hκ : Vec2 Γ κ) (he : Vec2 Γ e) (hu : bigN Γ u) : Vec2 Γ fun a => point2 (N a) (κ a) (e a) (u a) := by
  have y := isType_fin K hC
  refine isVector_of_coords2 K (x := fun a => point2 (N a) (κ a) (e a) (u a)) fun Δ σ μ j hj => ?_
  have y₁ := is_index_comp K μ y
  have j' : bigN Δ fun z => (j z).1 := (isIndex_fin_iff K (n := fun z => N (σ z))).1 hj
  have u₁ := is_nat_comp K μ hu
  have w := nat_pair_definable K u₁ j'
  refine isScalar_sum K y₁ (Φ := fun z l => κ (σ z) l * e (σ z) (((u (σ z)).pair (j z)).pair l)) fun Θ θ μ' l hl => ?_
  have M := computable_comp3 K μ μ'
  have l' : bigN Θ fun z => (l z).1 := (isIndex_fin_iff K (n := fun z => C (σ (θ z)))).1 hl
  have w₂ := is_nat_comp K μ' w
  have w₃ := nat_pair_definable K w₂ l'
  have hAnalytic50 := isScalar_apply_comp K M hκ hl
  have hFormula10 := isScalar_apply_comp K (ι := fun _ => ℕ) M he w₃
  exact (isScalar_mul K hAnalytic50 hFormula10 :)
theorem point_count_hypotheses_is_formula (hm : bigN Γ m) (hC : bigN Γ C) (hN : bigN Γ N) (hs : bigN Γ s) (hr : bigN Γ r) (hκ : Vec2 Γ κ) (hξ : Vec2 Γ ξ) (hη : Vec2 Γ η) (hf : Vec2 Γ f) :
    IsFormula Γ fun a => AdmissibleData2 (m a) (κ a) (ξ a) (η a) (f a) := by
  have hCType := isType_fin K hC
  have hNType := isType_fin K hN
  have yr := isType_fin K hr
  have ye := scaleChain K (isType_fin K hs) yr
  have a1 := isFormula_negation K (is_formula_eq_zero K (isScalar_apply K hf (isIndex_none K (Γ := Γ) (ι := fun a => Fin (r a)))))
  have a2 := is_formula_forall_bounded_annihilator K (scaleChain K hCType yr) ye hC (is_vector_sum_elim K hCType hκ (is_vector_comp_inr K hη)) hη
  have a3 := isFormula_forall_rational_expr K (scaleChain K hCType hNType) ye hC (is_vector_sum_elim K hCType hκ hξ) hη
  have hFormula11 := isFormula_forall_rational_expr K (scaleChain K hCType ye) (isType_option2 K yr) hC (is_vector_sum_elim K hCType hκ hη) hf
  have hForall := isFormula_congr (isFormula_and2 K a2 a3) fun _ => forall_and.symm
  have a := isFormula_and2 K (isFormula_pos K hr) (isFormula_and2 K (isFormula_pos K hm) (isFormula_and2 K a1 (isFormula_and2 K hForall hFormula11)))
  exact a
theorem exists_block_coordinate_is_formula {R : ℕ → ℕ → ℕ} (hR : Primrec₂ R) (hn : bigN Γ n) (he : Vec2 Γ e) : IsFormula Γ fun a => ∃ b ≤ n a, R (n a) b ≠ 0 ∧ HasRationalCertificate (R (n a) b - 1) b (n a) (pre (e a) (n a)) := by
  have y := isType_fin K hn
  have p := prefix_definable K (n := n) he
  refine is_formula_exists_nat_le K hn fun Δ σ μ b hb => ?_
  have y₁ := is_index_comp K μ y
  have n₁ := is_nat_comp K μ hn
  have p₁ := flattenMatrix K μ p
  have v : bigN Δ fun z => R (n (σ z)) (b z) := (K.num.1 Δ _ _ n₁ hb).1 R hR
  have w : bigN Δ fun z => R (n (σ z)) (b z) - 1 := (K.num.1 Δ _ _ v (constants6 1)).1 _ Primrec.nat_sub
  have a1 := isFormula_negation K (isFormula_index_eq K (ι := fun _ => ℕ) v (constants6 0))
  have a2 := isFormula_block_coordinate K y₁ w hb n₁ p₁
  exact (isFormula_and2 K a1 a2 :)
section
variable {ι : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι) (hn : bigN Γ n) {y : ∀ a, ι a → ℂ} (hy : Vec2 Γ y)
include t hn hy
theorem normalized_relation_is_formula (hr : bigN Γ r) (hf : Vec2 Γ f) : IsFormula Γ fun a => ∃ A ≠ 0, IsThetaSystemPolynomial (n a) (y a) A ∧ eval (fun i => f a (some i) / f a none) A = 0 := by
  have yr := isType_fin K hr
  have d := isScalar_apply K hf (isIndex_none K (Γ := Γ) (ι := fun a => Fin (r a)))
  have v : Vec2 Γ fun a (i : Fin (r a)) => f a (some i) / f a none :=
    isVector_of_coords2 K (x := fun a (i : Fin (r a)) => f a (some i) / f a none) fun Δ σ μ i hi => by
      have j := isIndex_some K hi
      have hAnalytic50 := isScalar_apply_comp K μ hf j
      have hFormula10 := is_scalar_comp K μ d
      exact (admissible_div K hAnalytic50 hFormula10 :)
  refine isFormula_congr (isFormula_exists_square_site K t yr hn hy (Φ := fun a A => (¬ ∀ x, eval x A = 0) ∧ eval (fun i => f a (some i) / f a none) A = 0) fun Δ σ μ A hA => ?_)
    fun _ => exists_congr fun A => ⟨fun h => ⟨(not_forall_eval_zero_iff_ne_zero A).1 h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, (not_forall_eval_zero_iff_ne_zero A).2 h.1, h.2.2⟩⟩
  have y₁ := is_index_comp K μ yr
  have v₁ := flattenMatrix K μ v
  have a1 : IsFormula Δ fun z => ∀ x, eval x (A z) = 0 :=
    isFormula_forall_vector K y₁ (Φ := fun z x => eval x (A z) = 0) fun Θ θ μ' x hx => by
      have y₂ := is_index_comp K μ' y₁
      have A₂ := is_polynomial_comp K μ' hA
      have b := isScalar_eval K y₂ A₂ hx
      exact (is_formula_eq_zero K b :)
  have a2 := is_formula_eq_zero K (isScalar_eval K y₁ hA v₁)
  exact (isFormula_and2 K (isFormula_negation K a1) a2 :)
theorem exists_coordinate_test_is_formula (hm : bigN Γ m) (hs : bigN Γ s) (hr : bigN Γ r) (hη : Vec2 Γ η) (hf : Vec2 Γ f) : IsFormula Γ fun a => ∃ o, encodedChartWitness (n a) (y a) (η a) (m a) (f a o) := by
  have yo := isType_option2 K (isType_fin K hr)
  refine isFormula_exists_index K yo (Φ := fun a o => encodedChartWitness (n a) (y a) (η a) (m a) (f a o)) fun Δ σ μ o ho => ?_
  have t₁ := is_index_comp K μ t
  have n₁ := is_nat_comp K μ hn
  have m₁ := is_nat_comp K μ hm
  have s₁ := is_nat_comp K μ hs
  have r₁ := is_nat_comp K μ hr
  have y₁ := flattenMatrix K μ hy
  have η₁ := flattenMatrix K μ hη
  have f₁ := isScalar_apply_comp K μ hf ho
  have a := isFormula_encoded_chart_witness K t₁ n₁ m₁ s₁ r₁ y₁ η₁ f₁
  exact a
theorem model_separation_is_formula (hC : bigN Γ C) (hN : bigN Γ N) (hκ : Vec2 Γ κ) (he : Vec2 Γ e) (hξ : Vec2 Γ ξ) : IsFormula Γ fun a => ∃ P, IsThetaSystemPolynomial (n a) (y a) P ∧
    ((eval (ξ a) P = 0 ∧ ∃ i ≤ n a, eval (point2 (N a) (κ a) (e a) i) P ≠ 0) ∨ eval (ξ a) P ≠ 0 ∧ ∀ i < (N a + 2) ^ (n a + 1), eval (point2 (N a) (κ a) (e a) i) P = 0) := by
  have hNType := isType_fin K hN
  have b : bigN Γ fun a => (N a + 2) ^ (n a + 1) := (isNat_pow K (isNat_add K hN (constants6 2)) (isNat_succ hn) :)
  refine isFormula_exists_square_site K t hNType hn hy fun Δ σ μ P hP => ?_
  have y₁ := is_index_comp K μ hNType
  have n₁ := is_nat_comp K μ hn
  have b₁ := is_nat_comp K μ b
  have ξ₁ := flattenMatrix K μ hξ
  have a1 := is_formula_eq_zero K (isScalar_eval K y₁ hP ξ₁)
  have w : ∀ Θ θ, HomogeneousSelfMap Δ Θ θ → ∀ i, bigN Θ i → IsFormula Θ fun z => eval (point2 (N (σ (θ z))) (κ (σ (θ z))) (e (σ (θ z))) (i z)) (P (θ z)) = 0 := fun Θ θ μ' i hi => by
    have M := computable_comp3 K μ μ'
    have y₂ := is_index_comp K M hNType
    have C₂ := is_nat_comp K M hC
    have κ₂ := flattenMatrix K M hκ
    have e₂ := flattenMatrix K (ι := fun _ => ℕ) M he
    have P₂ := is_polynomial_comp K μ' hP
    have x := point_to_model_definable K (N := fun z => N (σ (θ z))) C₂ κ₂ e₂ hi
    have v := isScalar_eval K y₂ P₂ x
    exact (is_formula_eq_zero K v :)
  have a2 := is_formula_exists_nat_le K n₁ (Φ := fun z i => eval (point2 (N (σ z)) (κ (σ z)) (e (σ z)) i) (P z) ≠ 0) fun Θ θ μ' i hi => isFormula_negation K (w Θ θ μ' i hi)
  have a3 := bounded_forall_is_formula K b₁ (Φ := fun z i => eval (point2 (N (σ z)) (κ (σ z)) (e (σ z)) i) (P z) = 0) w
  have a := isFormula_or K (isFormula_and2 K a1 a2) (isFormula_and2 K (isFormula_negation K a1) a3)
  exact a
end
end UniformPoints2.PointCountEncoding

open SmoothHypersurfaces2.Vojta.Definable2 UniformPoints2.PointCountEncoding in
theorem UniformPoints2.PointCountEncoding.segment_conditions_is_formula (closure6 : Complexes.FirstOrder3.GaloisBasis) : UniformPoints2.segmentOutputsFirstOrder := by
  intro Γ R n m C N s r κ e ξ η f hR hn hm hC hN hs hr hκ he hξ hη hf
  have hCType := isType_fin closure6 hC
  have t := scaleChain closure6 hCType (isType_fin closure6 hn)
  have y := is_vector_sum_elim closure6 hCType hκ (prefix_definable closure6 (n := n) he)
  have a0 := point_count_hypotheses_is_formula closure6 hm hC hN hs hr hκ hξ hη hf
  have a1 := normalized_relation_is_formula closure6 t hn y hr hf
  have a2 := exists_coordinate_test_is_formula closure6 t hn y hm hs hr hη hf
  have a3 := model_separation_is_formula closure6 t hn y hC hN hκ he hξ
  have hFormula11 := exists_block_coordinate_is_formula closure6 hR hn he
  have a := isFormula_imp closure6 a0 (isFormula_or closure6 a1 (isFormula_or closure6 a2 (isFormula_or closure6 a3 hFormula11)))
  exact a
