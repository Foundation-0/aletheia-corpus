/- Reading edition
Expresses pole degree as a finite sum of negative orders over places, proves finiteness of
support and a sigma splitting of finite sums, then assembles a degree statement.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Local
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem neg_order_ite_eq (hC : FunctionFieldInputs) (P : Place5 k F) {g : F} (hg : g ≠ 0) (Q : k → Prop)
    (hQ : Q 0) : (if P.OrderAtLeast3 0 g⁻¹ ∧ Q (P.val g⁻¹) then P.order3 g⁻¹ else 0) = max 0 (-P.order3 g) := by
  have hi : P.order3 g⁻¹ = -P.order3 g := P.valuation_order_inv hC.existence3 hg
  have hg' : g⁻¹ ≠ 0 := inv_ne_zero hg
  rcases lt_trichotomy (P.order3 g) 0 with h | h | h
  · have h1 : P.OrderAtLeast3 1 g⁻¹ := (P.upperTail_iff_of_ne_zero hg').2 (by omega)
    have h0 : P.OrderAtLeast3 0 g⁻¹ := P.bounded_mono232 (by norm_num) h1
    have hValInvZero : P.val g⁻¹ = 0 := (P.val_eq_zero_iff hC h0).2 h1
    simp only [hValInvZero, h0, hQ, and_self, ite_true]
    rw [hi, max_eq_right (by omega)]
  · rw [h]
    split_ifs <;> simp [hi, h]
  · have hn : ¬P.OrderAtLeast3 0 g⁻¹ := by rw [P.upperTail_iff_of_ne_zero hg']; omega
    simp only [hn, false_and, ite_false]
    rw [max_eq_left (by omega)]

private theorem poleDegree_eq_finsum (hC : FunctionFieldInputs) {g : F} (hg : g ≠ 0) :
    (principalDivisor k g).poleDegree = ∑ᶠ P : Place5 k F, max 0 (-P.order3 g) := by
  unfold Divisor2.poleDegree Finsupp.sum
  rw [finsum_eq_sum_of_support_subset _ (s := (principalDivisor k g).support) ?_]
  · exact Finset.sum_congr rfl fun P _ => by rw [principal_divisor_apply2 hC.finiteSupport2 hg]
  · intro P hP
    rw [Function.mem_support] at hP
    rw [Finset.mem_coe, Finsupp.mem_support_iff, principal_divisor_apply2 hC.finiteSupport2 hg]
    intro h
    apply hP
    rw [h]
    simp

private theorem finite_pole_support (hC : FunctionFieldInputs) {g : F} (hg : g ≠ 0) :
    (Function.support fun P : Place5 k F => max 0 (-P.order3 g)).Finite := by
  refine (hC.finiteSupport2 k F g hg).subset fun P hP => ?_
  rw [Function.mem_support] at hP
  intro h
  apply hP
  rw [h]
  simp

end Local

private theorem finsum_sigma {ι : Type} [Fintype ι] {P : ι → Type} (ψ : (Σ i, P i) → ℤ)
    (h : ∀ i, (Function.support fun p : P i => ψ ⟨i, p⟩).Finite) :
    ∑ᶠ β, ψ β = ∑ i, ∑ᶠ p : P i, ψ ⟨i, p⟩ := by
  rw [finsum_eq_sum_of_support_subset ψ (s := Finset.univ.sigma fun i => (h i).toFinset) ?_,
    Finset.sum_sigma]
  · refine Finset.sum_congr rfl fun i _ => (finsum_eq_sum_of_support_subset _ ?_).symm
    intro p hp
    simpa using hp
  · rintro ⟨i, p⟩ hβ
    simpa using hβ

theorem pole_degree_statement_holds : PoleDegreeAdditiveStep := by
  intro hC hG hK hReduction L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have K := hK L Ω F b S V hb hV
  have hGaussUnitInv : ∀ (w : Valuation F ℝ≥0) (z : F), IsGaussValuation2 b w z → w z = 1 ∧ IsGaussValuation2 b w z⁻¹ ∧
      (∀ c : Ω, z ≠ algebraMap Ω F c) ∧ ∀ u e : Ω, b u = 1 → b e ≤ 1 →
        IsGaussValuation2 b w (algebraMap Ω F u * z + algebraMap Ω F e) :=
    fun w z => (hG L Ω F b hb w z).2
  have hGaussUnitF : ∀ i, IsGaussValuation2 b (V.v i) f := fun i => (hf (V.v i)).2 ⟨i, rfl⟩
  have hvf : ∀ i, V.v i f = 1 := fun i => (hGaussUnitInv _ _ (hGaussUnitF i)).1
  obtain ⟨i0⟩ := S.pos
  have hfNeZero : f ≠ 0 := by
    have := (hGaussUnitInv _ _ (hGaussUnitF i0)).2.2.1 0
    rwa [map_zero] at this
  have hlist : EnumeratesGaussValuations b V.v f⁻¹ := by
    intro w
    rw [← hf w]
    constructor
    · intro h
      have := (hGaussUnitInv w f⁻¹ h).2.1
      rwa [inv_inv] at this
    · intro h
      exact (hGaussUnitInv w f h).2.1
  have hvfInv : ∀ i, V.v i f⁻¹ = 1 := fun i => by rw [map_inv₀, hvf i, inv_one]
  have key := hReduction L Ω F b S V hb hV f⁻¹ f⁻¹ 0 hlist hvfInv
  have hL : ∑ᶠ (x : Place5 Ω F) (_ : x.OrderAtLeast3 0 f⁻¹ ∧ b (x.val f⁻¹ - algebraMap L Ω 0) < 1), x.order3 f⁻¹ =
      ∑ᶠ x : Place5 Ω F, max 0 (-x.order3 f) := by
    refine finsum_congr fun x => ?_
    rw [finsum_eq_if]
    exact neg_order_ite_eq hC x hfNeZero (fun c => b (c - algebraMap L Ω 0) < 1) (by simp)
  have hRedInv : ∀ i, V.red i f⁻¹ = (V.red i f)⁻¹ := fun i => K.inv i f (hvf i)
  have hg0 : ∀ i, V.red i f ≠ 0 := fun i h => by
    have := (hV.regularMem i f (le_of_eq (hvf i))).1 h
    rw [hvf i] at this
    exact lt_irrefl _ this
  have hR : ∑ᶠ (β : S.ComponentPlace) (_ : V.IsRegular3 f⁻¹ β ∧ V.ev β f⁻¹ = 0), β.2.order3 (V.red β.1 f⁻¹) =
      ∑ᶠ β : S.ComponentPlace, max 0 (-β.2.order3 (V.red β.1 f)) := by
    refine finsum_congr fun β => ?_
    rw [finsum_eq_if]
    unfold ReductionData5.IsRegular3 ReductionData5.ev
    rw [hRedInv β.1]
    exact neg_order_ite_eq hC β.2 (hg0 β.1) (fun c => c = 0) rfl
  rw [poleDegree_eq_finsum hC hfNeZero, ← hL, key, hR,
    finsum_sigma _ fun i => finite_pole_support hC (hg0 i)]
  exact Finset.sum_congr rfl fun i _ => (poleDegree_eq_finsum hC (hg0 i)).symm

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
