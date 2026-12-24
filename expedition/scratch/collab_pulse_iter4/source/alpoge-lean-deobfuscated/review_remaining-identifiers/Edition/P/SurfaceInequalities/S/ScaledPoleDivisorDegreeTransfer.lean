/- Reading edition
Builds the divisor c times the polar part of div(y), bounds its Riemann–Roch space
dimension above and below by c·[F:k(y)] and genus terms, and uses this to transfer field
degrees along ultraproduct limits.
-/

import P.SurfaceInequalities.U.UltraproductTransferInterface

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers

namespace DegreeTheoryProof

open Module ValuedFunctionFields IntermediateField Filter
open scoped Classical

section One

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (L : FunctionFieldInputs)
include L

theorem order_one13 (P : Place5 k F) : P.order3 1 = 0 := by
  simpa using L.valZero k F P 1 one_ne_zero

theorem order_pow18 (P : Place5 k F) {a : F} (ha : a ≠ 0) (c : ℕ) : P.order3 (a ^ c) = c * P.order3 a := by
  induction c with
  | zero => simp [order_one13 L P]
  | succ c ih =>
    rw [pow_succ, L.existence3 k F P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem valuation_order_inv (P : Place5 k F) {a : F} (ha : a ≠ 0) : P.order3 a⁻¹ = -P.order3 a := by
  have h := L.existence3 k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, order_one13 L P] at h
  omega

theorem valuation_div_pow (P : Place5 k F) {f y : F} (hf : f ≠ 0) (hy : y ≠ 0) (c : ℕ) :
    P.order3 (f / y ^ c) = P.order3 f - c * P.order3 y := by
  rw [div_eq_mul_inv, L.existence3 k F P _ _ hf (inv_ne_zero (pow_ne_zero _ hy)),
    valuation_order_inv L P (pow_ne_zero _ hy), order_pow18 L P hy]
  ring

theorem principal_divisor_apply2 {y : F} (hy : y ≠ 0) (P : Place5 k F) : principalDivisor k y P = P.order3 y := by
  have h : (Function.support fun P : Place5 k F => P.order3 y).Finite := L.finiteSupport2 k F y hy
  unfold principalDivisor Divisor2.ofFunctionOrZero
  simp only [h, ↓reduceDIte]
  rfl

omit L

def scaledPoleDivisor (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (y : F) (c : ℕ) : Divisor2 k F :=
  (c : ℤ) • (principalDivisor k y).mapRange (fun n => max 0 (-n)) (by simp)

omit [IsCurveFunctionField k F] in
theorem scaledPoleDivisor_apply (y : F) (c : ℕ) (P : Place5 k F) :
    scaledPoleDivisor k y c P = c * max 0 (-(principalDivisor k y P)) := by
  simp [scaledPoleDivisor]

omit [IsCurveFunctionField k F] in
theorem scaledPoleDivisor_degree_eq (y : F) (c : ℕ) : (scaledPoleDivisor k y c).indexWeight = c * (principalDivisor k y).poleDegree := by
  unfold scaledPoleDivisor Divisor2.indexWeight Divisor2.poleDegree
  rw [Finsupp.sum_smul_index (by simp), Finsupp.sum_mapRange_index (by simp), Finsupp.mul_sum]

include L

theorem mem_space_scaledPoleDivisor_iff {y : F} (hy : y ≠ 0) (c : ℕ) (f : F) : f ∈ riemannRochSpace2 k (scaledPoleDivisor k y c) ↔
    ∀ P : Place5 k F, (y ∈ P.R → f ∈ P.R) ∧ (y ∉ P.R → f / y ^ c ∈ P.R) := by
  rw [L.spaceMono k F]
  refine forall_congr' fun P => ?_
  rw [scaledPoleDivisor_apply, principal_divisor_apply2 L hy, L.hMemIff k F P y, L.hMemIff k F P f, L.hMemIff k F P (f / y ^ c)]
  simp only [Place5.OrderAtLeast3, hy, false_or]
  by_cases hf : f = 0
  · simp [hf]
  have hq : f / y ^ c ≠ 0 := div_ne_zero hf (pow_ne_zero _ hy)
  simp only [hf, hq, false_or, valuation_div_pow L P hf hy]
  rcases le_or_gt 0 (P.order3 y) with h | h
  · rw [max_eq_left (by omega)]
    simp [h]
  · rw [max_eq_right (by omega)]
    have h' : ¬ 0 ≤ P.order3 y := by omega
    simp only [h', false_imp_iff, true_and, not_false_eq_true, forall_const]
    constructor <;> intro h2 <;> linarith

theorem finrank_space_scaledPoleDivisor_le {y : F} (hy : ∀ c : k, y ≠ algebraMap k F c) (c : ℕ) :
    (finrank k (riemannRochSpace2 k (scaledPoleDivisor k y c)) : ℤ) ≤ c * finrank k⟮y⟯ F + 1 := by
  obtain ⟨_, hp⟩ := L.poleDegree k F y hy
  have h := L.weightPos k F (scaledPoleDivisor k y c) (by rw [scaledPoleDivisor_degree_eq, hp]; positivity)
  rwa [scaledPoleDivisor_degree_eq, hp] at h

theorem finrank_space_scaledPoleDivisor_ge {y : F} (hy : ∀ c : k, y ≠ algebraMap k F c) (c : ℕ) :
    (c * finrank k⟮y⟯ F : ℤ) + 1 - genus2 k F ≤ finrank k (riemannRochSpace2 k (scaledPoleDivisor k y c)) := by
  obtain ⟨_, hp⟩ := L.poleDegree k F y hy
  obtain ⟨D, hD⟩ := L.valMul2 k F y hy
  have h := L.degreeMul k F ⟨y, D, hD⟩ (scaledPoleDivisor k y c)
  rw [scaledPoleDivisor_degree_eq, hp] at h
  have h0 : (0 : ℤ) ≤ finrank k (riemannRochSpace2 k ((⟨y, D, hD⟩ : Frame k F).K - scaledPoleDivisor k y c)) := by positivity
  linarith

omit L

theorem ne_const_of_span_top {y : F} {s : ℕ} (e : Fin s → F) (h : Submodule.span k⟮y⟯ (Set.range e) = ⊤) :
    ∀ c : k, y ≠ algebraMap k F c := by
  rintro c rfl
  have : Module.Finite k⟮algebraMap k F c⟯ F :=
    ⟨h ▸ Submodule.fg_span (Set.finite_range e)⟩
  have : FiniteDimensional k k⟮algebraMap k F c⟯ := adjoin.finiteDimensional isIntegral_algebraMap
  have : Module.Finite k F := Module.Finite.trans k⟮algebraMap k F c⟯ F
  obtain ⟨z, hz, _⟩ := IsCurveFunctionField.exists_transcendental5 (k := k) (F := F)
  exact hz (Algebra.IsAlgebraic.isAlgebraic z)

omit [IsCurveFunctionField k F] in
theorem finrank_le_of_span_top {y : F} {s : ℕ} (e : Fin s → F) (h : Submodule.span k⟮y⟯ (Set.range e) = ⊤) :
    finrank k⟮y⟯ F ≤ s := by
  have h1 := finrank_range_le_card (R := k⟮y⟯) e
  rw [Set.finrank, h, finrank_top, Fintype.card_fin] at h1
  exact h1

end One

section Auxiliary36

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}

theorem eventually_pole_condition_transfer [∀ i, Nonempty (Place5 k (F i))] (hL : EventuallyGeneratingHom U φ Φ)
    (hQ : ∀ Q : ∀ i, Place5 k (F i), IsEventuallyRegular U Φ Q ∨ ∃ P : Place5 k₀ F₀, IsLimitPlace U Φ Q P) {x f : F₀} {c : ℕ}
    (hf : ∀ P : Place5 k₀ F₀, (x ∈ P.R → f ∈ P.R) ∧ (x ∉ P.R → f / x ^ c ∈ P.R)) :
    ∀ᶠ i in U, ∀ Q : Place5 k (F i),
      (Φ i x ∈ Q.R → Φ i f ∈ Q.R) ∧ (Φ i x ∉ Q.R → Φ i f / Φ i x ^ c ∈ Q.R) := by
  refine eventually_forall_of_forall_choice U (fun i (Q : Place5 k (F i)) =>
    (Φ i x ∈ Q.R → Φ i f ∈ Q.R) ∧ (Φ i x ∉ Q.R → Φ i f / Φ i x ^ c ∈ Q.R)) fun Q => ?_
  have hd : ∀ᶠ i in U, Φ i (f / x ^ c) = Φ i f / Φ i x ^ c := by
    filter_upwards [hL.hom.isBetweenAt_of_affine f (x ^ c), hL.hom.pow x c] with i h1 h2
    rw [h1, h2]
  rcases hQ Q with hF | ⟨P, hP⟩
  · filter_upwards [hF f, hF (f / x ^ c), hd] with i h1 h2 h3
    exact ⟨fun _ => h1, fun _ => h3 ▸ h2⟩
  · by_cases hx : x ∈ P.R
    · filter_upwards [(hP f).mp ((hf P).1 hx), (hP x).mp hx] with i h1 h2
      exact ⟨fun _ => h1, fun h => absurd h2 h⟩
    · have hx' : ∀ᶠ i in U, Φ i x ∉ (Q i).R :=
        Ultrafilter.eventually_not.mpr fun h => hx ((hP x).mpr h)
      filter_upwards [(hP _).mp ((hf P).2 hx), hd, hx'] with i h1 h2 h3
      exact ⟨fun h => absurd h h3, fun _ => h2 ▸ h1⟩

end Auxiliary36

end DegreeTheoryProof

open Module ValuedFunctionFields IntermediateField Filter DegreeTheoryProof

theorem degree_theory_step : DegreeTheoryOfInputs := by
  intro L _ hI hC hS I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL x hx
  have : ∀ i, Nonempty (Place5 k (F i)) := fun i =>
    have := L.liftExt k (F i); Infinite.nonempty _
  obtain ⟨hfin, _⟩ := L.poleDegree k₀ F₀ x hx
  have hS2 := hS I U k₀ F₀ k F φ Φ hL x _ (fun j => Module.finBasis k₀⟮x⟯ F₀ j)
    (by simp [Basis.span_eq])
  have hx0 : x ≠ 0 := fun h => hx 0 (by simp [h])
  have := L.finiteDim k₀ F₀ (scaledPoleDivisor k₀ x (genus2 k₀ F₀ + 1))
  let b := Module.finBasis k₀ (riemannRochSpace2 k₀ (scaledPoleDivisor k₀ x (genus2 k₀ F₀ + 1)))
  let f : Fin (finrank k₀ (riemannRochSpace2 k₀ (scaledPoleDivisor k₀ x (genus2 k₀ F₀ + 1)))) → F₀ := fun j => b j
  have hfi : LinearIndependent k₀ f := b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hEquiv := fun j => (mem_space_scaledPoleDivisor_iff L hx0 _ (f j)).mp (b j).2
  have hEventually := eventually_all.mpr fun j => eventually_pole_condition_transfer U hL
    (fun Q => (hC I U k₀ F₀ k F φ Φ hL Q).1) (hEquiv j)
  have hind := hI I U k₀ F₀ k F φ Φ hL _ f hfi
  have hlo := finrank_space_scaledPoleDivisor_ge L hx (genus2 k₀ F₀ + 1)
  filter_upwards [hS2, hEventually, hind] with i h1 h2 h3
  have hy := ne_const_of_span_top _ h1
  refine ⟨hy, ?_⟩
  have hle := finrank_le_of_span_top _ h1
  have hy0 : Φ i x ≠ 0 := fun h => hy 0 (by simp [h])
  have hyi := finrank_space_scaledPoleDivisor_le L hy (genus2 k₀ F₀ + 1)
  have := L.finiteDim k (F i) (scaledPoleDivisor k (Φ i x) (genus2 k₀ F₀ + 1))
  have hmem : ∀ j, Φ i (f j) ∈ riemannRochSpace2 k (scaledPoleDivisor k (Φ i x) (genus2 k₀ F₀ + 1)) := fun j =>
    (mem_space_scaledPoleDivisor_iff L hy0 _ _).mpr (h2 j)
  have hm := LinearIndependent.fintype_card_le_finrank
    (b := fun j => (⟨Φ i (f j), hmem j⟩ : riemannRochSpace2 k (scaledPoleDivisor k (Φ i x) (genus2 k₀ F₀ + 1))))
    (LinearIndependent.of_comp (Submodule.subtype _) h3)
  rw [Fintype.card_fin] at hm
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hlt' : (finrank k⟮Φ i x⟯ (F i) : ℤ) + 1 ≤ finrank k₀⟮x⟯ F₀ := by exact_mod_cast hlt
  have hm' : (finrank k₀ (riemannRochSpace2 k₀ (scaledPoleDivisor k₀ x (genus2 k₀ F₀ + 1))) : ℤ) ≤
      finrank k (riemannRochSpace2 k (scaledPoleDivisor k (Φ i x) (genus2 k₀ F₀ + 1))) := by exact_mod_cast hm
  push_cast at hlo hyi
  have hg : (0 : ℤ) ≤ genus2 k₀ F₀ := by positivity
  nlinarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers
