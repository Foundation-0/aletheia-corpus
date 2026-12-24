/- Reading edition
Uses dimension bounds and vanishing criteria to relate generalized Wronskians of form
families on small points by bounded algebraic constants, and derives simultaneous bounded
rescalings of families sharing a power expansion.
-/

import P.SpecialPoints.H.HomogeneousRelationDerivativeRows
import P.SpecialPoints.B.BoundedCoefficientVanishingPolynomials
import P.SpecialPoints.A.AlgebraicHeightBoundsForPowers

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
open PureShimura2 PureShimuraBounds2.K Matrix MvPolynomial Filter Topology ModelValuationsAndHeights.K
open W (domainComplexDimension reindexRat)
open Morphism3 (hom)
variable {D : Datum2} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ} {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ} {y₀ : Vec2 D.n ℝ}
  {η : Vec2 D.n ℝ → Fin r → ℂ} {𝒞 : Vec2 D.n ℝ → Prop}
theorem embed2 [Fintype κ] (c : complementDigitSum D β cd) (z : ScaleAtLeast65536 Z) {V : Vec2 D.n ℝ → κ → ℂ} (coordForm : ∀ i, D.IsAutomorphicForm M w (V · i)) (I₀ : Fin (domainComplexDimension D + 1) → κ)
    (m₀ : y₀ ∈ D.X) (n₀ : W.directionalJetDet D β (fun x => V x ∘ I₀) y₀ ≠ 0) (hd : d₀ = (domainComplexDimension D + 1) * (Δ * (w * (domainComplexDimension D + 1) + 1) ^ domainComplexDimension D + 1))
    (l : domainComplexDimension D + 1 + 1 ≤ Z ∧ d₀ ≤ Z ∧ w ≤ Z)
    (dim : ∀ k n (f : _ → Fin n → ℂ), (∀ i, D.IsAutomorphicForm M k (f · i)) → LinearIndependentCoords D f → n ≤ Δ * (k + 1) ^ domainComplexDimension D)
    (s : ∀ k ≤ w * d₀, ∀ u, D.IsAutomorphicForm M k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ ∀ i, flagWeightsSatisfy Z (t * V y i)) :
    ∃ k ≤ Fintype.card κ * (w * d₀), ∃ G, D.IsAutomorphicForm M k G ∧ (∃ x ∈ D.X, G x ≠ 0) ∧ ∀ y, 𝒞 y → ∀ J, ∃ a b : ℂ, (flagWeightsSatisfy (A 7 Z) a ∧ flagWeightsSatisfy (A 7 Z) b) ∧
      b * W.directionalJetDet D β (fun x => V x ∘ J) y ^ w = a * W.directionalJetDet D β (fun x => V x ∘ I₀) y ^ w ∧ (G y ≠ 0 → b ≠ 0) := by
  classical
  choose! t t0 t1 using fun y h => (v y h).2
  obtain ⟨p, p0, p1⟩ : ∃ p : κ → Option (Fin (domainComplexDimension D + 1)) → κ, (∀ i, p i none = i) ∧ ∀ i l, p i (some l) = I₀ l :=
    ⟨fun i o => o.elim i I₀, fun _ => rfl, fun _ _ => rfl⟩
  have hCardLe : Fintype.card (Option (Fin (domainComplexDimension D + 1))) ≤ Z := by simpa using l.1
  have k : ∀ i, ∃ d ≤ d₀, ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous d ∧ productCoeff (A 4 Z) Q ∧ (∀ x ∈ D.X, eval (fun o => V x (p i o)) Q = 0) ∧
      ∃ x ∈ D.X, eval (fun o => V x (p i o)) (pderiv none Q) ≠ 0 := fun i => by
    obtain ⟨P, a1, a2, a3⟩ := count2 (Δ := Δ) (w := w) (fun (x : D.X) o => V x (p i o)) fun j m P a b =>
      dim _ m (fun x k => eval (fun o => V x (p i o)) (P k)) (fun k => homogeneous_coefficients_eval (fun o => coordForm _) (a k)) b
    have e0 : ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ P.IsHomogeneous d₀ ∧ ∀ x ∈ D.X, eval (fun o => V x (p i o)) P = 0 :=
      ⟨P, a1, hd ▸ a2, fun x m => a3 ⟨x, m⟩⟩
    have ex : ∃ d, ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ P.IsHomogeneous d ∧ ∀ x ∈ D.X, eval (fun o => V x (p i o)) P = 0 := ⟨d₀, e0⟩
    have le := Nat.find_min' ex e0
    obtain ⟨P, a1, a2, a3⟩ := Nat.find_spec ex
    obtain ⟨Q, hQInt, hQSpec, hQEval, hQTensor⟩ := identity_intertwines z hCardLe (le.trans l.2.1) (x := fun (y : {y // 𝒞 y}) o => t y * V y (p i o)) (fun y o => t1 y y.2 _) a2 a1
      fun y => (hom a2 _ _).trans (mul_eq_zero_of_right _ (a3 y (v y y.2).1))
    have hSpec := s _ (Nat.mul_le_mul_left w le) _ (homogeneous_coefficients_eval (u := fun x o => V x (p i o)) (fun o => coordForm _) hQSpec) fun y h =>
      (mul_eq_zero.1 ((hom hQSpec _ _).symm.trans (hQTensor ⟨y, h⟩))).resolve_left (pow_ne_zero _ (t0 y h))
    exact ⟨_, le, Q, hQSpec, hQEval, hSpec, exists_pderiv_none_ne_zero c (u := fun x o => V x (p i o)) (fun o => (coordForm _).1.1) hQSpec hQInt hSpec
      (fun j a T b e => by_contra fun n => Nat.find_min ex a ⟨T, n, b, e⟩) m₀ (by simp only [p1]; exact n₀)⟩
  choose d d1 Q hQInt hQSpec hQEval hQTensor using k
  have fg := fun i => homogeneous_coefficients_eval (u := fun x o => V x (p i o)) (fun o => coordForm _) ((hQInt i).pderiv (i := none))
  obtain ⟨x, x1, hxSpec⟩ := c.modelPoint _ fun i => (fg i).1.1
  refine ⟨_, Finset.sum_le_card_nsmul _ _ _ fun i _ => Nat.mul_le_mul_left w ((Nat.sub_le _ 1).trans (d1 i)), _,
    homogeneous_prod2 Finset.univ fun i _ => fg i, ⟨x, x1, Finset.prod_ne_zero_iff.2 fun i _ e => (hQTensor i).elim fun u h => h.2 (hxSpec i e u h.1)⟩,
      fun y h J => ?_⟩
  have al : ∀ i o, flagWeightsSatisfy (A 6 Z) (eval (fun o => t y * V y (p i o)) (pderiv o (Q i))) := fun i o =>
    weight_mono4 (height_bound_eval (Z := A 5 Z) ((hcLe3 z).exists_model_with_given_periods 5) (hCardLe.trans (ThetaCoordinateBounds.le_ack_iterate2 5 Z)) (AlgebraicHeight.permutation_expansion_mono (polynomial_bound_pderiv (Z := A 4 Z) ((hcLe3 z).exists_model_with_given_periods 4) (hQSpec i) o) (ack_iterate_comp 1 4 Z).le)
      fun o => weight_mono4 (t1 y h _) (ThetaCoordinateBounds.le_ack_iterate2 5 Z)) (ack_iterate_comp 1 5 Z).le
  have hBound := ThetaCoordinateBounds.le_ack_iterate2 6 Z
  refine ⟨_, _, ⟨ack_iterate_comp 1 6 Z ▸ bounded_det_pow (Z := A 6 Z) ((hcLe3 z).exists_model_with_given_periods 6) (by omega) (l.2.2.trans hBound)
    (a := of fun i k => eval (fun o => t y * V y (p (J i) o)) (pderiv (some k) (Q (J i)))) fun i k => al _ _,
      ack_iterate_comp 1 6 Z ▸ bounded_prod_neg_pow (Z := A 6 Z) ((hcLe3 z).exists_model_with_given_periods 6) (by omega) (l.2.2.trans hBound) fun i => al (J i) none⟩, ?_, fun g =>
        pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => ?_)⟩
  · rw [← mul_pow, ← mul_pow]
    refine congrArg (· ^ w) (det_mul_of_row_relation (ρ := fun k => row β (V · (I₀ k)) y) (ρ' := fun i => row β (V · (J i)) y) fun i => ?_)
    have := vanishing_polynomial_linear_combination c (u := fun x o => V x (p (J i) o)) (fun o => (coordForm _).1.1) (hQInt _) (hQEval _) (v y h).1
    simp only [Fintype.sum_option, p0, p1] at this
    simp only [hom (hQInt _).pderiv, mul_smul, ← Finset.smul_sum, ← smul_add, this, smul_zero]
  · rw [zero_sub, hom (hQInt _).pderiv]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (t0 y h)) (Finset.prod_ne_zero_iff.1 g _ (Finset.mem_univ _)))
theorem scaled_coordinate_bound (z : ScaleAtLeast65536 Z) {r' a : ℕ} {η₁ : Vec2 D.n ℝ → Fin r → ℂ} {η' : Vec2 D.n ℝ → Fin r' → ℂ} (p : 0 < a) (l : a ≤ Z ∧ r' ≤ Z)
    (h : HasScaledHomogeneousExpansion D (flagWeightsSatisfy Z) 1 η' fun y i => η y i ^ a) (h' : HasScaledHomogeneousExpansion D (flagWeightsSatisfy Z) 1 η' fun y i => η₁ y i ^ a) : ∃ k : ℂ, k ≠ 0 ∧ ∀ y ∈ D.X, HasBoundedProjectiveCoords Z (η' y) →
      ∃ s : ℂ, s ≠ 0 ∧ (∀ i, flagWeightsSatisfy (A 3 Z) (s * η y i)) ∧ ∀ i, flagWeightsSatisfy (A 3 Z) (s * (k * η₁ y i)) := by
  obtain ⟨t, P, t0, e⟩ := h
  obtain ⟨t', P', t1, e'⟩ := h'
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (t / t') p
  refine ⟨k, fun u => div_ne_zero t0 t1 (by rw [← hk, u, zero_pow p.ne']), fun y m ⟨_, σ, s0, s1⟩ => ?_⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (σ / t) p
  have al : ∀ (T : MvPolynomial (Fin r') ℂ) (u : ℂ), T.IsHomogeneous 1 → (∀ μ, flagWeightsSatisfy Z (T.coeff μ)) → u ^ a = σ * eval (η' y) T →
      flagWeightsSatisfy (A 3 Z) u := fun T u a b e => ack_iterate_comp 2 1 Z ▸ height_bound_of_mul_fourth_pow_eq_one (Z := A 1 Z) ((hcLe3 z).exists_model_with_given_periods 1) p (l.1.trans (ThetaCoordinateBounds.le_ack_iterate2 1 Z)) (height_bound_eval z (by simpa using l.2)
        ⟨a.totalDegree_le.trans (le_trans (by decide) z), b⟩ s1) (by rw [hom a, pow_one, e])
  refine ⟨s, fun u => div_ne_zero s0 t0 (by rw [← hs, u, zero_pow p.ne']), fun i => al _ _ (e i).1 (e i).2.1 ?_,
    fun i => al _ _ (e' i).1 (e' i).2.1 ?_⟩
  · rw [mul_pow, hs, show η y i ^ a = _ from (e i).2.2 y m]; field_simp
  · rw [mul_pow, mul_pow, hs, hk, show η₁ y i ^ a = _ from (e' i).2.2 y m]; field_simp
end PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
