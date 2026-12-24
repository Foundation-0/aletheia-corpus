/- Reading edition
Combines a twisted pullback factor, a fixed point, a nonvanishing Wronskian minor and
bounded special coordinates to show that Wronskian powers admit scaled homogeneous
expansions with controlled coefficients.
-/

import P.SpecialPoints.W.WronskianProportionalityHeights
import P.SpecialPoints.T.TwistedRationalPullbackStructure

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
open PureShimura2 PureShimuraBounds2.K Matrix MvPolynomial Filter Topology ModelValuationsAndHeights.K
open W (domainComplexDimension reindexRat)
open Morphism3 (hom)
variable {D : Datum2} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ} {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ} {y₀ : Vec2 D.n ℝ}
  {η : Vec2 D.n ℝ → Fin r → ℂ} {𝒞 : Vec2 D.n ℝ → Prop}
theorem hasScaledHomogeneousExpansion_pow (c : complementDigitSum D β cd) (it : scaleFactor5.ChartAnalyticityLaws) (pr : SubdataAndModularForms.QuotientGrowthBound) (z : ScaleAtLeast65536 Z) (M0 : 0 < M) (hCubeMul : 3 ∣ M) (LaurentPoly : HasLocalProductExpansion.LaurentPoly D M η w) {α q δ} {k : ℂ} {j : ℕ}
    (h : WronskianPullbackConditions β α q δ) (q0 : 0 < q) (hK6 : k ≠ 0) (c₀ : 𝒞 y₀) (fx : reindexRat α y₀ = y₀) (li : ∀ u a, scaleFactor5.isChartAnalyticAt D u y₀ → u y₀ ≠ 0 →
      (∀ᶠ x in 𝓝[D.X] y₀, u (reindexRat α x) = a * u x) → ∀ᶠ x in 𝓝[D.X] y₀, u x = u y₀) (I₀ : Fin (domainComplexDimension D + 1) → Fin r)
    (n₀ : W.directionalJetDet D β (fun x => η x ∘ I₀) y₀ ≠ 0) (hd : d₀ = (domainComplexDimension D + 1) * (Δ * (w * (domainComplexDimension D + 1) + 1) ^ domainComplexDimension D + 1)) (hj : j = w * (domainComplexDimension D + 1) + 1)
    (l : domainComplexDimension D + 1 + 1 ≤ Z ∧ d₀ ≤ Z ∧ w ≤ Z) (l' : r ≤ Z ∧ j ≤ Z ∧ r ^ (domainComplexDimension D + 1) ≤ Z)
    (dim : ∀ k n (f : _ → Fin n → ℂ), (∀ i, D.IsAutomorphicForm (M * q) k (f · i)) → LinearIndependentCoords D f → n ≤ Δ * (k + 1) ^ domainComplexDimension D)
    (s : ∀ k ≤ (r + r) * (w * d₀) + (w * j + w * j), ∀ u, D.IsAutomorphicForm (M * q) k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ (∀ i, flagWeightsSatisfy Z (t * η y i)) ∧ ∀ i, flagWeightsSatisfy Z (t * (k * (δ y ^ w * η (reindexRat α y) i)))) :
    HasScaledHomogeneousExpansion D (flagWeightsSatisfy (A 11 Z)) j η fun y I => W.directionalJetDet D β (fun x => η x ∘ I) y ^ w := by
  obtain ⟨η', e'⟩ : ∃ η' : Vec2 D.n ℝ → Fin r → ℂ, ∀ y, η' y = fun i => k * δ y ^ w * η (reindexRat α y) i := ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (Fin (domainComplexDimension D + 1) → Fin r) → Vec2 D.n ℝ → ℂ, ∀ I y, N I y = W.directionalJetDet D β (fun x => η x ∘ I) y ^ w := ⟨_, fun _ _ => rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : Vec2 D.n ℝ → ℂ, ∀ y, N' y = W.directionalJetDet D β (fun x => η' x ∘ I₀) y ^ w := ⟨_, fun _ => rfl⟩
  have hWeights := homogeneous_coefficients_coord LaurentPoly
  have f1 : ∀ i, D.IsAutomorphicForm (M * q) w (η · i) := fun i => homogeneous_of_dvd_level (hWeights i) (dvd_mul_right M q)
  have f2 : ∀ i, D.IsAutomorphicForm (M * q) w (η' · i) := fun i => homogeneous_congr (homogeneous_const_mul k (h.coordForm M w _ (hWeights i))) fun y _ => (congrFun (e' y) i).trans (mul_assoc _ _ _)
  have hNHomog : ∀ I, D.IsAutomorphicForm M (w * j) (N I) := fun I => homogeneous_congr (hj ▸ homogeneous_pow3 (pr D M w r η β I M0 hCubeMul hWeights c.bs).1 w) fun y _ => hN I y
  have hNPrimeHomog : D.IsAutomorphicForm (M * q) (w * j) N' :=
    homogeneous_congr (hj ▸ homogeneous_pow3 (pr D _ w r η' β I₀ (mul_pos M0 q0) (hCubeMul.mul_right q) f2 c.bs).1 w) fun y _ => hN' y
  have hScaledHomog := fun I => homogeneous_of_dvd_level (hNHomog I) (dvd_mul_right M q)
  have n1 : N I₀ y₀ ≠ 0 := (hN _ _).trans_ne (pow_ne_zero w n₀)
  have m₀ := (v _ c₀).1
  have law : ∀ y ∈ D.X, k * N' y = (k * δ y ^ w) ^ j * N I₀ (reindexRat α y) := fun y m => by
    have := c.wronskian_mul (g := fun x => k * δ x ^ w) (s := fun x => η (reindexRat α x) ∘ I₀) (fun i => h.ne.2.2 _ (hWeights _).1.1)
      ((holomorphicAtIdentitySubalgebra D).smul_mem (pow_mem h.ne.2.1 w) k) m
    rw [h.wr (fun x => η x ∘ I₀) (fun i => (hWeights _).1.1) y m] at this
    rw [hN, hN', show (fun x => η' x ∘ I₀) = fun x i => k * δ x ^ w * (η (reindexRat α x) ∘ I₀) i from funext fun x => by rw [e']; rfl, this, hj]
    ring
  have e1 : ∀ {P : MvPolynomial (Fin r) ℂ}, P.IsHomogeneous j → ∀ y, eval (η' y) P = (k * δ y ^ w) ^ j * eval (η (reindexRat α y)) P :=
    fun p y => by rw [e', hom p]
  choose! t t0 t1 t2 using fun y h => (v y h).2
  replace t2 : ∀ y, 𝒞 y → ∀ i, flagWeightsSatisfy Z (t y * η' y i) := fun y h i => by
    rw [show η' y i = _ from (congrFun (e' y) i).trans (mul_assoc _ _ _)]; exact t2 y h i
  obtain ⟨g, hgSpec, G, g1, ⟨x₁, x1, hx1Eval⟩, g2⟩ := embed2 c z (V := fun x => Sum.elim (η x) (η' x)) (Sum.rec f1 f2) (.inl ∘ I₀) m₀ n₀ hd l dim
    (fun k a => s k ((a.trans (Nat.le_mul_of_pos_left _ (Nat.add_pos_left (I₀ 0).pos r))).trans (Nat.le_add_right _ _)))
    fun y h => ⟨(v y h).1, t y, t0 y h, Sum.rec (t1 y h) (t2 y h)⟩
  rw [Fintype.card_sum, Fintype.card_fin] at hgSpec
  have kl : ∀ H, D.IsAutomorphicForm (M * q) (w * j + w * j) H → (∀ y, 𝒞 y → G y ≠ 0 → H y = 0) → ∀ y ∈ D.X, H y = 0 := fun H a b =>
    (c.eq_zero_of_eventually_zero_convex g1.1.1 a.1.1 (s _ (Nat.add_le_add_right hgSpec _) _ (homogeneous_mul g1 a) fun y m =>
      mul_eq_zero.2 (or_iff_not_imp_left.2 (b y m)))).resolve_left fun u => hx1Eval (u x₁ x1)
  obtain ⟨a, b, a1, a2, a3, hCombo⟩ : ∃ a b : {y // 𝒞 y} → Option (Fin (domainComplexDimension D + 1) → Fin r) → ℂ, (∀ y o, flagWeightsSatisfy (A 7 Z) (a y o) ∧ flagWeightsSatisfy (A 7 Z) (b y o)) ∧
      (∀ y I, b y (some I) * N I y = a y (some I) * N I₀ y) ∧ (∀ y, b y none * N' y = a y none * N I₀ y) ∧ ∀ y o, G y.1 ≠ 0 → b y o ≠ 0 := by
    choose a b a1 a2 a3 using fun (y : {y // 𝒞 y}) (o : Option (Fin (domainComplexDimension D + 1) → Fin r)) => g2 y y.2 (o.elim (.inr ∘ I₀) (.inl ∘ ·))
    exact ⟨a, b, a1, fun y I => by rw [hN, hN]; exact a2 y (some I), fun y => by rw [hN, hN']; exact a2 y none, a3⟩
  choose P p1 p2 using fun I => (LaurentPoly.2 j _).1 (hNHomog I)
  have hModel := ThetaCoordinateBounds.le_ack_iterate2 7 Z
  obtain ⟨Q, ρ, hBoundedDef, hScalars, hAdNeg, hTensor⟩ := exists_bounded_homogeneous_solution (Z := A 7 Z) ((hcLe3 z).exists_model_with_given_periods 7) ⟨(Fintype.card_fin r).trans_le (l'.1.trans hModel), l'.2.1.trans hModel,
    by simpa using l'.2.2.trans hModel⟩ (x := fun (y : {y // 𝒞 y}) i => t y * η y i) (x' := fun y i => t y * η' y i) (a := a) (b := b)
    (fun y => ⟨fun i => ⟨weight_mono4 (t1 y y.2 i) hModel, weight_mono4 (t2 y y.2 i) hModel⟩, a1 y⟩) ⟨y₀, c₀⟩ I₀ (fun _ _ => Iff.rfl) p1 (ρ := k) ⟨fun y I => by
      rw [hom (p1 _), hom (p1 _), ← p2 _ y (v y y.2).1, ← p2 _ y (v y y.2).1]
      linear_combination t y ^ j * a2 y I, fun y => by
      rw [hom (p1 _), hom (p1 _), e1 (p1 _), ← p2 _ y (v y y.2).1, ← p2 _ _ (h.ne.1 y (v y y.2).1).2, ← law y (v y y.2).1]
      linear_combination t y ^ j * k * a3 y, by
      rw [hom (p1 _), ← p2 _ y₀ m₀]
      exact mul_ne_zero (pow_ne_zero _ (t0 _ c₀)) n1⟩
  simp only [hom (hBoundedDef _).1] at hScalars hAdNeg hTensor
  have hWeight := fun I => homogeneous_coefficients_eval f1 (hBoundedDef I).1
  have hKlI := fun I => kl _ (homogeneous_coefficients_sub (homogeneous_mul (hWeight I) (hScaledHomog I₀)) (homogeneous_mul (hScaledHomog I) (hWeight I₀))) fun y m u =>
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (t0 y m)) (hCombo ⟨y, m⟩ (some I) u)) (by
      linear_combination N I₀ y * hScalars ⟨y, m⟩ I - t y ^ j * eval (η y) (Q I₀) * a2 ⟨y, m⟩ I)
  have hKlBase := kl _ (homogeneous_coefficients_sub (homogeneous_mul (homogeneous_coefficients_eval f2 (hBoundedDef I₀).1) (hScaledHomog I₀)) (homogeneous_const_mul ρ (homogeneous_mul hNPrimeHomog (hWeight I₀)))) fun y m u =>
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (t0 y m)) (hCombo ⟨y, m⟩ none u)) (by
      linear_combination N I₀ y * hAdNeg ⟨y, m⟩ - ρ * t y ^ j * eval (η y) (Q I₀) * a3 ⟨y, m⟩)
  have hRhoNe := right_ne_zero_of_mul hTensor
  have hPairing := eq_const_mul_of_ratio_equivariance c it h m₀ fx li (hWeight I₀).1.1 (hNHomog I₀).1.1 hRhoNe n1 (ρ := ρ * k⁻¹) fun y m =>
    mul_left_cancel₀ (pow_ne_zero j (mul_ne_zero hK6 (pow_ne_zero w (h.ne.1 y m).1))) (by
      have := hKlBase y m
      simp only [e1 (hBoundedDef _).1] at this
      linear_combination this + ρ * k⁻¹ * eval (η y) (Q I₀) * law y m - ρ * N' y * eval (η y) (Q I₀) * inv_mul_cancel₀ hK6)
  have hRatioNe := div_ne_zero hRhoNe n1
  refine ⟨_, Q, inv_ne_zero hRatioNe, fun I => ⟨(hBoundedDef I).1, ack_iterate_comp 4 7 Z ▸ (hBoundedDef I).2.2, fun y m => (hN I y).symm.trans ((eq_inv_mul_iff_mul_eq₀ hRatioNe).2
    (sub_eq_zero.1 ((c.eq_zero_of_eventually_zero_convex (hNHomog I₀).1.1 (homogeneous_coefficients_sub (homogeneous_const_mul _ (hScaledHomog I)) (hWeight I)).1.1 fun x m => ?_).resolve_left (fun u => n1 (u _ m₀)) y m)))⟩⟩
  linear_combination -hKlI I x m - N I x * hPairing x m
end PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
