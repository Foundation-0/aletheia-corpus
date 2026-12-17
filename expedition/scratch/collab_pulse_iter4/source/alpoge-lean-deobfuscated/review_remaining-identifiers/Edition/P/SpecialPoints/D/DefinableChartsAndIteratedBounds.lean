/- Reading edition
Builds closure properties of definable polynomials with bounded degree and coefficients
over a fixed tuple, and records chart composition and covering results with complexity
tracked through iterates of a growth function F.
-/

import P.SpecialPoints.A.AnalyticChartAndGrowthStatements
import P.SpecialPoints.A.AckermannIterationArithmetic

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.GraphAvoidanceCharts
open MvPolynomial Matrix PureShimuraBounds2.Setup6 Set
open scoped Classical
variable {s a a' r j j' k : ℕ} {ζ : V s} {F : ℕ → ℕ} {R R' : ℕ} {ρ ρ' : ℝ}

section
variable {κ : Type} {P Q : MvPolynomial κ ℂ}
theorem isDefinable_one : isDefinable ζ 1 (1 : MvPolynomial κ ℂ) := ⟨1, ⟨by simp, fun m => by rw [coeff_one]; split_ifs <;> simp⟩, by simp⟩
theorem isDefinable_mul_X (h : isDefinable ζ R P) (i : κ) : isDefinable ζ (R + 1) (P * X i) := by
  obtain ⟨P, ⟨d, c⟩, rfl⟩ := h
  refine ⟨P * X (.inr i), ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega), fun m => ?_⟩, by simp⟩
  rw [coeff_mul_X']
  split_ifs
  · exact (c _).trans (Nat.cast_le.2 R.le_succ)
  · rw [abs_zero]; positivity
theorem isDefinable_sub (h : isDefinable ζ R P) (k : isDefinable ζ R' Q) : isDefinable ζ (R + R') (P - Q) := by
  obtain ⟨P, ⟨d, c⟩, rfl⟩ := h
  obtain ⟨Q, ⟨d', c'⟩, rfl⟩ := k
  refine ⟨P - Q, ⟨(totalDegree_sub _ _).trans (by omega), fun m => ?_⟩, by simp⟩
  rw [coeff_sub, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (c m) (c' m))
theorem isDefinable_mono (h : isDefinable ζ R P) (l : R ≤ R') : isDefinable ζ R' P :=
  let ⟨P, ⟨d, c⟩, e⟩ := h; ⟨P, ⟨d.trans l, fun m => (c m).trans (Nat.cast_le.2 l)⟩, e⟩
theorem bounded_polynomial_variable (i : κ) : isDefinable ζ 2 (X i : MvPolynomial κ ℂ) := one_mul (X i : MvPolynomial κ ℂ) ▸ isDefinable_mul_X isDefinable_one i
end
theorem chartPlace_mono_radius (l : ρ ≤ ρ') : isChartPlace ρ a ⊆ isChartPlace ρ' a := fun _ h j => ⟨(h j).1, (h j).2.trans_le l⟩
theorem fixesLowVectors_iff_dvd : Support2 a ⊆ isChartPlace 1000 a := fun _ h j => ⟨(h j).1, (h j).2.trans_lt (by norm_num)⟩
theorem prob (i : Fin a) (x : V a) : AnalyticAt ℂ (fun y : V a => y i) x := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt x
theorem analytic_at_iff_coordinatewise {f : V a → V r} {x : V a} : AnalyticAt ℂ f x ↔ ∀ i, AnalyticAt ℂ (f · i) x := analyticAt_pi_iff (f := fun i x => f x i)
theorem coordinate_of_bounded_map {φ : V a → V r} (p : IsBoundedCoordinateMap ζ R ρ φ) (i : Fin r) : IsRelated2 ζ R (isChartPlace ρ a) (φ · i) := by
  obtain ⟨-, -, m, -, f, -, g, e⟩ := p
  obtain ⟨l, e⟩ := e i
  obtain ⟨Q, hDefinable, hFormula, hEvalNeg⟩ := g l
  exact ⟨Q, hDefinable, hFormula, fun x hx => by simpa only [e x hx] using hEvalNeg x hx⟩
theorem restrictsWithDiagonal_of_cover {S : Set (V r)} {Q : ∀ a, (V a → V r) → Prop} {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ R) (d : ι → ℕ)
    (φ : ∀ i, V (d i) → V r) (h1 : ∀ i, IsBoundedImmersion ζ R 1000 (φ i)) (h2 : ∀ p ∈ S, ∃ i, Q _ (φ i) ∧ ∃ x ∈ Support2 (d i), φ i x = p) : RestrictsWithDiagonal ζ R S Q := by
  let e := (Fintype.equivFin {i // Q _ (φ i)}).symm
  refine ⟨_, (Fintype.card_subtype_le _).trans c, fun n => d (e n).1, fun n => φ (e n).1, fun n => ⟨h1 _, (e n).2⟩, fun p hp => ?_⟩
  obtain ⟨i, q, x⟩ := h2 p hp
  obtain ⟨n, hn⟩ := e.surjective ⟨i, q⟩
  obtain rfl : i = (e n).1 := by rw [hn]
  exact ⟨n, x⟩

structure H (ζ : V s) (F : ℕ → ℕ) (R : ℕ) : Prop where
  (cmp : HolomorphicCoordinateHeightComparison) (unit : AnalyticUnitMonomialComparison) (exists_lipschitz_bound : lipschitzOnPolydisc) (ref : SmallDiameterChartRefinement) (ord : EigenDecomposition) (L : AdmissibleGrowthFunction ζ F) (B : ScaleAtLeast65536 R)
namespace H
variable (h : H ζ F R) {φ : V a → V r} {ψ : V a' → V a} {S S' : Set (V r)} {Q Q' : ∀ a, (V a → V r) → Prop} {x : ℕ}
include h
theorem le (p : x ≤ F^[j] R) (l : j ≤ k := by omega) : x ≤ F^[k] R :=
  p.trans (Function.monotone_iterate_of_id_le (fun y => (standardProductBasis le_rfl).trans (h.L.inducedMap.le y)) l R)
theorem hundred_le_lam (j : ℕ) : ScaleAtLeast65536 (F^[j] R) := h.le (j := 0) h.B
theorem intStep {i : ℕ} (p : x ≤ A i (F^[j] R)) (l : j + 1 ≤ k := by omega) (e : i ≤ 9 := by decide) : x ≤ F^[k] R :=
  h.le (((up p e).trans (h.L.inducedMap.le _)).trans_eq (Function.iterate_succ_apply' F j R).symm) l
theorem on {P : ∀ {s : ℕ}, V s → ℕ → ℕ → Prop} (p : HoldsWithIteratedBound k P) (j : ℕ) : P ζ (F^[j] R) (F^[k + j] R) :=
  (Function.iterate_add_apply F k j R).symm ▸ p s ζ F _ h.L (h.hundred_le_lam j)
theorem hAnalytic2 (p : IsBoundedCoordinateMap ζ (F^[j] R) ρ φ) : AnalyticOnNhd ℂ φ (isChartPlace ρ a) := (h.on h.cmp j a r ρ φ p).1
theorem bounded_coordinate_map_mono (p : IsBoundedCoordinateMap ζ (F^[j] R) ρ φ) (l : j ≤ k := by omega) : IsBoundedCoordinateMap ζ (F^[k] R) ρ φ := (h.on h.cmp j a r ρ φ p).2.1 _ _ (h.le le_rfl l) le_rfl
theorem bounded_immersion_mono (p : IsBoundedImmersion ζ (F^[j] R) ρ φ) (l : j ≤ k := by omega) : IsBoundedImmersion ζ (F^[k] R) ρ φ := ⟨h.bounded_coordinate_map_mono p.1 l, p.2⟩
theorem bounded_immersion_comp (p : IsBoundedImmersion ζ (F^[j] R) ρ φ) (q : IsBoundedImmersion ζ (F^[j] R) ρ' ψ) (m : MapsTo ψ (isChartPlace ρ' a') (isChartPlace ρ a)) : IsBoundedImmersion ζ (F^[4 + j] R) ρ' (φ ∘ ψ) :=
  ⟨(h.on h.cmp j a r ρ φ p.1).2.2.1 _ _ _ q.1 m, fun x hx => by
    rw [fderiv_comp x (h.hAnalytic2 p.1 _ (m hx)).differentiableAt (h.hAnalytic2 q.1 x hx).differentiableAt]
    exact (p.2 _ (m hx)).comp (q.2 x hx)⟩
theorem bounded_map_of_simple_roots {r' : ℕ} (p : IsBoundedCoordinateMap ζ (F^[j] R) ρ φ) (l : r' ≤ F^[j] R) (f : V a → V r') (P : Fin r' → MvPolynomial (Option (Fin r)) ℂ)
    (n : AnalyticOnNhd ℂ f (isChartPlace ρ a)) (z : ∀ i, isDefinable ζ 9 (P i))
    (e : ∀ x ∈ isChartPlace ρ a, ∀ i, (eval2 (P i) (φ x)).eval (f x i) = 0 ∧ (eval2 (P i) (φ x)).derivative.eval (f x i) ≠ 0) : IsBoundedCoordinateMap ζ (F^[4 + j] R) ρ f :=
  (h.on h.cmp j a r ρ φ p).2.2.2.2 r' l f P n fun i => ⟨isDefinable_mono (z i) (le_trans (by decide) (h.hundred_le_lam j)), fun x hx => e x hx i⟩
theorem genericFiberMap (p : RestrictsWithDiagonal ζ (F^[j] R) S Q) (hs : S' ⊆ S) (hq : ∀ a ψ, Q a ψ → Q' a ψ) (l : j ≤ k := by omega) : RestrictsWithDiagonal ζ (F^[k] R) S' Q' :=
  let ⟨n, hn, d, φ, h1, h2⟩ := p
  ⟨n, h.le hn l, d, φ, fun i => ⟨h.bounded_immersion_mono (h1 i).1 l, hq _ _ (h1 i).2⟩, fun p hp => h2 p (hs hp)⟩
theorem restricts_of_finite_chart_compositions {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ F^[j] R) (d : ι → ℕ) (χ : ∀ i, V (d i) → V r)
    (h1 : ∀ i, IsBoundedImmersion ζ (F^[j] R) ρ (χ i)) (W : ∀ i a, (V a → V (d i)) → Prop)
    (hc : ∀ i, RestrictsWithDiagonal ζ (F^[j] R) (Support2 (d i)) fun a ψ => MapsTo ψ (isChartPlace 1000 a) (isChartPlace ρ (d i)) ∧ W i a ψ)
    (hp : ∀ p ∈ S, ∃ i, ∃ z ∈ Support2 (d i), χ i z = p ∧ ∀ a ψ, MapsTo ψ (isChartPlace 1000 a) (isChartPlace ρ (d i)) → W i a ψ → ∀ x ∈ Support2 a, ψ x = z →
      Q a (χ i ∘ ψ)) : RestrictsWithDiagonal ζ (F^[4 + j] R) S Q := by
  choose n hn b ψ h2 h3 using hc
  refine restrictsWithDiagonal_of_cover (ι := Σ i, Fin (n i)) (h.intStep (le_trans ?_ (segmentProfile (j := 0) (h.hundred_le_lam j) c le_rfl))) (fun q => b q.1 q.2) (fun q => χ q.1 ∘ ψ q.1 q.2)
    (fun q => h.bounded_immersion_comp (h1 _) (h2 _ _).1 (h2 _ _).2.1) fun p hs => ?_
  · rw [Fintype.card_sigma]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => (Fintype.card_fin _).trans_le (hn i)
  · obtain ⟨i, z, hz, rfl, e⟩ := hp p hs
    obtain ⟨m, x, hx, rfl⟩ := h3 i z hz
    exact ⟨⟨i, m⟩, e _ _ (h2 _ _).2.1 (h2 _ _).2.2 x hx rfl, x, hx, rfl⟩
theorem one_le_cast_iterate (j : ℕ) : (1 : ℝ) ≤ F^[j] R := Nat.one_le_cast.2 (le_trans (by decide) (h.hundred_le_lam j))
theorem one_add_inv_iterate_le_two (j : ℕ) : 1 + 1 / (F^[j] R : ℝ) ≤ 2 := by linarith [(div_le_one (one_pos.trans_le (h.one_le_cast_iterate j))).2 (h.one_le_cast_iterate j)]
theorem exists_small_oscillation_charts (l : a ≤ F^[j] R) : RestrictsWithDiagonal ζ (F^[4 + (3 + j)] R) (Support2 a) fun a' ψ => MapsTo ψ (isChartPlace 1000 a') (isChartPlace (1 + 1 / F^[j] R) a) ∧
    ∀ x ∈ isChartPlace 1000 a', ∀ y ∈ isChartPlace 1000 a', ∀ q : V a → ℂ, AnalyticOnNhd ℂ q (isChartPlace (1 + 1 / F^[j] R) a) →
      (∀ z ∈ isChartPlace (1 + 1 / F^[j] R) a, ‖q z‖ ≤ F^[j] R) → ‖q (ψ x) - q (ψ y)‖ < 1 / 2 := by
  obtain ⟨n, hn, d, χ, h1, h2⟩ := h.on h.ref j a l
  refine h.restricts_of_finite_chart_compositions (ρ := 1000) ((Fintype.card_fin n).trans_le (h.le hn)) d χ (fun i => h.bounded_immersion_mono (h1 i).1) (fun i a ψ => MapsTo ψ (isChartPlace 1000 a) (isChartPlace 2 (d i)) ∧
    ∀ x ∈ isChartPlace 1000 a, ∀ y ∈ isChartPlace 1000 a, ‖ψ x - ψ y‖ ≤ 1 / F^[2 + j] R) (fun i => h.genericFiberMap (h.on h.ref (2 + j) _ (h.le (h1 i).1.1.1)) subset_rfl
      fun _ _ m => ⟨m.1.mono_right (chartPlace_mono_radius ((h.one_add_inv_iterate_le_two _).trans (by norm_num))), m.1.mono_right (chartPlace_mono_radius (h.one_add_inv_iterate_le_two _)), m.2⟩) fun p hp => ?_
  obtain ⟨i, z, hz, e⟩ := h2 p hp
  refine ⟨i, z, hz, e, fun b ψ m w _ _ _ => ⟨(h1 i).2.1.comp m, fun x hx y hy q n c => ?_⟩⟩
  have t : isChartPlace 3 (d i) ⊆ isChartPlace 1000 (d i) := chartPlace_mono_radius (by norm_num)
  have e1 := h.exists_lipschitz_bound _ (q ∘ χ i) _ ((n.comp (h.hAnalytic2 (h1 i).1.1) (h1 i).2.1).mono t) (fun u hu => c _ ((h1 i).2.1 (t hu))) _ (w.1 hx) _ (w.1 hy)
  have e2 : 3 * (d i * F^[j] R) ≤ F^[2 + j] R := h.intStep (segmentProfile (h.hundred_le_lam (1 + j)) (constantLift (h.hundred_le_lam _) (by decide))
    (segmentProfile (j := 0) (h.hundred_le_lam _) (h1 i).1.1.1 (h.le le_rfl)))
  have hTripleLe : 3 * ((d i : ℝ) * F^[j] R) ≤ F^[2 + j] R := by exact_mod_cast e2
  have hIterStep := h.one_le_cast_iterate (2 + j)
  refine (e1.trans (mul_le_mul_of_nonneg_left (w.2 x hx y hy) (by positivity))).trans_lt ?_
  rw [mul_one_div, div_lt_iff₀ (by linarith)]
  linarith
end H

end PureShimuraBounds2.HeightSizeComparisons.GraphAvoidanceCharts
