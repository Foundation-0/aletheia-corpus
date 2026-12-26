/- Reading edition
Transfers a closure-type property from base coordinates to the core-side block
coordinates, records a polynomial relation for admissible setups, and assembles norm
bounds under a covering hypothesis.
-/

import P.PureShimura.P.PolynomialSizeAndShiftLemmas
import P.PureShimura.P.ProjectiveBlockCoordinateLimitPoints

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H.LevelReduction
open MvPolynomial W V K
open BoundedIntegralClosure (AlgebraicIntegers)
open Siegel2.F (AlgNumbers)
variable {D : Datum2} {M w r Δ : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} {y : Vec2 D.n ℝ} {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ}
  {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ} {A : Fin (domainComplexDimension D + 1) → Fin r → ℂ} {lam d₁ d₂ : ℂ} {i : Fin r}
theorem core_sides_of_base_property (a : ∀ j i, A j i ∈ AlgNumbers) (h₁ : d₁ ∈ AlgNumbers) (h₂ : d₂ ∈ AlgNumbers)
    (h : zeroLocus4 D.X (fun x (o : Option _) => o.elim (lam * directionalJetDet D β (linearCoordinates z A) x ^ w) (z x)) y) (h0 : linearCoordinates z A y 0 ≠ 0) :
    zeroLocus4 {x ∈ D.X | linearCoordinates z A x 0 ≠ 0} (chartCoordinates5 w z β A lam d₁ d₂ i) y := by
  let l : Fin (domainComplexDimension D + 1) → MvPolynomial (Option (Fin r)) AlgNumbers := fun j => ∑ k, C ⟨A j k, a j k⟩ * X (some k)
  have e : ∀ (G : ℂ) x j, aeval (fun o : Option _ => o.elim G (z x)) (l j) = linearCoordinates z A x j := fun G x j => by
    simp only [l, map_sum, map_mul, aeval_C, aeval_X]; rfl
  refine h.isBetweenAt_of_affine (l 0) (fun o => o.elim (C ⟨d₂, h₂⟩ * X none) (·.elim (C ⟨d₁, h₁⟩ * X (some i)) (l ·.succ)))
    (·.elim (w * (domainComplexDimension D + 1) + 1) fun _ => 1) (by rwa [e]) ⟨h.1, h0⟩ fun x m => ⟨m.1, by rw [e]; exact m.2, ?_⟩
  rintro (_ | _ | j) <;> simp only [Option.elim_none, Option.elim_some, e, map_mul, aeval_C, aeval_X, pow_one] <;> rfl

theorem exists_poly_of_integralRootBound {τ : Type} [Fintype τ] {x : τ → ℂ} {a : ℂ} {B : ℝ} {Q : ℕ} (h : IntegralRootBound B Q a x) :
    ∃ R : Polynomial (MvPolynomial τ AlgNumbers), R ≠ 0 ∧ R.eval₂ (eval₂Hom AlgNumbers.subtype x) a = 0 := by
  obtain ⟨P, a, b, -⟩ := h
  let ι : AlgebraicIntegers →+* AlgNumbers := AlgebraicIntegers.subtype.codRestrict AlgNumbers algInt_mem_algebraicNumbers
  refine ⟨_, (a.map (map ι)).ne_zero, ?_⟩
  rw [Polynomial.eval₂_map, ← b]
  exact congrArg (P.eval₂ · _) (ringHom_ext (fun r => by simp [ι]) fun k => by simp)

theorem analyticOnNhd_of_differentiableOn (bs : ThetaBaseExistence) (down2 : PrimeZeroLocusOpenDense) (pr : SubdataAndModularForms.QuotientGrowthBound) (hAnalytic2 : WronskianJacobianBound) (c : complementDigitSum D β cd) (E : CoordinateRankEmbedding D M w z Δ) (bounds_pull : IntegralOverCoordinates z A)
    {𝒰 : Set (Fin (domainComplexDimension D + 1) → ℂ)} (cast_val_of_dvd : IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • linearCoordinates z A p.1) 𝒰)
    (w0 : ∀ y ∈ D.X, ∀ l : ℂ, l • linearCoordinates z A y ∈ 𝒰 → directionalJetDet D β (linearCoordinates z A) y ≠ 0) {q : Fin (domainComplexDimension D) → MvPolynomial (Fin (domainComplexDimension D)) AlgebraicIntegers} {C : ℝ}
    (slotDegree : ∀ x, (∀ j, evalAlgebraic x (q j) ≠ 0) → ∃ f, ∃ ψ : (Fin (domainComplexDimension D) → ℂ) → Fin (domainComplexDimension D) → ℂ, IsRootTuple q x f ∧ ψ 0 = x ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧ (∀ v ∈ Metric.ball 0 1, Fin.cons 1 (ψ v) ∈ 𝒰) ∧
        ‖∏ j, f j‖ ≤ C * ‖(fderiv ℂ ψ 0).det‖)
    (h : zeroLocus4 {x ∈ D.X | linearCoordinates z A x 0 ≠ 0} (chartCoordinates5 w z β A lam d₁ d₂ i) y) (hCoreNeZero : chartCoordinates5 w z β A lam d₁ d₂ i y none ≠ 0) {B : ℝ} {Q : ℕ}
    (al : ∀ o, IntegralRootBound B Q (chartCoordinates5 w z β A lam d₁ d₂ i y o) (extendProfiles (linearCoordinates z A y))) :
    ∃ m m' : ℕ, ∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ paddedTensor (chartCoordinates5 w z β A lam d₁ d₂ i y), v none ≠ 0 →
      (∀ k, evalAlgebraic (v ∘ some ∘ some) (q k) ≠ 0) → ∃ f, IsRootTuple q (v ∘ some ∘ some) f ∧
        ‖v (some none) / v none * (∏ k, f k) ^ w‖ ^ N * ‖∏ k, f k‖ ^ m ≤ K * ‖v none‖ ^ m' := by
  refine ⟨w * (domainComplexDimension D + 1) + 1, domainComplexDimension D + 1, fun N => ⟨N * (domainComplexDimension D + 1), Nat.le_mul_of_pos_right N (Nat.succ_pos _), ?_⟩⟩
  obtain ⟨K, K0, k⟩ := hAnalytic2 D M w β (linearCoordinates z A) (z · i) 𝒰 N E.pos.2.1 E.pos.2.2.1 c.bs (combination_homogeneous E A) (E.coordForm i) cast_val_of_dvd w0
  refine ⟨(‖d₁‖ / ‖d₂ * lam‖) ^ (N * (domainComplexDimension D + 1)) * |C| ^ (w * (N + 1) * (domainComplexDimension D + 1) + 1) * K / ‖d₂ * lam‖ ^ (domainComplexDimension D + 1),
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) _)
      (pow_nonneg (abs_nonneg _) _)) K0) (pow_nonneg (norm_nonneg _) _), fun v m v0 q0 => ?_⟩
  have id := c.indicator2 (fun j => (combination_homogeneous E A j).1.1) h.1.1 ((pow_ne_zero_iff E.pos.2.2.2.1.ne').1
    (right_ne_zero_of_mul (right_ne_zero_of_mul (div_ne_zero_iff.1 hCoreNeZero).1)))
  obtain ⟨x, a, s0, rfl⟩ := exists_point_of_vanishing_closure (lam := lam) (d₁ := d₁) (d₂ := d₂) (i := i) bs down2 pr c E bounds_pull (fun P k => mem_iff_vanishes_on_zeroLocus.1 (h.mem_vanishingIdeal_of_vanish (some ∘ some)
    (fun F k => eq_zero_of_vanishes_on_affine_chart id F fun x a b => k x ⟨a, b⟩) (fun o => exists_poly_of_integralRootBound (al o)) P fun x a => k x a.1 a.2) v m) v0
  obtain ⟨f, ψ, r1, r2, hImageEq, hEval, hRAux⟩ := slotDegree _ q0
  have b := k x a ψ s0 r2 hImageEq hEval
  replace v0 : d₂ * lam * directionalJetDet D β (linearCoordinates z A) x ^ w ≠ 0 := (mul_assoc d₂ lam _).trans_ne (div_ne_zero_iff.1 v0).1
  rw [norm_mul, norm_pow] at b
  refine ⟨f, r1, ?_⟩
  have := scaled_pow_mul_le_of_le_mul (norm_nonneg _) (norm_pos_iff.2 s0) (norm_pos_iff.2 ((pow_ne_zero_iff E.pos.2.2.2.1.ne').1 (right_ne_zero_of_mul v0)))
    (norm_nonneg _) (norm_nonneg d₁) (norm_pos_iff.2 (left_ne_zero_of_mul v0)) (abs_nonneg C)
    (hRAux.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) b
  simpa only [chartCoordinates5, logDeriv2, Option.elim_none, Option.elim_some, norm_mul, norm_div, norm_pow, mul_assoc] using this

end PureShimura2.ModelValuationsAndHeights.H.LevelReduction
