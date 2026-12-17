/- Reading edition
Defines a structure for a nonvanishing holomorphic factor δ that makes pullback along a
rational matrix compatible with Wronskians and homogeneous coefficients, then derives
existence and height domination for twisted pullbacks.
-/

import P.SpecialPoints.T.TorsionValueReductionStatements
import P.SpecialPoints.D.DeterminantAndHomogeneousSpanLemmas
import P.PureShimura.W.WronskianCuspSmallnessAndRegularity
import P.PureShimura.D.DenominatorBoundCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
open PureShimura2 Matrix MvPolynomial Filter Topology ModelValuationsAndHeights.K
open W (domainComplexDimension reindexRat directionalDeriv)
open scaleFactor5 (isChartAnalyticAt)
variable {D : Datum2} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ} {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ} {y : Vec2 D.n ℝ}
  {u : Vec2 D.n ℝ → σ → ℂ} {η : Vec2 D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : Vec2 D.n ℝ → ℂ}
variable (c : complementDigitSum D β cd)
include c
omit c in
structure WronskianPullbackConditions (β : Fin (domainComplexDimension D) → Vec2 D.n ℂ) (α : SquareMatrix D.n ℚ) (q : ℕ) (δ : Vec2 D.n ℝ → ℂ) : Prop where
  ne : (∀ y ∈ D.X, δ y ≠ 0 ∧ reindexRat α y ∈ D.X) ∧ D.IsHolomorphicAtIdentity δ ∧ ∀ f, D.IsHolomorphicAtIdentity f → D.IsHolomorphicAtIdentity fun x => f (reindexRat α x)
  wr : ∀ s, (∀ j, D.IsHolomorphicAtIdentity (s · j)) → ∀ y ∈ D.X, W.directionalJetDet D β (fun x => s (reindexRat α x)) y = δ y * W.directionalJetDet D β s (reindexRat α y)
  coordForm : ∀ M k f, D.IsAutomorphicForm M k f → D.IsAutomorphicForm (M * q) k fun y => δ y ^ k * f (reindexRat α y)
variable {α : SquareMatrix D.n ℚ} {q : ℕ} {δ : Vec2 D.n ℝ → ℂ}
theorem height_properties_of_number_field_eq (ja : ModelValuationsAndHeights.existsUnitJacobianMinor) (a : D.EquivariantBasisChanges D α) {N : ℕ} (n : ∀ i k, (α i k).den ∣ N) (p : 0 < N) :
    ∃ δ, WronskianPullbackConditions β α (N ^ 2 * (killingMatrix2 D.L ℤ).det.natAbs) δ := by
  obtain ⟨-, h, J, hJCondition, hJSum, hJCubic, hJEstimate⟩ := ja D D α N β β a n p c.bs c.bs
  exact ⟨_, ⟨fun y m => ⟨hJCondition y m, a.2.2.2 y m⟩, hJSum, fun f h => (hJCubic f h).1⟩, fun s h y m => Eq.trans (congrArg (dyadicScale _)
    (funext fun j => funext ((hJCubic _ (h j)).2 y m))) (det_cons_mulVec_eq_det_mul (J y) (s (reindexRat α y)) fun j k => directionalDeriv D (β k) (s · j) (reindexRat α y)),
      fun M k f h => mul_assoc M _ _ ▸ hJEstimate M k f h⟩
omit c in
theorem nat_abs_killing_det_pos : 0 < (killingMatrix2 D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun e => L.killing_det_ne_zero (R := ℝ) D.mem
  ((Int.cast_det (killingMatrix2 D.L ℤ)).symm.trans (by rw [e, Int.cast_zero]))
theorem heightDominated_twisted_pullback (ja : ModelValuationsAndHeights.existsUnitJacobianMinor) (a : D.EquivariantBasisChanges D α) (h : WronskianPullbackConditions β α q δ) (p : 0 < w) (ho : ∀ i, D.IsHolomorphicAtIdentity (η · i))
    (im : ∀ y ∈ D.X, ∃ I, W.directionalJetDet D β (fun x => η x ∘ I) y ≠ 0)
    (b : ∀ M j f, 0 < M → D.IsAutomorphicForm M (w * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖η y‖ ^ j) :
    Db D w fun y i => δ y ^ w * η (reindexRat α y) i := ⟨p, fun j f m => by
  obtain ⟨δ', h'⟩ := height_properties_of_number_field_eq c ja (ModularFunctionBounds.GaloisTransferData.basisChange_inv a) (N := ∏ x : _ × _, (α⁻¹ x.1 x.2).den)
    (fun i k => Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, k))) (Finset.prod_pos fun _ _ => Rat.den_pos _)
  have e : ∀ x, reindexRat α⁻¹ (reindexRat α x) = x := fun x => ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x)
    ((Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans ((congrArg (Matrix.map · (Rat.castHom ℝ)) (mul_eq_one_comm.1 (ModularFunctionBounds.GaloisTransferData.mul_inv_cancel2 a))).trans
      (Matrix.map_one _ (map_zero _) (map_one _)))))).trans (one_mulVec x)
  refine (b _ j _ (mul_pos three_pos (mul_pos (Nat.pow_pos (Finset.prod_pos fun _ _ => Rat.den_pos _)) nat_abs_killing_det_pos))
    (h'.coordForm 3 _ f m)).imp fun C t y n => ?_
  obtain ⟨I, i⟩ := im y n
  have s := h.wr (fun x => η (reindexRat α⁻¹ x) ∘ I) (fun j => h'.ne.2.2 _ (ho _)) y n
  rw [h'.wr (fun x => η x ∘ I) (fun j => ho _) _ (h.ne.1 y n).2] at s
  simp only [e] at s
  rw [← mul_assoc, right_eq_mul₀ i] at s
  have := mul_le_mul_of_nonneg_left (t _ (h.ne.1 y n).2) (norm_nonneg (δ y ^ (w * j)))
  rw [← norm_mul, ← mul_assoc, ← mul_pow, s, one_pow, one_mul, e, mul_left_comm, pow_mul, norm_pow, ← mul_pow, ← norm_smul] at this
  exact this⟩
theorem eq_const_mul_of_ratio_equivariance (it : scaleFactor5.ChartAnalyticityLaws) (h : WronskianPullbackConditions β α q δ) (m : y ∈ D.X) (fx : reindexRat α y = y) (li : ∀ u a, isChartAnalyticAt D u y → u y ≠ 0 →
      (∀ᶠ x in 𝓝[D.X] y, u (reindexRat α x) = a * u x) → ∀ᶠ x in 𝓝[D.X] y, u x = u y) (a : D.IsHolomorphicAtIdentity f) (b : D.IsHolomorphicAtIdentity g) (hAtZero3 : f y ≠ 0) (hStepAux5 : g y ≠ 0)
    {ρ : ℂ} (e : ∀ x ∈ D.X, f (reindexRat α x) * g x = ρ * (g (reindexRat α x) * f x)) : ∀ x ∈ D.X, f x = f y / g y * g x := by
  have ho := fun f h => (it D f).1.1 h
  have n := (c.continuous_level_four_map b y m).eventually_ne hStepAux5
  refine (it D f).2.2 (fun x => f y / g y * g x) D.X (fun x p => ⟨p, self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
    (fun x p => ⟨ho f a x p, ho _ ((holomorphicAtIdentitySubalgebra D).smul_mem b _) x p⟩) y m ((n.and (li (fun x => f x / g x) ρ ?_ (div_ne_zero hAtZero3 hStepAux5)
      ((n.and (((c.continuous_level_four_map (h.ne.2.2 g b) y m).eventually_ne ((congrArg g fx).trans_ne hStepAux5)).and self_mem_nhdsWithin)).mono fun x t => ?_))).mono
        fun x t => (div_eq_iff t.1).1 t.2)
  · obtain ⟨φ, p1, p2⟩ := ho f a y m
    obtain ⟨ψ, hPsiRegular, hPsiEventuallyEq⟩ := ho g b y m
    exact ⟨_, p1.div hPsiRegular ((hPsiEventuallyEq.self_of_nhdsWithin m).symm.trans_ne hStepAux5), (p2.and hPsiEventuallyEq).mono fun x t => congrArg₂ (· / ·) t.1 t.2⟩
  · rw [← mul_div_assoc, div_eq_div_iff t.2.1 t.1, e x t.2.2]; ring
end PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
