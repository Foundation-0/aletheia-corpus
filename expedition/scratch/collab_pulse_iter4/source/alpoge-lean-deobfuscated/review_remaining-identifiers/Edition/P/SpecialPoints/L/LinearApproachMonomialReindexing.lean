/- Reading edition
Shows that linear approach growth is stable under scaled powers and uses it to normalize
monomial families into reindexed coordinate systems satisfying the expansion index
condition.
-/

import P.SpecialPoints.H.HomogeneousRelationDerivativeRows

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
open PureShimura2 Matrix MvPolynomial Filter Topology ModelValuationsAndHeights.K
open W (domainComplexDimension reindexRat directionalDeriv)
open scaleFactor5 (isChartAnalyticAt)
variable {D : Datum2} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ} {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ} {y : Vec2 D.n ℝ}
  {u : Vec2 D.n ℝ → σ → ℂ} {η : Vec2 D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : Vec2 D.n ℝ → ℂ}
theorem linear_approach_const_mul_pow (h : EntrywiseAnalyticAt.Control D j f) (t : ℂ) (e : ∀ y ∈ D.X, g y = t * f y ^ w) : EntrywiseAnalyticAt.Control D (w * j) g :=
  let ⟨C, c⟩ := h; ⟨‖t‖ ^ 2 * C ^ w, fun y m => by
    have : 0 ≤ EntrywiseAnalyticAt.blockMinGram D y := norm_nonneg _
    rw [e y m, norm_mul, norm_pow, mul_pow, pow_right_comm, mul_comm w, pow_mul, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (c y m) w) (by positivity)⟩
theorem expansionIndex_of_covering_coords (channelSide : SingletonBaseCriterion) (M0 : 0 < M) (hCubeMul : 3 ∣ M) (h : IndependentExpansion D M w η) {p : Fin r → Prop} (b : ∀ i, p i → EntrywiseAnalyticAt.Control D w (η · i))
    (n : ∀ y ∈ D.X, ∃ i, p i ∧ η y i ≠ 0) : scaleFactor5.ExpansionTermIndex M w η := by
  obtain ⟨T, e⟩ : ∃ T : Finset (Fin r), ∀ i, i ∈ T ↔ p i := by classical exact ⟨Finset.univ.filter p, Finset.mem_filter_univ⟩
  refine ⟨⟨_, channelSide D M w r η T M0 hCubeMul h (fun i x => b i ((e i).1 x)) fun y x => (n y x).imp fun i v => ⟨(e i).2 v.1, v.2⟩, fun S x => ?_⟩,
    h.2.1, homogeneous_coefficients_coord h.2, h.1, fun j f => (h.2.2 j f).1⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 x
  exact Finset.card_singleton i
theorem exists_normalized_monomial_reindex [Fintype κ] (channelSide : SingletonBaseCriterion) (M0 : 0 < M) (hCubeMul : 3 ∣ M) (W : HasLocalProductExpansion.LaurentPoly D M η w) (hJCastNonneg : 0 < j) {Q : κ → MvPolynomial (Fin r) ℂ}
    (q : ∀ i, (Q i).IsHomogeneous j ∧ ∀ t, EntrywiseAnalyticAt.Control D (w * j) fun y => t * eval (η y) (Q i)) (n : ∀ y ∈ D.X, ∃ i, eval (η y) (Q i) ≠ 0) :
    ∃ m ≤ Fintype.card κ + r ^ j, ∃ (e : Fin m → κ ⊕ (Fin j → Fin r)) (t : ℂ) (θ : Vec2 D.n ℝ → Fin m → ℂ), t ≠ 0 ∧
      (scaleFactor5.ExpansionTermIndex M (w * j) θ ∧ ‖θ D.y₀‖ = 1) ∧ ∀ y i, θ y i = t * eval (η y) ((e i).elim Q fun I => ∏ l, X (I l)) := by
  obtain ⟨m, l, e, t, t0, h⟩ := rankStructure j (fun y : D.X => η y) Q ⟨_, mem_connectedComponentIn D.mem⟩ fun y => n y y.2
  obtain ⟨θ, hθ⟩ : ∃ θ : Vec2 D.n ℝ → Fin m → ℂ, ∀ y i, θ y i = t * eval (η y) ((e i).elim Q fun I => ∏ l, X (I l)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := h (fun y => θ y) fun y => hθ y
  have hm : ∀ a : κ ⊕ (Fin j → Fin r), (a.elim Q fun I => ∏ l, X (I l)).IsHomogeneous j := Sum.rec (fun i => (q i).1) isHomogeneous_prod_X3
  have hTheta : ∀ i, D.IsAutomorphicForm M (w * j) (θ · i) := fun i => homogeneous_congr (homogeneous_const_mul t (homogeneous_coefficients_eval (homogeneous_coefficients_coord W) (hm (e i)))) fun y _ => hθ y i
  refine ⟨m, l, e, t, θ, t0, ⟨expansionIndex_of_covering_coords channelSide M0 hCubeMul ⟨h1, mul_pos W.1 hJCastNonneg, fun i f => ⟨fun a => ?_, fun ⟨P, a, b⟩ => homogeneous_congr (homogeneous_coefficients_eval hTheta a) b⟩⟩
    (p := fun i => ∃ b, e i = .inl b) (fun i ⟨b, x⟩ => ?_) fun y x => h3 ⟨y, x⟩, h2⟩, hθ⟩
  · obtain ⟨P, p1, p2⟩ := (W.2 (j * i) f).1 (by rwa [← mul_assoc])
    obtain ⟨P', hPFirst, hLiftMem⟩ := h4 i P p1
    exact ⟨P', hPFirst, fun y x => (p2 y x).trans (hLiftMem ⟨y, x⟩)⟩
  · rw [show (θ · i) = fun y => t * eval (η y) (Q b) from funext fun y => by rw [hθ, x]; rfl]
    exact (q b).2 t
end PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
