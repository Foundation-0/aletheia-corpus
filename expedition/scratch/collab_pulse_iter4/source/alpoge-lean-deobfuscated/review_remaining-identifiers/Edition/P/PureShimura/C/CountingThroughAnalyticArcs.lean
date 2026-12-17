/- Reading edition
Bounds integer constraint coefficients, analyzes translates along unipotent charts, and
combines analytic chart and Siegel bounds to prove that integral points of bounded height
produce analytic arcs, yielding the counting implication.
-/

import P.PureShimura.H.HeightCountingAffineChart

set_option autoImplicit false
noncomputable section
namespace PureShimura2.N.HeightCounting
open Matrix Complex Filter Topology PureShimura2.Datum2 HermitianTransfer.B PureShimura2.N.ComplexStructureProjections PureShimura2.N.NilpotentOrbitSlice Metric MvPolynomial
open Siegel2.Count2 (expMap IsTranslationBound DefiningMatrices ratio_scalar_descends Germ GermCountingHypothesis)
open PureShimura2.N.HolomorphicSliceChart (logHeight2 mul_adjoint_eq_one)
variable {D : Datum2}

def HasLocalDeformation (V : Set (Vec2 D.n ℝ)) (p : Vec2 D.n ℝ) (v : SquareMatrix D.n ℤ) : Prop := ∃ (y : ℂ → Vec2 D.n ℝ) (w : ℂ → SquareMatrix D.n ℂ),
  D.LocalModelGrowth y ∧ Siegel2.IsHolomorphicAtIdentity (Siegel2.partitionEntropy w) ∧ y 0 = p ∧ w 0 = v.map (Int.cast : ℤ → ℂ) ∧ Siegel2.HasTranscendenceDegreeAtMost 1 (Siegel2.partitionEntropy w) ∧
    ∀ t ∈ ball (0 : ℂ) 1, y t ∈ V ∧ D.PreservesPeriodFlag (w t) (y t)
def PointCountHypotheses (V : Set (Vec2 D.n ℝ)) (T : ℝ) (p : Vec2 D.n ℝ) (v : SquareMatrix D.n ℤ) : Prop :=
  p ∈ V ∧ D.PreservesPeriodFlag (v.map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v i j : ℝ)| ≤ T
def tripleNormLimit (a : D.NilpotentConeData) (B : ℝ) (s : Set (Vec2 D.n ℝ)) : Set (Vec2 D.n ℝ) := {y | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ s,
  D.IsAdjointDomainShift (a.coordVal fun j => I * t j) x y ∧ ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
def point2 (g : SquareMatrix D.n ℂ) (x : Vec2 D.n ℝ) : Vec2 D.n ℝ := Classical.epsilon fun y => movesTo D g x y
theorem hyPos : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem

theorem constraint_coeff_bound (a : D.NilpotentConeData) {k M : ℕ} {v : SquareMatrix D.n ℤ} {B c : ℝ}
    (h : ∀ (ζ : Fin (a.m + k) → ℂ) (t : Fin a.m → ℝ) y, (∀ j, ‖ζ (Fin.castAdd k j) - I * (t j / (2 * M) : ℝ)‖ ≤ 2) →
      (∀ i, ‖ζ (Fin.natAdd a.m i)‖ ≤ 2) → ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ |B| →
      v.map (Int.cast : ℤ → ℂ) * D.complexAdjoint y = D.complexAdjoint y * v.map (Int.cast : ℤ → ℂ) → ‖ratio_scalar_descends (constraintRows a v) ζ‖ ≤ c)
    (e : (Fin D.n × Fin D.n) ⊕ Fin k) (l : Fin (a.m + k)) : |(constraintRows a v e l : ℝ)| ≤ c := by
  have s : ∀ i, ‖(Pi.single l 1 : _ → ℂ) i‖ ≤ 2 := fun i => by rw [Pi.single_apply]; split_ifs <;> norm_num
  have := (norm_le_pi_norm _ e).trans (h (Pi.single l 1) 0 0 (fun j => by simpa using s _) (fun i => s _) (by simp)
    (by rw [ad_ofReal_eq_map, ad_eq_ad_linear, map_zero, Matrix.map_zero _ ofReal_zero, mul_zero, zero_mul]))
  simpa [ratio_scalar_descends, Pi.single_apply] using this

variable (idealUnit : domainAutomorphismProperties) {x₀ y₁ : Vec2 D.n ℝ} (h₀ : x₀ ∈ D.X)
include idealUnit h₀
theorem pointMap_eq {g : SquareMatrix D.n ℂ} (u : isAutomorphismMatrix D g) (t : movesTo D g x₀ y₁) : point2 g x₀ = y₁ :=
  (((idealUnit D).2.2 x₀ h₀).2.2.2 _ _ u t).1 _ (Classical.epsilon_spec (p := fun y => movesTo D g x₀ y) ⟨_, t⟩)
theorem genericFiberMap {v : SquareMatrix D.n ℤ} (h : D.PreservesPeriodFlag (v.map (Int.cast : ℤ → ℂ)) x₀) :
    v.map (Int.cast : ℤ → ℂ) * D.complexAdjoint x₀ = D.complexAdjoint x₀ * v.map (Int.cast : ℤ → ℂ) := by
  have e : v.map (Int.cast : ℤ → ℂ) = (v.map (Int.cast : ℤ → ℝ)).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
  rw [e] at h ⊢
  have := congrArg ofRealHom.mapMatrix (((idealUnit D).2.2 x₀ h₀).2.2.1 _ h)
  rw [map_mul, map_mul] at this
  rw [ad_ofReal_eq_map]
  exact this

theorem arithmetic_action_preserves_curve (relfinrank_bounds_of_orbit_card : AdaptedValuationEstimates) {g : ℂ → SquareMatrix D.n ℂ} (hAnalytic2 : BoundedEntries (analyticAtSubalgebra 0) g) (hValid12 : ∀ s, isAutomorphismMatrix D (g s)) (t : movesTo D (g 0) x₀ y₁) :
    AnalyticAt ℂ (fun s => D.co D.y₀ (point2 (g s) x₀)) 0 ∧ ∀ᶠ s in 𝓝 0, movesTo D (g s) x₀ (point2 (g s) x₀) := by
  obtain ⟨Φ, analyticAt_chart, -, hRelBounds⟩ := relfinrank_bounds_of_orbit_card D _ hyPos y₁ t.1
  have i := mul_adjoint_eq_one (hValid12 0)
  have hAnalytic : AnalyticAt ℂ (F := hasGraphSizeBound D.n) (fun s => g s * logHeight2 (g 0)) 0 := (hAnalytic2.mul (BoundedEntries.const _)).hAnalytic2
  have T : Tendsto (fun s => g s * logHeight2 (g 0)) (𝓝 0) (𝓝 1) := by rw [← i]; exact hAnalytic.continuousAt
  have ev : ∀ᶠ s in 𝓝 0, movesTo D (g s) x₀ (point2 (g s) x₀) ∧ Φ (g s * logHeight2 (g 0)) = D.co D.y₀ (point2 (g s) x₀) :=
    (T.eventually (hRelBounds _ univ_mem)).mono fun s e => by
      have u := mul_mem12 (hValid12 s) (isAutomorphismMatrix_inv (hValid12 0) i)
      obtain ⟨y, -, b, c⟩ := e u
      rw [(((idealUnit D).2.2 x₀ h₀).2.2.2 _ _ (hValid12 0) t).2.1 _ _ u, mul_assoc, mul_eq_one_comm.1 i, mul_one] at b
      rw [pointMap_eq idealUnit h₀ (hValid12 s) b]
      exact ⟨b, c.symm⟩
  exact ⟨(analyticAt_chart.comp_of_eq hAnalytic i).congr (ev.mono fun _ e => e.2), ev.mono fun _ e => e.1⟩

variable {a : D.NilpotentConeData} {k M : ℕ} {ξ : Fin k → Vec2 D.n ℂ} (hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i) {r : ℝ} {V : Set (Vec2 D.n ℝ)}
include hξ
theorem translate_iff {p : (Fin a.m → ℂ) × (Fin k → ℂ)} (t : movesTo D (G a ξ p) x₀ y₁) (z : Fin a.m → ℂ) (y : Vec2 D.n ℝ) :
    D.IsAdjointDomainShift (a.coordVal z) y₁ y ↔ movesTo D (G a ξ ((z, 0) + p)) x₀ y := by
  rw [G_add_eq_mul a ξ idealUnit]
  exact (((idealUnit D).2.2 x₀ h₀).2.2.2 _ _ (isAutomorphism_sliceMap a idealUnit h₀ hξ p) t).2.1 _ _ (isAutomorphism_e2_combo a idealUnit z)

theorem upper_companion (relfinrank_bounds_of_orbit_card : AdaptedValuationEstimates) {Q : (Fin D.n × Fin D.n → ℂ) → (Fin (a.m + k) → ℂ) → Prop} {v : SquareMatrix D.n ℤ} {p : Fin (a.m + k) → ℂ}
    (t : movesTo D (G a ξ (P M r p)) x₀ y₁) (hQ : ∀ᶠ ζ in 𝓝 p, (movesTo D (G a ξ (P M r ζ)) x₀ y₁ → ζ = p) ∧
      ∀ d y, movesTo D (G a ξ (P M r ζ)) x₀ y → Q d ζ → y ∈ V ∧ D.PreservesPeriodFlag (matrixOfPairs d) y)
    (h : Germ Q (fun e => v e.1 e.2) p) : HasLocalDeformation V y₁ v := by
  obtain ⟨d, ζ, h1, h2, rfl, h4, h5, hHProp, h7⟩ := h
  choose H H0 hH using h7
  obtain ⟨b1, b2⟩ := arithmetic_action_preserves_curve idealUnit h₀ relfinrank_bounds_of_orbit_card (g := fun s => G a ξ (P M r (ζ s)))
    (sliceMap_mem_analytic a ξ (coefficients_of_affine_chart M r (vector_mem_analyticAt_iff.2 h2)).1 (coefficients_of_affine_chart M r (vector_mem_analyticAt_iff.2 h2)).2) (fun s => isAutomorphism_sliceMap a idealUnit h₀ hξ _) t
  obtain ⟨ρ, c1, c2⟩ := exists_scale_ball (b1.eventually_analyticAt.and (h1.eventually_analyticAt.and (b2.and
    ((h2.continuousAt.eventually hQ).and (hHProp.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))))
  have e : point2 (G a ξ (P M r (ζ (ρ * 0)))) x₀ = y₁ := by rw [mul_zero]; exact pointMap_eq idealUnit h₀ (isAutomorphism_sliceMap a idealUnit h₀ hξ _) t
  refine ⟨fun t => point2 (G a ξ (P M r (ζ (ρ * t)))) x₀, fun t => matrixOfPairs (d (ρ * t)), ⟨holomorphic fun t ht => (c1 t ht).1,
    fun t ht => (c1 t ht).2.2.1.1, by_contra fun n => h5 (c2 (fun s => ζ s = ζ 0) fun t ht => (c1 t ht).2.2.2.1.1 ?_)⟩,
    holomorphic (f := d) fun t ht => (c1 t ht).2.1, e, ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩,
    fun t ht => (c1 t ht).2.2.2.1.2 _ _ (c1 t ht).2.2.1 (c1 t ht).2.2.2.2.1⟩
  · have m : point2 (G a ξ (P M r (ζ (ρ * t)))) x₀ = y₁ := (by_contra fun m => n ⟨t, ht, m⟩ : _ = _).trans e
    rw [← m]
    exact (c1 t ht).2.2.1
  · change matrixOfPairs (d (ρ * 0)) = _
    rw [mul_zero, h4]
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((c1 t ht).2.2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem conj_invariant_of_kernel {v : SquareMatrix D.n ℤ} {s : Fin (a.m + k) → ℂ} (h : ratio_scalar_descends (constraintRows a v) s = 0) (ζ : Fin (a.m + k) → ℂ) :
    (G a ξ (P M r (ζ + s)))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r (ζ + s)) =
      (G a ξ (P M r ζ))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r ζ) := by
  have c : Commute (v.map (Int.cast : ℤ → ℂ)) (ad D.L ℂ (a.coordVal ((2 * M : ℂ) • fun j => s (Fin.castAdd k j)))) := by
    rw [complexCombo_eq, map_smul, ad_eq_ad_linear, map_smul, ← ad_eq_ad_linear]
    exact Commute.smul_right (sub_eq_zero.1 (Matrix.ext fun i j => (constraint_eval_commutator a v s i j).symm.trans (congrFun h _))).symm _
  have c' : Commute (v.map (Int.cast : ℤ → ℂ)) (D.e2 (a.coordVal ((2 * M : ℂ) • fun j => s (Fin.castAdd k j)))) :=
    ((Commute.one_right _).add_right c).add_right ((c.pow_right 2).smul_right _)
  rw [affineChart_add_of_tail_zero M r ζ fun i => (constraint_eval_tail a v s i).symm.trans (congrFun h _), G_add_eq_mul a ξ idealUnit, Matrix.mul_inv_rev, mul_assoc, mul_assoc,
    ← mul_assoc (v.map _), c'.eq, mul_assoc, nonsing_inv_mul_cancel_left _ _ (isAutomorphism_e2_combo a idealUnit _).1, mul_assoc]

variable (relfinrank_bounds_of_orbit_card : AdaptedValuationEstimates) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} (hV : Siegel2.F.Closed2 D.X (Siegel2.F.coordForm θ) V) {η : ℝ}
  (hEtaPos : 0 < η) {Θ : (Fin a.m → ℂ) × Vec2 D.n ℂ → κ → ℂ}
  (hAnalytic2 : AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ ball (D.co D.y₀ x₀) η))
  (hUniform14 : ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.IsAdjointDomainShift (a.coordVal z) x y →
    Siegel2.NonzeroScalarProportional (Θ (fun j => Siegel2.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y))
include relfinrank_bounds_of_orbit_card hEtaPos in
theorem energy {W : Set (Vec2 D.n ℝ)} (hW : W ∈ 𝓝[D.X] x₀) : ∃ (ψ : (Fin k → ℂ) → Vec2 D.n ℂ) (r : ℝ), 0 < r ∧ ∀ u ∈ ball 0 r,
    AnalyticAt ℂ ψ u ∧ ψ u ∈ ball (D.co D.y₀ x₀) η ∧ ∃ x ∈ W, movesTo D (G a ξ (0, u)) x₀ x ∧ D.co D.y₀ x = ψ u := by
  obtain ⟨Φ, analyticAt_chart, -, hRelBounds⟩ := relfinrank_bounds_of_orbit_card D _ hyPos x₀ h₀
  have i : AnalyticAt ℂ (fun u : Fin k → ℂ => ((0 : Fin a.m → ℂ), u)) 0 := analyticAt_const.prod analyticAt_id
  have hAnalyticU : AnalyticAt ℂ (fun u => Φ (G a ξ (0, u))) 0 :=
    (analyticAt_chart.comp_of_eq (analyticAt_sliceMap a ξ 0) (G_zero a ξ)).comp_of_eq i rfl
  have ev : ∀ᶠ u in 𝓝 0, ∃ x ∈ W, movesTo D (G a ξ (0, u)) x₀ x ∧ D.co D.y₀ x = Φ (G a ξ (0, u)) :=
    (((tendsto_sliceMap_one a ξ).comp i.continuousAt).eventually (hRelBounds W hW)).mono fun u e => e (isAutomorphism_sliceMap a idealUnit h₀ hξ _)
  obtain ⟨x, -, t, e⟩ := ev.self_of_nhds
  rw [show G a ξ (0, 0) = 1 from G_zero a ξ] at t
  rw [(((idealUnit D).2.2 x₀ h₀).2.2.2 _ _ one_mem8 (movesTo_one_self h₀)).1 x t] at e
  rw [e]
  exact ⟨_, Metric.eventually_nhds_iff_ball.1 (hAnalyticU.eventually_analyticAt.and
    ((hAnalyticU.continuousAt.eventually_mem (ball_mem_nhds _ hEtaPos)).and ev))⟩

include relfinrank_bounds_of_orbit_card hM hV hEtaPos hAnalytic2 hUniform14
theorem chart2 : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r < r₁ → r ≤ 1 / 4 → ∃ (n : ℕ) (F : Fin n → (Fin (a.m + k) → ℂ) → ℂ),
    (∀ q ∈ closure (expMap '' {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r}), ∀ i, AnalyticAt ℂ (F i) q) ∧
    ∀ ζ y, (∀ j, -r < ((P M r ζ).1 j).im) → ‖(P M r ζ).2‖ < r → movesTo D (G a ξ (P M r ζ)) x₀ y →
      (y ∈ V ↔ ∀ i, F i (expMap ζ) = 0) := by
  obtain ⟨ψ, r₁, hrPos5, hψ⟩ := energy idealUnit h₀ hξ relfinrank_bounds_of_orbit_card hEtaPos (a := a) hUniform14
  obtain ⟨n, Q, hQ⟩ := frameEquations hV
  clear hUniform14 hV relfinrank_bounds_of_orbit_card
  refine ⟨min r₁ η, lt_min hrPos5 hEtaPos, fun r hrPos5 r1 r2 => ⟨n, fun i q => eval (Θ (fun j => Real.exp (Real.pi * r / M) *
    q (Fin.castAdd k j), ψ fun i => size2 (q (Fin.natAdd a.m i)))) (Q i), fun q hq i => ?_, fun ζ y h1 h2 t => ?_⟩⟩
  · obtain ⟨hqBall, u, hu, e⟩ : q ∈ closedBall 0 1 ∩ (fun q i => q (Fin.natAdd a.m i)) ⁻¹'
        ((fun u i => exp (2 * Real.pi * I * (u i + I))) '' closedBall (0 : Fin k → ℂ) r) := by
      refine closure_minimal ?_ (isClosed_closedBall.inter
        (((isCompact_closedBall _ _).image (by fun_prop)).isClosed.preimage (by fun_prop))) hq
      rintro _ ⟨ζ, ⟨b, c⟩, rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), _,
        mem_closedBall_zero_iff.2 c.le, funext fun i => by simp only [P, expMap, sub_add_cancel]⟩
      rw [expMap, norm_exp, Real.exp_le_one_iff]
      simpa using mul_nonneg Real.two_pi_pos.le (b j)
    rw [mem_closedBall_zero_iff] at hqBall hu
    have l := fun i => logChart_exp_inverse (((norm_le_pi_norm u i).trans hu).trans r2)
    simp only [fun i => show exp (2 * Real.pi * I * (u i + I)) = q (Fin.natAdd a.m i) from congrFun e i] at l
    obtain ⟨b1, b2, -⟩ := hψ u (mem_ball_zero_iff.2 (hu.trans_lt (r1.trans_le (min_le_left _ _))))
    have c : ∀ j, AnalyticAt ℂ (fun q : Fin (a.m + k) → ℂ => q j) q := vector_mem_analyticAt_iff.2 analyticAt_id
    have e' : (fun i => size2 (q (Fin.natAdd a.m i))) = u := funext fun i => (l i).1
    have c1 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) i => size2 (q (Fin.natAdd a.m i))) q :=
      vector_mem_analyticAt_iff.1 fun i => (l i).2.comp_of_eq (c _) rfl
    have c2 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) j => (Real.exp (Real.pi * r / M) : ℂ) * q (Fin.castAdd k j)) q :=
      vector_mem_analyticAt_iff.1 fun j => analyticAt_const.mul (c _)
    refine Siegel2.Count2.analyticAt_eval_polynomial _ q (vector_mem_analyticAt_iff.2 ((hAnalytic2 _ ⟨mem_ball_zero_iff.2 ((pi_norm_lt_iff (Real.exp_pos _)).2 fun j => ?_),
      ?_⟩).comp_of_eq (c2.prod (b1.comp_of_eq c1 e')) rfl)) (Q i)
    · refine (norm_mul _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm q _).trans hqBall)).trans_lt ?_)
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_exp]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (r1.trans_le (min_le_right _ _)) Real.pi_pos) (Nat.cast_pos.2 hM)
    · rwa [← e'] at b2
  · obtain ⟨-, -, x, m, t', e⟩ := hψ _ (mem_ball_zero_iff.2 (h2.trans (r1.trans_le (min_le_left _ _))))
    have := m _ y (fun j => (neg_lt_neg (r1.trans_le (min_le_right _ _))).trans (h1 j)) ((translate_iff idealUnit h₀ hξ t' _ y).2 (by
      rwa [Prod.mk_add_mk, add_zero, zero_add]))
    rw [e] at this
    have e1 : (fun j => (Real.exp (Real.pi * r / M) : ℂ) * expMap ζ (Fin.castAdd k j)) =
        fun j => Siegel2.ex ((P M r ζ).1 j / (2 * M)) := funext fun j => by
      simp only [Siegel2.ex, expMap, P]
      rw [ofReal_exp, ← exp_add, sub_div, mul_div_cancel_left₀ _ (FrobeniusNorm hM)]
      congr 1
      push_cast
      linear_combination (Real.pi * r / M : ℂ) * I_mul_I
    have e2 : (fun i => size2 (expMap ζ (Fin.natAdd a.m i))) = (P M r ζ).2 := funext fun i => by
      simpa only [P, expMap, sub_add_cancel] using (logChart_exp_inverse (((norm_le_pi_norm _ i).trans h2.le).trans r2)).1
    exact hQ y t.1 _ (by rw [e1, e2]; exact this)

omit hξ
theorem exists_nhdsWithin_subringCounting (h0 : GermCountingHypothesis) (sl : LocalUnipotentChart) (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ s ∈ 𝓝[D.X] x₀, SubringCounting ε (PointCountHypotheses V) (HasLocalDeformation V) (tripleNormLimit a B s) := by
  classical
  obtain ⟨k, ξ, hξ, s1, O, hO, s2⟩ := sl D a x₀ h₀
  replace s1 : ∀ O ∈ 𝓝 0, {x | ∃ p ∈ O, movesTo D (G a ξ p) x₀ x} ∈ 𝓝[D.X] x₀ := s1
  replace s2 : ∀ p ∈ O, ∀ p' ∈ O, ∀ x, movesTo D (G a ξ p) x₀ x → movesTo D (G a ξ p') x₀ x → p = p' := s2
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨r₁, hrPos5, hr⟩ := chart2 idealUnit h₀ hξ relfinrank_bounds_of_orbit_card hM hV hEtaPos hAnalytic2 hUniform14
  obtain ⟨r, hrPos5, r1⟩ := exists_between (lt_min hrPos5 (lt_min δ0 (by norm_num : (0 : ℝ) < 1 / 4)))
  rw [lt_min_iff, lt_min_iff] at r1
  obtain ⟨n, F, hFProp, hFBound⟩ := hr r hrPos5 r1.1 r1.2.2.le
  obtain ⟨R, hR⟩ := rel a ξ M r x₀
  obtain ⟨c, c1, hc⟩ := constraint_eval_linear_bound a (k := k) M hM B
  clear hr hUniform14 hAnalytic2 hV sl
  have hValid12 := isAutomorphism_sliceMap a idealUnit h₀ hξ
  simp only [fun p => (inv_eq_right_inv (mul_adjoint_eq_one (hValid12 p))).symm] at hR
  have hRelIff : ∀ {ζ y} d, movesTo D (G a ξ (P M r ζ)) x₀ y → (IsTranslationBound R d ζ ↔ D.PreservesPeriodFlag (matrixOfPairs d) y) := fun d t =>
    (hR d _).trans ((((idealUnit D).2.2 x₀ h₀).2.2.2 _ _ (hValid12 _) t).2.2 _).symm
  have hE : ∀ ζ, DefiningMatrices F (fun i j => if i = j then 1 else 0) ζ ↔ ∀ i, F i (expMap ζ) = 0 := fun ζ => by simp [DefiningMatrices]
  let 𝔉 : Set (Fin (a.m + k) → ℂ) := {ζ | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r ∧
    (∃ x, movesTo D (G a ξ ((-fun j => I * (t j : ℂ), 0) + P M r ζ)) x₀ x) ∧ movesTo D (G a ξ (P M r ζ)) x₀ (point2 (G a ξ (P M r ζ)) x₀) ∧
      ‖point2 (G a ξ (P M r ζ)) x₀ + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
  have sub : 𝔉 ⊆ {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r} :=
    fun ζ ⟨t, ht, e, _⟩ => ⟨fun j => ((box hM e hrPos5 r1.2.2.le ht).1 j).1, (norm_coords_le_and_snd_lt_of_norm_add_lt hM e).2⟩
  obtain ⟨C, hC⟩ := h0 _ (Finset.univ.sup fun l => (R l).totalDegree) (Fin D.n × Fin D.n)
    ((Fin D.n × Fin D.n) ⊕ (Fin D.n × Fin D.n)) ((Fin D.n × Fin D.n) ⊕ Fin k) (Fin n) (Fin n) F 𝔉 1
    (fun ζ ⟨t, ht, e, _⟩ => (box hM e hrPos5 r1.2.2.le ht).1) (fun q hq => hFProp q (closure_mono (Set.image_mono sub) hq)) ε hε
  refine ⟨_, s1 _ (ball_mem_nhds 0 hrPos5), C * c ^ ε, fun T S v hT hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := fun ζ => point2 (G a ξ (P M r ζ)) x₀)).1 fun y hy => by
    obtain ⟨t, ht, x, ⟨p, m, u⟩, w, b⟩ := (hS y hy).1
    obtain ⟨ζ, e⟩ := surjective_affineChart r hM ((fun j => I * (t j : ℂ), 0) + p)
    have e' : (-fun j => I * (t j : ℂ), 0) + P M r ζ = p := by
      rw [e]; exact Prod.ext (neg_add_cancel_left _ _) (by simp)
    have w' := (translate_iff idealUnit h₀ hξ u _ y).1 w
    rw [← e] at w'
    have f := pointMap_eq idealUnit h₀ (hValid12 _) w'
    exact ⟨ζ, ⟨t, ht, by rw [e']; exact mem_ball_zero_iff.1 m, ⟨x, by rw [e']; exact u⟩, by rwa [f], by rwa [f]⟩, f⟩
  have hS2 := fun ζ (h : ζ ∈ S') => (hS _ (Finset.mem_image_of_mem _ h)).2
  have hT' : T ≤ c * T := le_mul_of_one_le_left (by linarith) c1
  have hIntIff : ∀ (v : SquareMatrix D.n ℤ) ζ, IsTranslationBound R (fun e => (v e.1 e.2 : ℂ)) ζ ↔
      D.PreservesPeriodFlag ((G a ξ (P M r ζ))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r ζ)) x₀ := fun v => hR _
  have hModelIff : ∀ {ζ y} (v : SquareMatrix D.n ℤ), movesTo D (G a ξ (P M r ζ)) x₀ y →
      (IsTranslationBound R (fun e => (v e.1 e.2 : ℂ)) ζ ↔ D.PreservesPeriodFlag (v.map (Int.cast : ℤ → ℂ)) y) := fun v => hRelIff _
  have key : ∀ v : SquareMatrix D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ T) → (∀ e j, |(constraintRows a (k := k) v e j : ℝ)| ≤ c * T) ∧
      (∀ s ζ, ratio_scalar_descends (constraintRows a v) s = 0 → IsTranslationBound R (fun e => (v e.1 e.2 : ℂ)) ζ → IsTranslationBound R (fun e => (v e.1 e.2 : ℂ)) (ζ + s)) ∧
      ∀ p ∈ S', IsTranslationBound R (fun e => (v e.1 e.2 : ℂ)) p → ‖ratio_scalar_descends (constraintRows a v) p‖ ≤ c * T := fun v b => by
    refine ⟨constraint_coeff_bound a (hc v T hT b), fun s ζ hs h => ?_, fun p hp h => ?_⟩
    · rwa [hIntIff, conj_invariant_of_kernel idealUnit h₀ hξ hs ζ, ← hIntIff]
    · obtain ⟨t, ht, e, -, w, b'⟩ := hS' hp
      exact hc v T hT b p t _ (box hM e hrPos5 r1.2.2.le ht).2.1 (box hM e hrPos5 r1.2.2.le ht).2.2.1
        (b'.trans (le_abs_self _)) (genericFiberMap idealUnit w.1 ((hModelIff v w).1 h))
  obtain ⟨p, hp, p', hp', hG⟩ := hC (c * T) S' (fun ζ e => v (point2 (G a ξ (P M r ζ)) x₀) e.1 e.2)
    (fun i j => if i = j then 1 else 0) R (hT.trans hT')
    (fun l => Finset.le_sup (f := fun l => (R l).totalDegree) (Finset.mem_univ l))
    (fun p hp => by
      obtain ⟨t, ht, e, -, w, -⟩ := hS' hp
      exact ⟨hS' hp, (hE p).2 ((hFBound _ _ (box hM e hrPos5 r1.2.2.le ht).2.2.2 (norm_coords_le_and_snd_lt_of_norm_add_lt hM e).2 w).1 (hS2 p hp).1),
        (hModelIff (v _) w).2 (hS2 p hp).2.1, fun e => ((hS2 p hp).2.2 _ _).trans hT'⟩)
    (fun p' hp' => ⟨_, key (v _) (hS2 p' hp').2.2⟩)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  obtain ⟨t, ht, e, ⟨x, u⟩, w, -⟩ := hS' hp
  have ev : ∀ᶠ ζ in 𝓝 p, ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r :=
    (continuous_const.add (continuous_affineChart M r)).norm.continuousAt.eventually_lt continuousAt_const e
  exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', upper_companion idealUnit h₀ hξ relfinrank_bounds_of_orbit_card
    (Q := fun d ζ => DefiningMatrices F (fun i j => if i = j then 1 else 0) ζ ∧ IsTranslationBound R d ζ) w (ev.mono fun ζ e' =>
      ⟨fun w' => injective_affineChart r hM (add_left_cancel (s2 _ (hδ (mem_ball_zero_iff.2 (e'.trans r1.2.1))) _
        (hδ (mem_ball_zero_iff.2 (e.trans r1.2.1))) x ((translate_iff idealUnit h₀ hξ w' _ x).1 ((translate_iff idealUnit h₀ hξ w _ x).2 u)) u)),
      fun d y w' q => ⟨(hFBound _ _ (box hM e' hrPos5 r1.2.2.le ht).2.2.2 (norm_coords_le_and_snd_lt_of_norm_add_lt hM e').2 w').2 ((hE ζ).1 q.1), (hRelIff _ w').1 q.2⟩⟩) hG⟩

omit idealUnit h₀ relfinrank_bounds_of_orbit_card hM hV hEtaPos hAnalytic2 hUniform14
theorem count2 : DefinabilityImpliesCounting := fun h0 _ idealUnit relfinrank_bounds_of_orbit_card sl hSl hUniform14 D M κ _ θ 𝒯 hM h3 b a V ε hV hε => by
  obtain ⟨B, hB⟩ := hSl D a
  obtain ⟨C, hC⟩ := a.hCompact2.1.induction_on (p := fun s => SubringCounting ε (PointCountHypotheses V) (HasLocalDeformation V) (tripleNormLimit a B s))
    (SubringCounting.of_empty fun _ ⟨_, _, _, h, _⟩ => h)
    (fun _ _ e h => h.of_subset_union h fun _ ⟨t, ht, x, m, w⟩ => Or.inl ⟨t, ht, x, e m, w⟩)
    (fun _ _ h k => h.of_subset_union k fun _ ⟨t, ht, x, m, w⟩ => m.imp (fun m => ⟨t, ht, x, m, w⟩) fun m => ⟨t, ht, x, m, w⟩)
    fun x hx => by
      obtain ⟨η, hEtaPos, Θ, hAnalytic2, m⟩ := hUniform14 D M κ θ 𝒯 hM h3 b a x hx
      obtain ⟨s, hs, h⟩ := exists_nhdsWithin_subringCounting idealUnit (a.hCompact2.2 hx) relfinrank_bounds_of_orbit_card hM hV hEtaPos hAnalytic2 m h0 sl B hε
      exact ⟨s, nhdsWithin_mono _ a.hCompact2.2 hs, h⟩
  exact ⟨C, fun T S v hT hS => hC T S v hT fun p hp => ⟨hB (hS p hp).2.1, (hS p hp).1, (hS p hp).2.2⟩⟩

end PureShimura2.N.HeightCounting
