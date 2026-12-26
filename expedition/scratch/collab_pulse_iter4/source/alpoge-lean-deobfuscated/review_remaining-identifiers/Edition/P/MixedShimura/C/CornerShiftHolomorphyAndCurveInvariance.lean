/- Reading edition
Shows corner-shifted admissible discs stay holomorphic at the identity, that corner spans
lie in tangent images, that analyticity persists near the origin, and assembles the curve
invariance statement.
-/

import P.MixedShimura.Z.ZariskiClosureOfDiscs

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
namespace N
theorem holomorphic_of_corner_shift {T U : ℂ → CoordinateFamily (g + r)} (hT : IsAdmissibleDisc2 T) {S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, AnalyticAt ℂ S fun i j => T t i j) (hUDef6 : ∀ t, U t = T t + idempotent_combination_mul g (Matrix.of (S (T t)))) :
    IsHolomorphicAtIdentity (partitionEntropy U) := fun p => by
  simp only [partitionEntropy, hUDef6, Matrix.add_apply, idempotent_combination_mul, reindex_apply, submatrix_apply]
  generalize finSumFinEquiv.symm p.1 = i, finSumFinEquiv.symm p.2 = j
  refine (hT.1 p).fun_add ?_
  rcases i with i | i <;> rcases j with j | j
  iterate 3 exact differentiableOn_const (0 : ℂ)
  exact fun t h => (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((h1 t h).comp_of_eq (analyticOn_of_admissible_disc hT t h) rfl) i)
    j).differentiableAt.differentiableWithinAt
theorem corner_span_le_tangentImage (l : auxiliaryForms) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {p : CoordinateFamily (g + r)} (hp : p ∈ siegelBlockMatrices g r) :
    (baseChangeSubmodule ℂ 𝔲).map (lowerRightBlockLinearMap ℂ g r) ≤ lieTangentSubspace (modular_uniform_below_budget g 𝔲) p := by
  rintro _ ⟨S, d1, rfl⟩
  obtain ⟨-, m1, -, hUSpec⟩ := ((l.hMatrixInput g r).2.2 p hp).2.2.2.2.2 𝔲 hu
  obtain ⟨𝒬, hDefinable, hCover⟩ := l.projector g r _ _ m1
  refine hCover _ fun P hP => ?_
  rw [funext fun t : ℂ => hDefinable P hP (p + t • lowerRightBlockLinearMap ℂ g r S) (hUSpec.ge ⟨_, Submodule.smul_mem _ t d1, by rw [← map_smul]; rfl⟩),
    deriv_const]
theorem eventually_analytic_and_near {T : ℂ → CoordinateFamily (g + r)} (hT : IsAdmissibleDisc2 T) {S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ}
    (h : AnalyticAt ℂ S (T 0)) {P : CoordinateFamily (g + r) → Prop} (h' : ∀ᶠ p in 𝓝[siegelBlockMatrices g r] (T 0), P p) :
    ∀ᶠ t in 𝓝 0, (AnalyticAt ℂ S fun i j => T t i j) ∧ P (T t) :=
  have c := (analyticOn_of_admissible_disc hT 0 (mem_ball_self one_pos)).continuousAt
  (c.eventually h.eventually_analyticAt).and (((tendsto_nhdsWithin_iff (f := T)).2
    ⟨c, eventually_of_mem (ball_mem_nhds _ one_pos) hT.2⟩).eventually h')
end N
open N

theorem curve_invariance_of_inputs (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (b : factorization3) (ju : CurveAtypicalityStatement) (aevalTower_aeval_scaled : GrowthStatement) : CurveInvarianceStatement := fun g =>
    EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (b.frobBase g) (ju g)) (aevalTower_aeval_scaled g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ju⟩, aevalTower_aeval_scaled⟩ r 𝔲 D V T₁ hV hT₁ h1 h2 ⟨t₀, t1, t2⟩ => by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have hp := hT₁.2 0 z0
  obtain ⟨⟨_, -, s1⟩, s2⟩ := b.degBound3 g r M c 𝒯 hg 𝔲 D
  obtain ⟨Z, -, hZMem⟩ := s1 _ hp
  obtain ⟨hIterates, -, -, S, hFrame, hScale⟩ := s2 Z _ hZMem
  obtain ⟨T, hT, e0, r1, -, r2, hTSpec⟩ := shrink_curve_to_eventual l hT₁ (P := fun p => p ∈ V ∧ (AnalyticAt ℂ S fun i j => p i j) ∧
    Matrix.of (S p) ∈ baseChangeSubmodule ℂ 𝔲 ∧ p + idempotent_combination_mul g (Matrix.of (S p)) ∈ Z.Z) ((eventually_of_mem (ball_mem_nhds _ one_pos) h1).and
      (eventually_analytic_and_near hT₁ hFrame hScale)) ⟨t₀, t1, fun e => t2 (by rw [e]; exact mem_own_lie_domain _ hp)⟩
  rw [e0] at hp hIterates t2 ⊢
  have m := fun T h => ((l.hMatrixInput g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  obtain ⟨U, hUDef6⟩ : ∃ U : ℂ → CoordinateFamily (g + r), ∀ t, U t = T t + idempotent_combination_mul g (Matrix.of (S (T t))) := ⟨_, fun _ => rfl⟩
  have a1 : ∀ t ∈ ball (0 : ℂ) 1, U t ∈ lieLocus (modular_uniform_below_budget g 𝔲) (T t) := fun t h => (m _ (hT.2 t h)).2.2.2.ge ⟨_, (r1 t h).2.2.1, hUDef6 t⟩
  have a3 := holomorphic_of_corner_shift hT (fun t h => (r1 t h).2.1) hUDef6
  have hAOneZero := a1 0 z0
  have w := fun T T' h h' => ((l.hPartitionInput g r _ T (m T h).2.1).2.1 T' h').2.1
  have hV' := ((((b.hBoundInput3 g r M c 𝒯 hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).2
  refine ((aevalTower_aeval_scaled r 𝔲 D V hV _ hp).1 _ hAOneZero.1 ((D.sep _ hp _ hAOneZero.1).2 (mem_orbit_hull _ hAOneZero))).2 (ju r 𝔲 D V Z U hV
    ⟨a3, fun t h => (a1 t h).1⟩ (hIterates hAOneZero) (fun t h => ⟨hV' _ (r1 t h).1 (a1 t h), by rw [hUDef6]; exact (r1 t h).2.2.2⟩) ?_
      fun 𝔩 hScaledLe hCapacityLe => transcendence_bound_add_finrank G hT.1 a3 (r2 _ h2) (U := lieTangentSubspace (𝔩 ⊓ specialHull 𝔲 (U 0)) (U 0)) fun Δ h => ?_)
  · by_contra! h
    refine t2 (hTSpec _ _ (m _ hp).2.1 (fun t ht => ?_) t₀ t1)
    rw [← w _ _ hp hAOneZero, ← h t ht, w _ _ (hT.2 t ht) (a1 t ht)]
    exact mem_own_lie_domain _ (hT.2 t ht)
  rw [((l.hPartitionInput g r _ _ hScaledLe).2.2.2.1 _ ((m _ hAOneZero.1).1.left_combined_of_linear_input l)).2.2.1]
  exact ⟨tangent_mem_of_disc_in_special l h hScaledLe hCapacityLe, tangent_space_mono le_sup_right _ (corner_span_le_tangentImage l D.symm hAOneZero.1 (tangent_mem_of_diff_mem h fun t ht =>
    ⟨_, (r1 t ht).2.2.1, by rw [hUDef6, add_sub_cancel_left]; rfl⟩))⟩
end MixedShimura2
