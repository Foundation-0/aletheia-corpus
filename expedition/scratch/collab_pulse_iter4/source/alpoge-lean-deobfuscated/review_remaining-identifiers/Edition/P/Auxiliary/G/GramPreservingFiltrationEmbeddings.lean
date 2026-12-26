/- Reading edition
Shows Gram-preserving maps keep norms, distances, zero, and into complete CAT(0) cones
scaling and box addition, then extends P.cls to a centered filtration embedding.
-/

module

public import P.Auxiliary.U.UniformlyBoundedRepresentativesAndDensity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels
open MetricCone

structure PreservesGram {X Y : Type*} [GramCone X] [MetricSpace Y] [MetricCone Y] (ι : X → Y) : Prop where
  pairing2 : ∀ x z, MetricCone.pairing2 (ι x) (ι z) = pairing2 x z

namespace PreservesGram
variable {X Y : Type*} [GramCone X] [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y] {ι : X → Y} (h : PreservesGram ι)
include h

omit [CompleteCATZeroSpace Y] in
theorem norm_sq_eq_pairing_self (x : X) : MetricCone.norm2 (ι x) ^ 2 = GramCone.pairing2 x x := by rw [← inner_self, h.pairing2]

omit [CompleteCATZeroSpace Y] in
theorem norm2 (x : X) : MetricCone.norm2 (ι x) = norm2 x := by
  rw [← sq_eq_sq₀ (normOf_nonneg _) dist_nonneg, h.norm_sq_eq_pairing_self, GramCone.norm_sq_eq_gram_self]

omit [CompleteCATZeroSpace Y] in
theorem dist_eq3 (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_norm_sq_sub_inner, h.norm_sq_eq_pairing_self, h.norm_sq_eq_pairing_self, h.pairing2, GramCone.dist_sq_eq_gram]

omit [CompleteCATZeroSpace Y] in
theorem map_zero : ι 0 = 0 := normOf_eq_zero.1 (by rw [h.norm2, GrowthScaleModels.norm2, dist_self])

theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, dist_sq_eq_norm_sq_sub_inner, normOf_smul, mul_pow, inner_smul_right2, h.norm_sq_eq_pairing_self,
    h.norm_sq_eq_pairing_self, h.pairing2, GramCone.gram_smul_right, GramCone.gram_smul_left]
  ring

theorem box (x z : X) : ι (x ⊞ z) = ι x ⊞₂ ι z := by
  have e : MetricCone.norm2 (ι x ⊞₂ ι z) ^ 2 = GramCone.pairing2 (x ⊞ z) (x ⊞ z) := by
    rw [normOf_box_sq, h.norm_sq_eq_pairing_self, h.norm_sq_eq_pairing_self, h.pairing2, GramCone.gram_box_self]
  refine eq_add_of_norm_le ((sq_le_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 (by rw [e, h.norm_sq_eq_pairing_self])) ?_
  rw [e, h.pairing2, h.pairing2, GramCone.gram_box_self, GramCone.inner_comm (x ⊞ z), GramCone.inner_comm (x ⊞ z)]
  linarith [GramCone.gramBoxSuperadditive x x z, GramCone.gramBoxSuperadditive z x z, GramCone.inner_comm x z]
end PreservesGram

namespace AdmissibleModelData
variable {R : GrowthScale} {S : AdmissibleModelData R} {u : ℕ → ℕ} (P : S.d.ConeLimitData R.U u S.lam)

theorem dist_cls_eq_of_bounded_reps {x z : S.ambientCone} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.IsAdmissibleRep y x) (h' : S.IsAdmissibleRep y' z)
    (sl : S.A.UniformlyBounded S.lam c y) (sl' : S.A.UniformlyBounded S.lam c' y') : dist (P.cls y) (P.cls y') = dist x z := by
  have lim := P.tendsto_scaled_dist_smul (max c c') y y' 1 (UniformStepBounds.uniformlyBounded_mono sl (le_max_left _ _))
    (UniformStepBounds.uniformlyBounded_mono sl' (le_max_right _ _))
  simp only [one_smul] at lim
  exact tendsto_nhds_unique lim (h.tendsto_dist_ultraproduct h')

theorem exists_centered_gram_embedding : ∃ ι : S.X → Filtration2 P.𝔏, PreservesGram ι ∧ (∀ x, (ι x).centerByFirstMoment = ι x) ∧
    ∀ (x : S.X) c y, S.IsAdmissibleRep y x.1 → S.A.UniformlyBounded S.lam c y → ι x = P.cls y := by
  have rep : ∀ x : (⋃ a, S.boundedStepPoints a), ∃ y c, S.IsAdmissibleRep y x.1.1 ∧ S.A.UniformlyBounded S.lam c y := fun x => by
    obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := exists_common_bounded_reps x.2 x.2
    exact ⟨y, c, hy, sl⟩
  choose r c hr sl using rep
  have hLip : LipschitzWith 1 fun x => P.cls (r x) := .mk_one fun x z =>
    (dist_cls_eq_of_bounded_reps P (hr x) (hr z) (sl x) (sl z)).le
  have cont := (S.dense_iUnion_bounded.lipschitzWith_extend hLip).continuous
  have val : ∀ (x : S.X) c y, S.IsAdmissibleRep y x.1 → S.A.UniformlyBounded S.lam c y →
      S.dense_iUnion_bounded.extend (fun x => P.cls (r x)) x = P.cls y := fun x c y h sl' => by
    have mem := mem_iUnion_bounded_of_rep h sl'
    rw [S.dense_iUnion_bounded.extend_eq hLip.continuous ⟨x, mem⟩, ← dist_eq_zero, dist_cls_eq_of_bounded_reps P (hr _) h (sl _) sl', dist_self]
  refine ⟨_, ⟨fun x z => ?_⟩, fun x => ?_, val⟩
  · refine eq_of_eq_on_bounded_reps_prod (f := fun p => MetricCone.pairing2 (S.dense_iUnion_bounded.extend _ p.1) (S.dense_iUnion_bounded.extend _ p.2))
      (g := fun p => pairing2 p.1 p.2) (continuous_inner2.comp (cont.prodMap cont)) GramCone.continuous_inner2
      (fun x z c y y' h h' sl sl' => ?_) x z
    simp only [val x c y h sl, val z c y' h' sl']
    exact tendsto_nhds_unique (P.tendsto_scaled_inner2 c y y' sl sl') (h.tendsto_scaled_inner h')
  · have mean : Continuous (Filtration2.firstMoment : Filtration2 P.𝔏 → ℝ) :=
      (LipschitzWith.of_dist_le' (K := 1) fun a b => by
        rw [one_mul, Real.dist_eq, ← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, Filtration2.dist_sq_eq_centerByFirstMoment_add_firstMoment P.v.mass_eq_one a b]
        exact le_add_of_nonneg_left (sq_nonneg _)).continuous
    have zero : (S.dense_iUnion_bounded.extend (fun x => P.cls (r x)) x).firstMoment = 0 := by
      refine eq_of_eq_on_bounded_reps (mean.comp cont) (g := fun _ => 0) continuous_const (fun x c y h sl => ?_) x
      rw [Function.comp, val x c y h sl]
      exact tendsto_nhds_unique (P.tendsto_scaled_degree c y sl) h.1.mean.tendsto_div_nhds_zero
    rw [Filtration2.centerByFirstMoment, zero, neg_zero, Filtration2.translate_zero]
end AdmissibleModelData

end AuxiliaryTheory.GrowthScaleModels
