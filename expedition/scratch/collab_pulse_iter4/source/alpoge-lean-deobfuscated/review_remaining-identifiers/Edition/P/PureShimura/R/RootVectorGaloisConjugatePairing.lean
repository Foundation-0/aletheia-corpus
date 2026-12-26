/- Reading edition
Shows that each root vector of nonzero weight, transported by an invertible Lie-algebra
intertwiner, is a Galois conjugate of a weight vector, pairs nontrivially with conjugates
of the base point, and has controlled conjugates.
-/

import P.PureShimura.T.TermModelAndLocalLiftHypotheses
import P.PureShimura.G.GaloisStableTorusAndTripleBlocks

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.coordDiff
open Matrix PureShimura2.L PureShimura2.LT.A normProduct.RealRootApproximation Complex Submodule
open Top (FrameReduction)
variable {D : Datum2} {E : Top.TriBits} {p : FrameReduction D E} (a : p.everyAtom) (j : Fin p.m)
include a

theorem exists_weight_sub_coord (σ l) : ∃ ρ, (p.P j).μ ρ = (p.P j).μ σ - p.A j *ᵥ Pi.single l ((p.P j).μ σ l) :=
  a j σ _ ⟨_, .s 0 l .z, by simp⟩
theorem exists_weight_coord_ne_zero (l) : ∃ σ, (p.P j).μ σ l ≠ 0 := by
  obtain ⟨-, hP, -, σ, h⟩ := p.bounded_equiv_of_indep_specialization j
  refine Set.eq_univ_iff_forall.1 ((p.P j).isActiveSlot.1.con {l | ∃ σ, (p.P j).μ σ l ≠ 0} ((Function.ne_iff.1 h).imp fun _ u => ⟨σ, u⟩) ?_) l
  rintro i ⟨σ, u⟩ k d
  obtain ⟨ρ, e⟩ := exists_weight_sub_coord a j σ i
  by_contra! z
  simp only [Set.mem_setOf_eq, not_exists, not_not] at z
  simpa [z, u, d, show p.A j k i = p.A j i k from congrFun₂ hP i k] using congrFun e k
theorem exists_weight_dot_ne_zero {v} (h : v ≠ 0) : ∃ σ, v ⬝ᵥ (p.P j).μ σ ≠ 0 := by
  by_contra! z
  obtain ⟨l, u⟩ := exists_vecMul_ne_zero (p.P j) h
  obtain ⟨σ, w⟩ := exists_weight_coord_ne_zero a j l
  obtain ⟨ρ, e⟩ := exists_weight_sub_coord a j σ l
  have := z ρ
  rw [e, dotProduct_sub, z, dotProduct_mulVec, dotProduct_single, zero_sub, neg_eq_zero, mul_eq_zero] at this
  exact this.elim (Int.cast_ne_zero.1 u) w
theorem mem_trace_space_of_orth_conj {x} (h : ∀ σ, B D.L (S σ (permutationTags D.y₀)) x = 0) : x ∈ T p := (mem_torus_iff p).2 fun j τ i => by
  obtain ⟨q, R⟩ := exists_finite_fiber_values D.mem (bracket_mem_component p j)
  have t := degree_blockSum_ge (p.P j)
  obtain ⟨c, e⟩ := R.line _ _ (B D.L (S τ.symm x) ((p.P j).e i)) (by simp) (e_isWeightVector _ i) (t.e0 i) ⟨bracket_mem_component p j _ _ (e_mem_generated i), fun l => by
    obtain ⟨σ, w⟩ := exists_weight_coord_ne_zero a j l
    obtain ⟨ρ, e⟩ := exists_weight_sub_coord a j σ l
    replace e : ∀ i, ((p.P j).μ ρ i : ℂ) = (p.P j).μ σ i - p.A j i l * (p.P j).μ σ l := fun i => by
      rw [e, Pi.sub_apply, mulVec, dotProduct_single, Int.cast_sub, Int.cast_mul]
    have y : ∀ (σ : IsIntegralAutomorph) v (m : ℤ), B D.L (permutationTags D.y₀) (S σ v) = (I * m) • S σ v → B D.L (S σ.symm (-I • permutationTags D.y₀)) v = (m : ℂ) • v :=
      fun σ v m u => by
        rw [← galoisMap_symm_galoisMap σ v, ← galoisMap_bracket, map_smul, LinearMap.smul_apply, u, smul_smul, galoisMap_smul, neg_mul, ← mul_assoc, I_mul_I]; simp
    have ye := fun σ i => y σ _ _ (third_joint_of_generation_and_bounds (p.P j) σ i)
    have hY := fun σ i => y σ _ (-(p.P j).μ σ i) ((hDf2 (p.P j) p.cm σ i).trans (by simp))
    have k : ∀ v ∈ W (p.P j), B D.L (S σ.symm (-I • permutationTags D.y₀) - S ρ.symm (-I • permutationTags D.y₀) - ((p.P j).μ σ l : ℂ) • coroot2 (p.P j) l) v = 0 :=
      mem_transporter_iff.1 (mem_transporter_of_generators bracket_mem_bot fun i => by
        simp only [mem_bot, map_sub, map_smul (B D.L), LinearMap.sub_apply, LinearMap.smul_apply, ye, hY, t.he, t.basisThreePointLimit, smul_smul, ← sub_smul,
          Int.cast_neg, e]
        exact ⟨smul_eq_zero_of_left (by ring) _, smul_eq_zero_of_left (by ring) _⟩)
    have z : ∀ σ : IsIntegralAutomorph, B D.L (S σ (-I • permutationTags D.y₀)) (S τ.symm x) = 0 := fun σ => by
      rw [bracket_conj_eq, galoisMap_galoisMap, galoisMap_smul, map_smul, LinearMap.smul_apply, h, smul_zero, map_zero]
    have hK := k _ (bracket_mem_component p j (S τ.symm x) _ (e_mem_generated i))
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, map_log_jacobian_det (S _ (-I • permutationTags D.y₀)), z, ye, map_zero, LinearMap.zero_apply,
      zero_add, ← sub_smul, sub_eq_zero, e] at hK
    rw [sub_sub_cancel, mul_comm, mul_smul] at hK
    rw [single_one_vecMul]
    exact smul_right_injective _ (Int.cast_ne_zero.2 w : ((p.P j).μ σ l : ℂ) ≠ 0) hK.symm⟩
  exact ⟨τ c, by rw [← galoisMap_smul, e, galoisMap_bracket, galoisMap_galoisMap_symm]⟩
omit a
variable {𝔱 : RationalSubspace D.n} {l : ℕ} {H : Transfer4.WeightedLieData D.n l} {P : SquareMatrix D.n ℂ} (m : termModel D 𝔱 H P) {o : Fin D.n}
include m
theorem termModel.one_le_I_two (z) : P *ᵥ P⁻¹ *ᵥ z = z := by rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det P).1 m.un), one_mulVec]
theorem termModel.ij {x y} (h : P *ᵥ x = P *ᵥ y) : x = y := mulVec_injective_iff_isUnit.2 m.un h
theorem termModel.realization (x y) : P *ᵥ B H.L x y = B D.L (P *ᵥ x) (P *ᵥ y) := by rw [bracket_apply, bracket_apply, mulVec_mulVec, m.hm, ← mulVec_mulVec]
theorem termModel.mulVec_ne_zero (i) : P *ᵥ basisVec3 i ≠ 0 := fun u => basis_vec_ne_zero (m.ij (u.trans (mulVec_zero P).symm))
theorem termModel.conj_root_vector_eq_smul (hWeightNe2 : H.wt o ≠ 0) (σ) : ∃ i, ∃ c : ℂ, c ≠ 0 ∧ S σ (P *ᵥ basisVec3 o) = c • P *ᵥ basisVec3 i := by
  have u : P *ᵥ (P⁻¹ * P.map σ) *ᵥ basisVec3 o = S σ (P *ᵥ basisVec3 o) := by
    rw [← mulVec_mulVec, m.one_le_I_two, galoisMap_mulVec, show S σ (basisVec3 o) = basisVec3 o from funext fun i => show σ (basisVec3 o i) = _ by simp [Pi.single_apply, apply_ite σ]]
  obtain ⟨i, v⟩ : ∃ i, (P⁻¹ * P.map σ) i o ≠ 0 := by
    by_contra! z
    rw [mulVec_single_one, show col _ o = 0 from funext z, mulVec_zero] at u
    exact galoisMap_ne_zero (m.mulVec_ne_zero o) u.symm
  exact ⟨i, _, v, by rw [← u, (m.sj σ).mapVector v ((m.sj σ).weight_ne_zero_of_entry v hWeightNe2), mulVec_smul]⟩
include a
theorem mulVec_mem_trace_of_mem_cartan {h} (u : h ∈ zeroWeightSpace H) : P *ᵥ h ∈ T p := mem_trace_space_of_orth_conj a fun σ => by
  have : S σ (permutationTags D.y₀) ∈ degreeBlock 𝔱 := degreeBlock_le_iff2 (V := (degreeBlock 𝔱).comap (S σ)).2 (fun v w => show S σ (LT.A.ratVecToComplex v) ∈ degreeBlock 𝔱 by
    rw [show S σ (LT.A.ratVecToComplex v) = LT.A.ratVecToComplex v from funext fun i => map_ratCast σ _]; exact cast_mem_complexSpan_iff.2 w) (ofReal_mem_rationalSpan_iff.2 m.hundred_le_lam.1.2.2)
  rw [← m.one_le_I_two (S σ _)] at this ⊢
  rw [← m.realization, cartan_bracket_eq_zero m.σ ((m.isActiveSlot _).1 this) u, mulVec_zero]
theorem inv_mulVec_mem_cartan {t} (u : t ∈ T p) : P⁻¹ *ᵥ t ∈ zeroWeightSpace H :=
  mem_cartan_of_centralizes2 m.σ fun h v => m.ij (by rw [m.realization, m.one_le_I_two, bracket_eq_zero_of_mem_torus (mulVec_mem_trace_of_mem_cartan a m v) u, mulVec_zero])
theorem bracket_conj_weight_vector (τ : IsIntegralAutomorph) {h} (u : h ∈ zeroWeightSpace H) : ∃ c : _ → ℂ, ∀ w x, normProduct.RealRootApproximation.IsWeightVector (p.P j) w x →
    B D.L (P *ᵥ h) (S τ x) = τ (∑ k, w k * c k) • S τ x :=
  (torus_acts_by_weights (torus_galois_stable p τ.symm _ (mulVec_mem_trace_of_mem_cartan a m u)) j).imp fun c e w x v => by rw [bracket_conj_eq, e w x v, galoisMap_smul]
theorem root_vector_eq_conj_weight_vec (hWeightNe2 : H.wt o ≠ 0) : ∃ j τ w x, w ≠ 0 ∧ normProduct.RealRootApproximation.IsWeightVector (p.P j) w x ∧ P *ᵥ basisVec3 o = S τ x := by
  by_contra! z
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (Vec2 D.n ℂ), ∀ y, y ∈ V ↔ (P⁻¹ *ᵥ y) o = 0 :=
    ⟨LinearMap.ker ((LinearMap.proj o).comp P⁻¹.mulVecLin), fun _ => Iff.rfl⟩
  have := (hV _).1 (all p (fun j τ y u => span_le (p := comap (S τ) V).2 (by
    rintro y (⟨i, rfl⟩ | ⟨-, w, w0, -, v⟩)
    · exact (hV _).2 (inv_mulVec_mem_cartan a m (torus_galois_stable p τ _ (coroot_mem_torus p j i)) o hWeightNe2)
    refine (hV (S τ y)).2 (by_contra fun d => ?_)
    obtain ⟨c, e⟩ := mem_span_singleton.1 (basis_mem_of_invariant_submodule m.σ (W := ℂ ∙ P⁻¹ *ᵥ S τ y) (fun h u _ s => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 s
      obtain ⟨b, e⟩ := bracket_conj_weight_vector a j m τ u
      exact mem_span_singleton.2 ⟨c * τ (∑ k, w k * b k), m.ij (by
        rw [m.realization, mulVec_smul, mulVec_smul, m.one_le_I_two, map_smul, e w _ v, smul_smul])⟩) (mem_span_singleton_self _) d hWeightNe2)
    exact z j τ w (τ.symm c • y) w0 ⟨smul_mem _ _ v.1, fun i => by rw [map_smul, v.2, smul_comm]⟩ (by
      rw [← e, mulVec_smul, m.one_le_I_two, galoisMap_smul, τ.apply_symm_apply])) ((exists_finite_fiber_values D.mem (bracket_mem_component p j)).choose_spec.span u)) (P *ᵥ basisVec3 o))
  rw [m.ij (m.one_le_I_two _)] at this
  simp at this
theorem weight_add_eq_zero {τ w x y i} {c : ℂ} (hShiftX2 : normProduct.RealRootApproximation.IsWeightVector (p.P j) w x) (hShiftNegY : normProduct.RealRootApproximation.IsWeightVector (p.P j) (-w) y) (e : P *ᵥ basisVec3 o = S τ x) (v : c ≠ 0)
    (u : S τ y = c • P *ᵥ basisVec3 i) : H.wt o + H.wt i = 0 := funext fun r => Int.cast_injective (α := ℂ) (by
  obtain ⟨h, h1, h2⟩ := exists_coweight_vector m.σ (Pi.single r 1)
  obtain ⟨c, b⟩ := bracket_conj_weight_vector a j m τ h1
  have hScaledLe := b _ _ hShiftX2
  have hTagCapacity := b _ _ hShiftNegY
  rw [← e, ← m.realization, bracket_cartan_basis h1, mulVec_smul, h2] at hScaledLe
  rw [u, map_smul, ← m.realization, bracket_cartan_basis h1, mulVec_smul, h2, smul_comm] at hTagCapacity
  replace hScaledLe := smul_left_injective ℂ (m.mulVec_ne_zero o) hScaledLe
  replace hTagCapacity := smul_left_injective ℂ (smul_ne_zero v (m.mulVec_ne_zero i)) hTagCapacity
  simp only [dotProduct_single, mul_one, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, map_neg] at hScaledLe hTagCapacity
  rw [Pi.add_apply, Int.cast_add, hScaledLe, hTagCapacity, add_neg_cancel, Pi.zero_apply, Int.cast_zero])
omit a m

theorem selectionMatrix : ChartStatements := fun D 𝔱 l H P ⟨E, p, a⟩ m o hWeightNe2 => by
  obtain ⟨j, τ, w, x, w0, hShiftX2, e⟩ := root_vector_eq_conj_weight_vec a m hWeightNe2
  have x0 : x ≠ 0 := fun u => m.mulVec_ne_zero o (by rw [e, u, map_zero])
  obtain ⟨ρ, d⟩ := exists_weight_dot_ne_zero a j w0
  refine ⟨⟨τ.symm.trans ρ, ?_⟩, (W (p.P j)).comap (S τ.symm), fun y z u => ?_, ?_, fun σ => ?_⟩
  · rw [e, ← galoisMap_galoisMap, galoisMap_symm_galoisMap, hShiftX2.third_joint_of_generation_and_bounds p.cm]
    exact smul_ne_zero (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 d)) (galoisMap_ne_zero x0)
  · rw [mem_comap, galoisMap_bracket]
    exact bracket_mem_component p j _ _ u
  · rw [mem_comap, e, galoisMap_symm_galoisMap]
    exact hShiftX2.1
  obtain ⟨χ, s⟩ : ∃ χ, S σ (P *ᵥ basisVec3 o) = S τ (S χ x) := ⟨(τ.trans σ).trans τ.symm, by rw [e, ← galoisMap_galoisMap τ.symm, galoisMap_galoisMap_symm, galoisMap_galoisMap]⟩
  by_cases q : Place2 E χ (.refl ℂ)
  swap
  · refine .inr fun z u => ?_
    have := (degree_blockSum_ge (p.P j)).stabilizer_proj_eq_of_cond_indep (p.bounded_equiv_of_indep_specialization j).1 q hShiftX2.1 (mem_comap.1 u)
    rw [s, ← galoisMap_galoisMap_symm τ z, ← galoisMap_bracket]
    exact (congrArg (S τ) this).trans (map_zero _)
  refine .inl ((conj_preserves_or_negates_weight (P := p.P j) p.cm q).elim (fun k => ?_) fun k => ?_)
  · obtain ⟨c, u⟩ := (exists_finite_fiber_values D.mem (bracket_mem_component p j)).choose_spec.line w x _ w0 hShiftX2 x0 (k w x hShiftX2)
    exact ⟨o, τ c, .inl rfl, by rw [s, ← u, galoisMap_smul, e]⟩
  obtain ⟨i, c, v, u⟩ := m.conj_root_vector_eq_smul hWeightNe2 σ
  exact ⟨i, c, .inr (weight_add_eq_zero a j m hShiftX2 (k w x hShiftX2) e v (s.symm.trans u)), u⟩

end PureShimura2.FrobeniusChartsAndTransfer.coordDiff
