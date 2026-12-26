/- Reading edition
Expresses eligible theta translates as linear combinations of an invariant homogeneous
system and establishes existence of a compatible model for the period representation.
-/

import P.Periods.T.ThetaCoversAndHeightBoundedValues
import P.Periods.T.ThetaJetTranslationAndNonvanishing
import P.Periods.L.LevelTwoThetaDifferentialCriterion

namespace PeriodLatticeRealization

open Transcendence.K Matrix

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : ThetaCoverData g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem ThetaCoverData.IsAdapted5.exists_theta_translate_coefficients [Fintype ι] (h : X.IsAdapted5 ψ) {t : V (Fin g)}
    (ht : IsDualLatticeVector X.map.ker ((16 : ℝ) • t)) : ∃ c : ι → ℂ, ∀ y, translateWitt 1 t (thetaChar X.Ω) y = c ⬝ᵥ fun i => ψ i y := by
  have k₀ : 16 * k ≠ 0 := mul_ne_zero (by decide) X.ne_zero
  obtain ⟨l, hl⟩ := exists_int_pair_of_integral_symp (x := ((16 * k : ℕ) : ℝ) • t) fun l => by
    obtain ⟨n, hn⟩ := ht _ (X.exponent l)
    rw [← Nat.cast_smul_eq_nsmul ℝ, PiIExponential.sym_smul_left, PiIExponential.sym_smul_right] at hn
    exact ⟨-n, by rw [PiIExponential.sym_smul_right, PiIExponential.sym_antisymm]; push_cast; linarith⟩
  obtain ⟨b, l', e⟩ := (reduces_to_zero_iff.2 ⟨l, (eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 k₀)).2 hl⟩).exists_point_of_nested_bound k₀
  obtain rfl : t = point2 b + localShiftPoint l' := by simpa [scaledShiftPoint, sub_eq_iff_eq_add'] using e
  have hb : IsDualLatticeVector X.map.ker ((16 : ℝ) • point2 b) := fun y hy => by
    obtain ⟨n, hn⟩ := ht y hy
    obtain ⟨m, rfl⟩ := X.integral y hy
    rw [PiIExponential.sym_smul_left, PiIExponential.sym_add_left, PiIExponential.sym_latticePoint] at hn
    generalize l'.1 ⬝ᵥ m.2 - l'.2 ⬝ᵥ m.1 = z at hn
    exact ⟨n - 16 * z, by rw [PiIExponential.sym_smul_left]; push_cast; linarith⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h.hSpan35 b)
  have e' := translate_translate2 1 (point2 b) (localShiftPoint l') (thetaChar X.Ω)
  rw [X.siegelProof.translate_lattice_thetaChar, PiIExponential.translate_smul, ← inv_smul_eq_iff₀ (PiIExponential.ex_ne_zero _), smul_smul] at e'
  rw [ThetaCoverData.val_translate, ite_eq_left hb] at hc
  exact ⟨(_ : ℂ) • c, fun y => by rw [← e', ← hc, smul_dotProduct, Pi.smul_apply, Finset.sum_apply]; rfl⟩

theorem ThetaCoverData.IsAdapted5.exists_importedModel [Fintype ι] (h : X.IsAdapted5 ψ) : ∃ f Λ, X.ProjectiveEmbedding ψ f Λ := by
  obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
  choose φ hφ val using fun i => (h.isTheta i).1
  have e (a : V (Fin g)) : (16 : ℝ) • a = 16 • a := by rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
  let f (z : Fin g → ℂ) (i : ι) := φ i (16 • z)
  let E (a : V (Fin g)) := ex ((1 : ℝ) * (hcLe2 (16 • a).1 ⬝ᵥ remaining_condition X.Ω (16 • a)))
  have value (a) : (fun i => ψ i (16 • a)) = E a • f (P a) := funext fun i =>
    (val i _).trans (congrArg (E a * φ i ·) (by rw [← hP, map_nsmul]))
  have value' (a) : f (P a) = (E a)⁻¹ • fun i => ψ i (16 • a) := by rw [value, inv_smul_smul₀ (PiIExponential.ex_ne_zero _)]
  have diff : Differentiable ℂ f := differentiable_pi.2 fun i => (hφ i).comp (differentiable_id.const_smul 16)
  choose L hL using fun b : LayeredIndex (Fin g) 2 => h.exists_theta_translate_coefficients (sixteen_smul_half_point_mem_dual (Λ := X.map.ker) X.integral b)
  have two (z) : thetaLevel 2 X.Ω ((8 : ℂ) • z) = (of L).mulVecLin.toContinuousLinearMap (f z) := by
    obtain ⟨a, rfl⟩ := P.surjective z
    have h₁ := X.siegelProof.shifted_eq_exp_smul 2 ((8 : ℝ) • a)
    have h₂ : ex ((2 : ℕ) ^ 2 * (hcLe2 ((8 : ℝ) • a).1 ⬝ᵥ remaining_condition X.Ω ((8 : ℝ) • a))) = E a := by
      simp only [E, ← e, Prod.smul_fst, complexify_smul, periodMap_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      congr 1
      push_cast
      ring
    rw [h₂, periodMap_smul, ← inv_smul_eq_iff₀ (PiIExponential.ex_ne_zero _), Complex.ofReal_ofNat] at h₁
    rw [value', ContinuousLinearMap.map_smul, hP, ← h₁]
    refine congrArg _ (funext fun b => ?_)
    rw [Transcendence.K.scaledTranslatedThetaChar, hL, smul_smul, ← e]
    norm_num [mulVec, dotProduct]
  have mem (a) : P a ∈ X.map.ker.map (P : _ →+ _) ↔ X.map a = 0 := AddSubgroup.mem_map_iff_mem P.injective
  refine ⟨f, X.map.ker.map (P : _ →+ _), ⟨diff, fun z o => ?_, fun z t c o => ?_, fun z w => ?_,
    P '' Metric.closedBall 0 k, (isCompact_closedBall _ _).image P.continuous, fun z => ?_⟩, hP ▸ mem,
    fun a => ⟨_, inv_ne_zero (PiIExponential.ex_ne_zero _), hP ▸ value' a⟩⟩
  · exact (theta_level_two_lattice_property X.siegelProof).ne_zero _ ((two z).trans (by rw [o, map_zero]))
  · have h₁ := (((theta_level_two_lattice_property X.siegelProof).differentiable _).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul (8 : ℂ))).unique
        (((of L).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp z (diff z).hasFDerivAt).congr_of_eventuallyEq
          (.of_forall two))
    have h₂ := DFunLike.congr_fun h₁ t
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, o, map_smul, ← two] at h₂
    simpa using (theta_level_two_lattice_property X.siegelProof).hNondegenerate16 _ _ _ h₂
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [← map_sub, mem]
    refine ⟨fun ⟨c, hc⟩ => sub_mem_lattice_of_theta_proportional (Λ := X.map.ker) (c := E a * c * (E a')⁻¹) X.siegelProof X.integral
      fun t ht => ?_, fun o => ⟨(E a)⁻¹ * (ex ((1 : ℝ) * sym (16 • (a - a')) (16 • a')))⁻¹ * E a', ?_⟩⟩
    · obtain ⟨u, hu⟩ := h.exists_theta_translate_coefficients ht
      rw [hu, hu, e, e, value, hc, value', smul_smul, smul_smul, dotProduct_smul, smul_eq_mul]
    · rw [mul_smul, ← value, mul_smul, value']
      refine congrArg _ ((eq_inv_smul_iff₀ (PiIExponential.ex_ne_zero _)).2 (funext fun i => ?_))
      rw [← congrFun ((h.isTheta i).2 _ o) (16 • a'), translateWitt, ← smul_add, add_sub_cancel]
      rfl
  · obtain ⟨a, rfl⟩ := P.surjective z
    have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero X.ne_zero)
    refine ⟨P (a - k • localShiftPoint (fun i => ⌊a.1 i / k⌋, fun i => ⌊a.2 i / k⌋)), ⟨_, ?_, rfl⟩, ?_⟩
    · have hx (x : ℝ) : ‖x - k * ⌊x / k⌋‖ ≤ k := by
        rw [mul_comm, Real.norm_of_nonneg (Int.sub_floor_div_mul_nonneg x k₀)]
        exact (Int.sub_floor_div_mul_lt x k₀).le
      exact mem_closedBall_zero_iff.2 (max_le ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by simpa [localShiftPoint] using hx _)
        ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by simpa [localShiftPoint] using hx _))
    · rw [← map_sub, sub_sub_cancel, mem, X.exponent]

end PeriodLatticeRealization
