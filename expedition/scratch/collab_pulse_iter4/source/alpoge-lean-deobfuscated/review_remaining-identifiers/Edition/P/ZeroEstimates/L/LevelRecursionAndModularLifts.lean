/- Reading edition
Proves nondegeneracy and exact integer lift identities for two level constructions,
identifies their dependence on tail coordinates and bounds recursion failure probabilities
by 1/u.
-/

module
public import P.ZeroEstimates.L.LevelDataAndModularRecursions
public import P.ZeroEstimates.M.MixedRadixModularEquivalence
public import P.ZeroEstimates.L.LevelRecursionsAndDigitIndependence

@[expose] public section

open scoped BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

namespace LevelData
variable (L : LevelData)

theorem abs_q0_mul_small_succ_le {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) (ω : SampleDomain) :
    |(((L.q₀ : ℤ) * L.small (L.scaledTop c) (k + 1) ω : ℤ) : ℝ)| ≤ (L.stepModulus k : ℝ) / L.u := by
  have hu : (0 : ℝ) < L.u := by simp only [u]; exact_mod_cast pow_pos L.q₀.2.pos _
  obtain ⟨B, hB, hBSpec⟩ : ∃ B : ℕ, (L.q₀ : ℕ) * B * L.u ≤ L.stepModulus k ∧
      0 ≤ L.small (L.scaledTop c) (k + 1) ω ∧ L.small (L.scaledTop c) (k + 1) ω < B := by
    rcases Nat.lt_or_ge (k + 1) L.n with h | h
    · refine ⟨L.stepModulus (k + 1), ?_, L.small_bounds _ h ω⟩
      simp only [stepModulus, u]
      obtain ⟨t, hNextExponentEq, hExponentEqSucc⟩ : ∃ t, L.n - (k + 1) - 1 = t ∧ L.n - k - 1 = t + 1 := ⟨_, rfl, by omega⟩
      rw [hNextExponentEq, hExponentEqSucc]
      calc (L.q₀ : ℕ) * (L.q₀ : ℕ) ^ (L.b + 2 * L.b * t + L.b₀) * (L.q₀ : ℕ) ^ L.b =
            (L.q₀ : ℕ) ^ (1 + (L.b + 2 * L.b * t + L.b₀) + L.b) := by ring
        _ ≤ (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (t + 1) + L.b₀) :=
          Nat.pow_le_pow_right L.q₀.2.pos (by have := L.hOneLeB10; nlinarith)
    · have hUpper13 : k + 1 = L.n := by omega
      refine ⟨(L.q₀ : ℕ) ^ L.b₁, ?_,    ?_⟩
      · simp only [stepModulus, u]
        have h0 : L.n - k - 1 = 0 :=    by omega
        rw [h0]
        calc (L.q₀ : ℕ) * (L.q₀ : ℕ)    ^ L.b₁ * (L.q₀ : ℕ) ^ L.b = (L.q₀ : ℕ) ^ (1 + L.b₁ + L.b) := by ring
          _ ≤ (L.q₀ : ℕ) ^ (L.b + 2     * L.b * 0 + L.b₀) :=
            Nat.pow_le_pow_right L.q₀.2.pos (by have := L.hb0Large; have := L.hOneLeB10; nlinarith)
      · rw [hUpper13, L.small_top_eq_top2]
        exact_mod_cast L.scaled_top_bounds hc     ω
  obtain ⟨hy0, hYBound⟩ := hBSpec
  have hB' : ((L.q₀ : ℕ) : ℝ) * B ≤ (L.stepModulus k : ℝ) / L.u := by
    rw [le_div_iff₀ hu]; exact_mod_cast hB
  have hnn : (0 : ℝ) ≤ (((L.q₀ : ℤ) * L.small (L.scaledTop c) (k + 1) ω : ℤ) : ℝ) := by
    exact_mod_cast mul_nonneg (by positivity) hy0
  rw [abs_of_nonneg hnn]
  calc (((L.q₀ : ℤ) * L.small (L.scaledTop c) (k + 1) ω : ℤ) : ℝ) =
        ((L.q₀ : ℕ) : ℝ) * (L.small (L.scaledTop c) (k + 1) ω : ℝ) := by push_cast; ring
    _ ≤ ((L.q₀ : ℕ) : ℝ) * B := by gcongr; exact_mod_cast hYBound.le
    _ ≤ _ := hB'

theorem level_nondegenerate_by_remaining_depth : ∀ d k, L.n - k = d → k ≤ L.n → Uniform2 (project2 (L.M k) (L.largeRecursionAtLevel k)) := by
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = L.n := by omega
    subst hk'
    have hM : (L.q₀ : ℕ) ^ L.b₀ = L.M L.n := by simp [M]
    have h := Locality.nondegenerate_comp_equiv L.nondegenerate_z (ZMod.ringEquivCongr hM).toEquiv
    convert h using 1
    funext ω
    rw [L.large_at_top]
    apply ZMod.val_injective
    simp only [project2, lift2, Int.cast_natCast, RingEquiv.coe_toEquiv, ZMod.ringEquivCongr_val]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    · exact (ZMod.ringEquivCongr_val hM (L.Z ω)).symm
    · rw [← hM]; exact ZMod.val_lt _
  | succ d ih =>
    intro k hd hk
    have hUpper13 : k < L.n := by omega
    have hY := ih (k + 1) (by omega) (by omega)
    have hMk := L.modulus_eq_step_mul_succ_of_lt2 hUpper13
    have hShiftIndep := Indep.shearMatrix hY (L.indep_digit_reduced_large_succ hUpper13).symm
      (fun x => Equiv.addRight (((x.val / L.s : ℕ) : ZMod (L.M (k + 1)))))
    have hA : Uniform2 (fun ω => (((L.X k ω).val : ℕ) : ZMod L.s)) := by
      have h := Uniform2.comp (L.nondegenerate_coord6 hUpper13) (f := ⇑(ZMod.castHom (L.s_dvd_small_modulus k) (ZMod L.s)).toAddMonoidHom)
        (uniform_fibers_surjective_add_hom _ (ZMod.ringHom_surjective (ZMod.castHom (L.s_dvd_small_modulus k) (ZMod L.s))))
      convert h using 1
      funext ω
      exact (ZMod.cast_eq_val (L.X k ω)).symm
    have hResidueIndep := hShiftIndep.2.symm.mono
      (Locality.determined_comp (L.X k) fun x => ((x.val : ℕ) : ZMod L.s)) (Locality.factors_through_self _)
    have hP := nondegenerate_pair_iff.2 ⟨hA, hShiftIndep.1, hResidueIndep⟩
    have hR := Locality.nondegenerate_comp_equiv (Locality.nondegenerate_comp_equiv hP (mixedRadixEquiv L.s (L.M (k + 1))))
      (ZMod.ringEquivCongr hMk).symm.toEquiv
    convert hR using 1
    funext ω
    apply (ZMod.ringEquivCongr hMk).injective
    simp only [RingEquiv.coe_toEquiv, RingEquiv.apply_symm_apply, mixedRadixEquiv_apply]
    obtain ⟨B, hB⟩ : ∃ B : ℕ, L.largeRecursionAtLevel (k + 1) ω = B :=
      ⟨_, (Int.toNat_of_nonneg (L.large_bounds (by omega) ω).1).symm⟩
    have e1 : ((L.largeRecursionAtLevel k ω : ℤ) : ZMod (L.M k)) =
        ((((L.X k ω).val + L.s * B : ℕ) : ℤ) : ZMod (L.M k)) := by
      rw [L.large_step hUpper13 ω, hB]
      simp [lift2, ZMod.natCast_zmod_val]
    have hAv : ((((L.X k ω).val : ℕ) : ZMod L.s)).val = (L.X k ω).val % L.s := ZMod.val_natCast L.s _
    have hAddRightEq : (Equiv.addRight (((L.X k ω).val / L.s : ℕ) : ZMod (L.M (k + 1)))
        (project2 (L.M (k + 1)) (L.largeRecursionAtLevel (k + 1)) ω)).val = (B + (L.X k ω).val / L.s) % L.M (k + 1) := by
      simp only [Equiv.coe_addRight, project2, hB, Int.cast_natCast, ← Nat.cast_add, ZMod.val_natCast]
    rw [hAv, hAddRightEq]
    erw [RingEquiv.apply_symm_apply]
    simp only [project2]
    rw [e1, map_intCast, Int.cast_natCast, cast_mixed_radix_carry]

theorem reduce_level_nondegenerate {k : ℕ} (hk : k ≤ L.n) : Uniform2 (project2 (L.M k) (L.largeRecursionAtLevel k)) := by
  exact L.level_nondegenerate_by_remaining_depth _ k rfl hk

theorem integerLift_reduce_level {k : ℕ} (hk : k ≤ L.n) : lift2 (project2 (L.M k) (L.largeRecursionAtLevel k)) = L.largeRecursionAtLevel k := by
  funext ω
  obtain ⟨h0, h1⟩ := L.large_bounds hk ω
  simp only [lift2, project2]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem level_determined_by_tail_and_z {k : ℕ} (hk : k ≤ L.n) :
    determinedBy (L.largeRecursionAtLevel k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.Z ω)) := by
  exact L.large_determined_by_tail_and_z hk

theorem level_recursion_failure_le {k : ℕ} (hk : k < L.n) :
    prob (fun ω => L.largeRecursionAtLevel k ω ≠ lift2 (L.X k) ω + (L.s : ℤ) * L.largeRecursionAtLevel (k + 1) ω) ≤ 1 / (L.u : ℝ) := by
  obtain hY := L.reduce_level_nondegenerate (k := k + 1) (by omega)
  have hV : Indep (project2 (L.M (k + 1)) (L.largeRecursionAtLevel (k + 1))) (fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) :=
    (L.indep_digit_reduced_large_succ hk).symm.mono (Locality.factors_through_self _)
      (Locality.determined_comp (L.X k) fun x => ((x.val / L.s : ℕ) : ℤ))
  have hu : (0 : ℝ) < L.u := by simp only [u]; exact_mod_cast pow_pos L.q₀.2.pos _
  have hNextModulusPos : (0 : ℝ) < (L.M (k + 1) : ℕ) := by simp only [M]; exact_mod_cast pow_pos L.q₀.2.pos _
  have hAbsQuotientLe : ∀ ω, |((((L.X k ω).val / L.s : ℕ) : ℤ) : ℝ)| ≤ (L.M (k + 1) : ℝ) / L.u := by
    intro ω
    rw [Int.cast_natCast, abs_of_nonneg (by positivity), le_div_iff₀ hu]
    have hx : (L.X k ω).val < L.u * L.M (k + 1) := by rw [← L.small_modulus_eq_u_mul_M_succ k]; exact ZMod.val_lt (L.X k ω)
    have hs : L.s = L.u * L.u := by simp only [s, u]; ring
    have hu' : 0 < L.u := by simp only [u]; exact pow_pos L.q₀.2.pos _
    have : (L.X k ω).val / L.s * L.u ≤ L.M (k + 1) := by
      have h1 : (L.X k ω).val / L.s < L.M (k + 1) / L.u + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by rw [hs]; positivity)]
        calc (L.X k ω).val < L.u * L.M (k + 1) := hx
          _ ≤ (L.M (k + 1) / L.u + 1) * L.s := by
            rw [hs]
            have := Nat.lt_div_mul_add (a := L.M (k + 1)) hu'
            nlinarith
      have hdvd : L.u ∣ L.M (k + 1) := by
        simp only [u, M]
        exact Nat.pow_dvd_pow _ (le_trans (le_trans (Nat.le_add_left _ _) L.hb0Large) (Nat.le_add_left _ _))
      have h2 : (L.X k ω).val / L.s ≤ L.M (k + 1) / L.u := by omega
      calc (L.X k ω).val / L.s * L.u ≤ L.M (k + 1) / L.u * L.u := Nat.mul_le_mul_right _ h2
        _ = L.M (k + 1) := Nat.div_mul_cancel hdvd
    exact_mod_cast this
  have h := shift_wraparound_prob_le hY hV hAbsQuotientLe
  rw [show ((L.M (k + 1) : ℝ) / L.u) / ((L.M (k + 1) : ℕ) : ℝ) = 1 / L.u by rw [div_right_comm, div_self hNextModulusPos.ne']] at h
  refine (Locality.prob_congr fun ω => ?_).trans_le h
  obtain ⟨B, hB⟩ : ∃ B : ℕ, L.largeRecursionAtLevel (k + 1) ω = B :=
    ⟨_, (Int.toNat_of_nonneg (L.large_bounds (by omega) ω).1).symm⟩
  have hBLtNextModulus : B < L.M (k + 1) := by have := (L.large_bounds (k := k + 1) (by omega) ω).2; omega
  have hs0 : 0 < L.s := by simp only [s]; exact pow_pos L.q₀.2.pos _
  have hM1 : 0 < L.M (k + 1) := by simp only [M]; exact pow_pos L.q₀.2.pos _
  have e1 : L.largeRecursionAtLevel k ω = ((((L.X k ω).val + L.s * B) % L.M k : ℕ) : ℤ) := by
    rw [L.large_step hk ω, hB]
    have : lift2 (L.X k) ω + (L.s : ℤ) * (B : ℤ) = (((L.X k ω).val + L.s * B : ℕ) : ℤ) := by
      simp only [lift2]; push_cast; ring
    rw [this, Int.cast_natCast, ZMod.val_natCast]
  have e2 : lift2 (shift2 (project2 (L.M (k + 1)) (L.largeRecursionAtLevel (k + 1))) fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) ω =
      (((B + (L.X k ω).val / L.s) % L.M (k + 1) : ℕ) : ℤ) := by
    simp only [lift2, shift2, project2, hB, Int.cast_natCast]
    rw [← Nat.cast_add, ZMod.val_natCast]
  have hValueEqB : lift2 (project2 (L.M (k + 1)) (L.largeRecursionAtLevel (k + 1))) ω = B := by
    rw [L.integerLift_reduce_level (by omega)]; exact hB
  have hl : L.largeRecursionAtLevel k ω ≠ lift2 (L.X k) ω + (L.s : ℤ) * L.largeRecursionAtLevel (k + 1) ω ↔
      L.M k ≤ (L.X k ω).val + L.s * B := by
    rw [e1, hB]
    have h' : lift2 (L.X k) ω + (L.s : ℤ) * (B : ℤ) = (((L.X k ω).val + L.s * B : ℕ) : ℤ) := by
      simp only [lift2]; push_cast; ring
    rw [h', ne_eq, Nat.cast_inj, ← ne_eq]
    exact mod_ne_self_iff_le _ _ (by rw [L.modulus_eq_step_mul_succ_of_lt2 hk]; exact Nat.mul_pos hs0 hM1)
  have hr : lift2 (shift2 (project2 (L.M (k + 1)) (L.largeRecursionAtLevel (k + 1))) fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) ω ≠
      lift2 (project2 (L.M (k + 1)) (L.largeRecursionAtLevel (k + 1))) ω + (((L.X k ω).val / L.s : ℕ) : ℤ) ↔
      L.M (k + 1) ≤ B + (L.X k ω).val / L.s := by
    rw [e2, hValueEqB]
    have h' : (B : ℤ) + (((L.X k ω).val / L.s : ℕ) : ℤ) = ((B + (L.X k ω).val / L.s : ℕ) : ℤ) := by
      push_cast; ring
    rw [h', ne_eq, Nat.cast_inj, ← ne_eq]
    exact mod_ne_self_iff_le _ _ hM1
  refine hl.trans (Iff.trans ?_ hr.symm)
  rw [L.modulus_eq_step_mul_succ_of_lt2 hk]
  exact mixed_radix_overflow_iff _ _ _ _ hs0

theorem reduce_small_nondegenerate {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    Uniform2 (project2 (L.stepModulus k) (L.small (L.scaledTop c) k)) := by
  have h := (Indep.shearMatrix (L.nondegenerate_coord6 hk) (L.indep_digit_small_succ c hk)
    fun y : ℤ => Equiv.addRight ((((L.q₀ : ℤ) * y : ℤ)) : ZMod (L.stepModulus k))).1
  convert h using 1
  funext ω
  simp only [project2, Equiv.coe_addRight]
  rw [L.small_eq_val_add_step_mul_succ _ hk ω]
  simp [lift2, ZMod.natCast_zmod_val]

theorem integerLift_reduce_small {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    lift2 (project2 (L.stepModulus k) (L.small (L.scaledTop c) k)) = L.small (L.scaledTop c) k := by
  funext ω
  obtain ⟨h0, h1⟩ := L.small_bounds (L.scaledTop c) hk ω
  simp only [lift2, project2]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem small_determined_by_tail_and_r2 (c : ℤ) {k : ℕ} (hk : k ≤ L.n) :
    determinedBy (L.small (L.scaledTop c) k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.R ω)) := by
  exact L.small_determined_by_tail_and_r c hk

theorem small_recursion_failure_le {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    prob (fun ω => L.small (L.scaledTop c) k ω ≠ lift2 (L.X k) ω + (L.q₀ : ℤ) * L.small (L.scaledTop c) (k + 1) ω) ≤
      1 / (L.u : ℝ) := by
  have hind := (L.indep_digit_small_succ c hk).mono (Locality.factors_through_self _)
    (Locality.determined_comp (L.small (L.scaledTop c) (k + 1)) fun y : ℤ => (L.q₀ : ℤ) * y)
  have h := shift_wraparound_prob_le (L.nondegenerate_coord6 hk) hind (L.abs_q0_mul_small_succ_le hc hk)
  have hN : ((L.stepModulus k : ℝ) / L.u) / (L.stepModulus k : ℕ) = 1 / L.u := by
    have : (0 : ℝ) < (L.stepModulus k : ℕ) := by simp only [stepModulus]; exact_mod_cast pow_pos L.q₀.2.pos _
    field_simp
  rw [hN] at h
  have e : ∀ ω, L.small (L.scaledTop c) k ω =
      lift2 (shift2 (L.X k) fun ω => (L.q₀ : ℤ) * L.small (L.scaledTop c) (k + 1) ω) ω := by
    intro ω
    rw [L.small_eq_val_add_step_mul_succ _ hk ω]
    simp [lift2, shift2, ZMod.natCast_zmod_val]
  simp only [e]
  exact h

end LevelData
end ZeroEstimates
