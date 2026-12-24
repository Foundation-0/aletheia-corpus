/- Reading edition
Uses commuting lattice translations and coefficient restrictions to show that nonzero
theta sections attain nonzero values on suitably divisible torsion grids.
-/

import P.Periods.T.ThetaConstantsAsLineBundleSections

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N M k m : ℕ} {F G G' : V ν → ℂ}

structure IsPeriodicThetaFunction (m : ℕ) (Ω : Matrix ν ν ℂ) (G : V ν → ℂ) : Prop where
  holomorphic : IsHolomorphicAtIdentity Ω 1 G
  period : ∀ l, translateWitt 1 ((m : ℝ) • localShiftPoint l) G = G
  local_shift_invariant : ∀ u, translateWitt 1 (localShiftPoint (u, 0)) G = G

theorem lattice_theta_translates_commute (l l' : (ν → ℤ) × (ν → ℤ)) (G : V ν → ℂ) :
    translateWitt 1 (localShiftPoint l) (translateWitt 1 (localShiftPoint l') G) = translateWitt 1 (localShiftPoint l') (translateWitt 1 (localShiftPoint l) G) := by
  rw [translate_translate2, translate_translate2, add_comm, sym_antisymm (localShiftPoint l), sym_latticePoint, ex_eq_of_sub_even (l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1)]
  push_cast
  ring

theorem IsPeriodicThetaFunction.snd_eq_zero_of_coeff_ne_zero [NeZero m] (hG : IsPeriodicThetaFunction m Ω G) (h : CellAssignment Ω) (hm : Even m) {b : LayeredIndex ν m}
    (hb : P b G ≠ 0) : b.2 = 0 := by
  obtain ⟨c, hc⟩ := projection_eq_smul_translate_theta h hm hG.holomorphic hG.period b
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hb
  funext i
  have e : translateWitt 1 (localShiftPoint (Pi.single i 1, 0)) (P b G) = P b G := by
    rw [P, translate_finset_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [S, translate_smul, translate_smul, lattice_theta_translates_commute, hG.local_shift_invariant]
  have e₁ := congrFun e w
  rw [hc] at hw e₁
  rw [translateWitt, Pi.smul_apply, translateTheta_add_lattice h, smul_eq_mul, Pi.smul_apply, smul_eq_mul] at e₁
  have e₂ : ex ((1 : ℝ) * sym (localShiftPoint (Pi.single i 1, 0)) w) * ex (-(sym (localShiftPoint (Pi.single i 1, 0)) w : ℝ)) = 1 := by
    rw [← ex_add, Complex.ofReal_one, one_mul, add_neg_cancel, ex_zero]
  obtain ⟨z, hz⟩ := exists_int_of_ex_two_mul (r := sym (point2 b) (localShiftPoint (Pi.single i 1, 0))) (mul_right_cancel₀ hw (by
    simp only [dotProduct_zero, zpow_zero, one_mul, Pi.smul_apply, smul_eq_mul] at e₁ ⊢
    linear_combination e₁ - ex ((2 * sym (point2 b) (localShiftPoint (Pi.single i 1, 0)) : ℝ) : ℂ) * c * translateWitt 1 (point2 b) (thetaChar Ω) w * e₂))
  rw [latticePoint_single_fst] at hz
  simp only [sym, dotProduct_zero, dotProduct_single, mul_one, zero_sub, point2] at hz
  have m₀ : (m : ℝ) ≠ 0 := NeZero.ne _
  have e₃ : ((b.2 i : ℕ) : ℝ) = m * -z := by
    field_simp at hz
    linear_combination -hz
  have e₄ : ((b.2 i : ℕ) : ℤ) = m * -z := by exact_mod_cast e₃
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e₄⟩) (b.2 i).2)

theorem IsPeriodicThetaFunction.eq_zero_of_vanish_on_torsion2 (hG : IsPeriodicThetaFunction m Ω G) (hG' : IsPeriodicThetaFunction m Ω G') (h : CellAssignment Ω) (hm : Even m)
    (m₀ : m ≠ 0) (G₀ : G ≠ 0) (hz : ∀ u v : ν → ℤ, G (fun i => u i / m, fun i => v i) = 0) : G' 0 = 0 := by
  have := NeZero.mk m₀
  have m₁ : (m : ℝ) ≠ 0 := NeZero.ne _
  have card : (Fintype.card (LayeredIndex ν m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_projections_eq_card_smul (m := m) (F := G)).trans_ne (smul_ne_zero card G₀))
  obtain ⟨c, hc⟩ := projection_eq_smul_translate_theta h hm hG.holomorphic hG.period b
  have hP : ∀ u : ν → ℤ, P b G (fun i => u i / m, 0) = 0 := fun u => by
    rw [P, Finset.sum_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    have e : ((fun i => u i / m, 0) : V ν) + localShiftPoint (up d) =
        (fun i => (((u + (m : ℤ) • (up d).1) i : ℤ) : ℝ) / m, fun i => ((up d).2 i : ℝ)) := by
      ext i
      · simp only [localShiftPoint, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
      · simp [localShiftPoint]
    simp only [S, translateWitt, Pi.smul_apply, e, hz, mul_zero, smul_zero]
  refine (smul_eq_zero.1 ((congrFun (sum_projections_eq_card_smul (m := m) (F := G')) 0).symm.trans ?_)).resolve_left card
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun b' _ => by_contra fun hb' => hb' ?_
  obtain ⟨c', hc'⟩ := projection_eq_smul_translate_theta h hm hG'.holomorphic hG'.period b'
  have e : ((fun i => ((up b').1 - (up b).1) i / m, 0) : V ν) + point2 b = 0 + point2 b' := by
    ext i
    · simp [point2, up, sub_div]
    · simp [point2, hG.snd_eq_zero_of_coeff_ne_zero h hm hb, hG'.snd_eq_zero_of_coeff_ne_zero h hm (Function.ne_iff.2 ⟨0, hb'⟩)]
  have e' := hP ((up b').1 - (up b).1)
  rw [hc] at hb e'
  rw [Pi.smul_apply, translateWitt, e, smul_eq_zero_iff_right (left_ne_zero_of_smul hb), mul_eq_zero_iff_left (ex_ne_zero _)] at e'
  rw [hc', Pi.smul_apply, translateWitt, e', mul_zero, smul_zero]

omit [DecidableEq ν] in
theorem IsWeightedAutomorphic.rescale_first_periodic_theta (hF : IsWeightedAutomorphic N Ω k F) (N₀ : N ≠ 0) (k₀ : k ≠ 0) :
    IsPeriodicThetaFunction (k * N ^ 2) ((k * N ^ 2 : ℂ) • Ω) fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) := by
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₁ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have key : ∀ (y : V ν) l, ((N : ℝ) • y.1, (k * N : ℝ)⁻¹ • y.2) = (N : ℝ) • localShiftPoint l →
      (translateWitt 1 y fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2)) = fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) :=
    fun y l e => funext fun a => by
      rw [← congrFun (hF.period l) _, ← e]
      simp only [translateWitt, sym, Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      push_cast
      congr 2
      field_simp
  obtain ⟨f, f₁, f₂⟩ := hF.holomorphic
  refine ⟨⟨fun z => f ((k * N : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩,
    fun l => key _ (((k * N ^ 2 : ℕ) : ℤ) • l.1, l.2) ?_, fun u => key _ (u, 0) ?_⟩
  · have e : remaining_condition Ω ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) = (k * N : ℂ)⁻¹ • remaining_condition ((k * N ^ 2 : ℂ) • Ω) a := by
      simp only [remaining_condition, complexify_smul, mulVec_smul, smul_mulVec, smul_add, smul_smul]
      push_cast
      congr 2
      field_simp
    simp only [f₂, e, complexify_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · ext i
    · simp [localShiftPoint]
    · simp only [localShiftPoint, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
  · ext i <;> simp [localShiftPoint]

theorem IsWeightedAutomorphic.exists_torsion_representation (hF : IsWeightedAutomorphic N Ω k F) (h : CellAssignment Ω) (hN : Even N) (M₀ : M ≠ 0) (hM : N * k ∣ M)
    (F₀ : F ≠ 0) : ∃ l, F (scaledShiftPoint M l) ≠ 0 := by
  obtain ⟨j, rfl⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have k₀ : k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have j₂ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have h' : CellAssignment ((k * N ^ 2 : ℂ) • Ω) := ⟨h.1.smul _, by
    convert h.2.smul (a := (k * N ^ 2 : ℝ)) (by positivity) using 1
    ext u v
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, ← Complex.im_ofReal_mul]
    push_cast
    rfl⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero h hN N₀ 0)
  have hF' := (isSection_theta_const h hN b).pow k
  rw [mul_one] at hF'
  by_contra! hz
  have e := (hF.rescale_first_periodic_theta N₀ k₀).eq_zero_of_vanish_on_torsion2 (hF'.rescale_first_periodic_theta N₀ k₀) h'
    ((hN.pow_of_ne_zero two_ne_zero).mul_left _) (by positivity)
    (fun e => F₀ (funext fun a => by
      simpa only [smul_inv_smul₀ N₂, inv_smul_smul₀ (mul_ne_zero k₂ N₂), Pi.zero_apply] using
        congrFun e ((N : ℝ)⁻¹ • a.1, (k * N : ℝ) • a.2)))
    fun u v => (congrArg F (by
      ext i <;> simp only [scaledShiftPoint, localShiftPoint, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] <;> push_cast <;>
        field_simp)).trans (hz ((j : ℤ) • (u, v)))
  simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, Pi.pow_apply] at e
  exact pow_ne_zero k hb e

theorem IsWeightedAutomorphic.exists_torsion_ne_zero (hF : IsWeightedAutomorphic N Ω k F) (h : CellAssignment Ω) (hN : Even N) (M₀ : M ≠ 0) {K : ℕ}
    (hM : N * K.factorial ∣ M) (hk : k ≤ K) (F₀ : F ≠ 0) : ∃ l, F (scaledShiftPoint M l) ≠ 0 := by
  obtain rfl | k₀ := k.eq_zero_or_pos
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero h hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) 0)
    have hb' := isSection_theta_const h hN b
    exact ((hF.mul hb').exists_torsion_representation h hN M₀ ((mul_dvd_mul_left N (one_dvd _)).trans hM)
      (hF.holomorphic.mul_ne_zero2 h hb'.holomorphic F₀ (Function.ne_iff.2 ⟨0, hb⟩))).imp fun l => left_ne_zero_of_mul
  · exact hF.exists_torsion_representation h hN M₀ ((mul_dvd_mul_left N (Nat.dvd_factorial k₀ hk)).trans hM) F₀

end PeriodLatticeRealization
