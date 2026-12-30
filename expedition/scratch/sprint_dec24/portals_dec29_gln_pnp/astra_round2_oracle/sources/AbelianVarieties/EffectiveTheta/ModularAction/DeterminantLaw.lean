import AbelianVarieties.EffectiveTheta.ModularAction.Defs
import AbelianVarieties.EffectiveTheta.Theta.Derivatives
import AbelianVarieties.ThetaFunctions.ThetaSeries.TorsionValues

namespace ThetaBound

open AnalyticThetaSeries.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : Change ν} {κ : ℂ}

omit [DecidableEq ν] in
theorem norm_ex_ofReal (t : ℝ) : ‖ex t‖ = 1 := by simp [norm_ex₂]

theorem Change.Governs.tr_eq (h : T.Governs Ω W κ) (c a : V ν) : tr 1 c (ThetaSeriesValue Ω) a =
    κ * ex (sym (torsion 2 T.half) (T.map c)) * tr 1 (T.map c + torsion 2 T.half) (ThetaSeriesValue W) (T.map a) := by
  rw [tr, h.2.2, tr, tr, map_add, add_assoc, ← T.sym_map, ThetaTorsionValues.sym_add_left, ThetaTorsionValues.sym_add_right]
  simp only [ofReal_one, one_mul, ofReal_add, ThetaTorsionValues.ex_add]
  ring

theorem det_border (A : Matrix ν ν ℂ) :
    (of fun j k : Option ν => j.elim (k.elim 1 fun _ => 0) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ν)]
  convert det_fromBlocks_zero₂₁ A (0 : Matrix ν PUnit.{1} ℂ) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem Change.Governs.exists_jet (h : T.Governs Ω W κ) (hΩ : InSiegelHalfSpace₂ Ω) (hW : InSiegelHalfSpace₂ W) :
    ∃ B : Matrix (Option ν) (Option ν) ℂ, B.det ^ 4 = κ ^ 8 ∧ ∀ c,
      jet Ω c = (κ * ex (sym (torsion 2 T.half) (T.map c))) • jet W (T.map c + torsion 2 T.half) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  refine ⟨_, by rw [det_border A, hA], fun c => funext fun j => ?_⟩
  cases j with
  | none =>
    have := h.tr_eq c 0
    simp only [tr, map_zero, zero_add, sym, Prod.fst_zero, Prod.snd_zero, dotProduct_zero, sub_zero,
      ofReal_zero, mul_zero, ThetaTorsionValues.ex_zero, one_mul] at this
    simp [vecMul, dotProduct, Fintype.sum_option, jet_none hΩ.1, jet_none hW.1, this, sym]
  | some j =>
    obtain ⟨P, hP⟩ := hΩ.exists_equiv
    obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
    have h1 := hasDerivAt_tr hΩ c a
    have h2 := (hasDerivAt_tr hW (T.map c + torsion 2 T.half) (T.map a)).const_mul
      (κ * ex (sym (torsion 2 T.half) (T.map c)))
    simp only [h.tr_eq c, map_smul] at h1
    have h3 := h1.unique h2
    rw [hper, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h3
    simp [h3, vecMul, dotProduct, Fintype.sum_option]

theorem Change.exists_move (T : Change ν) :
    ∃ γ : Move ν, ∀ Ω W κ, InSiegelHalfSpace₂ Ω → InSiegelHalfSpace₂ W → T.Governs Ω W κ → γ.Carries Ω W := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (torsion n l) = torsion n l' := fun n l =>
    (T.map_lat l).imp fun l' e => by rw [torsion, torsion, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (torsion 2 T.half)),
    fun a => ex (sym (torsion 2 T.half) (T.map a)), fun n a a' => ?_, ⟨T.half, by simp⟩,
    fun a => norm_ex_ofReal _, fun M l _ => ?_⟩, fun Ω W κ hΩ hW h => ⟨κ, h.1, fun a => ?_, fun A => ?_⟩⟩
  · simp only [Congruent, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.symm_lat l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, torsion, torsion, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, torsion, torsion, ThetaTorsionValues.sym_smul_left, ThetaTorsionValues.sym_smul_right, ThetaTorsionValues.sym_lat, ex, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.half.1 ⬝ᵥ l'.2 - T.half.2 ⬝ᵥ l'.1)]
    generalize T.half.1 ⬝ᵥ l'.2 - T.half.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring
  · simp [h.2.2 a, tr, mul_assoc]
  · obtain ⟨B, hB, hj⟩ := h.exists_jet hΩ hW
    have e : (of fun i j => jet Ω (A i) j) = of (fun i j => (κ * ex (sym (torsion 2 T.half) (T.map (A i)))) *
        ((of fun i j => jet W (T.map (A i) + torsion 2 T.half) j) * B) i j) := by
      ext i j
      rw [of_apply, hj]
      rfl
    rw [wronskian, e, det_mul_column, det_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_option, mul_pow, mul_pow _ B.det, hB, wronskian]
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight]
    ring

theorem Change.Governs.exists_norm (h : T.Governs Ω W κ) (c : V ν) : ∃ a, ‖ThetaSeriesValue Ω a‖ = ‖κ‖ * ‖ThetaSeriesValue W c‖ := by
  refine ⟨T.map.symm (c - torsion 2 T.half), ?_⟩
  rw [h.2.2, tr, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one, one_mul,
    norm_ex_ofReal, one_mul]

end ThetaBound
