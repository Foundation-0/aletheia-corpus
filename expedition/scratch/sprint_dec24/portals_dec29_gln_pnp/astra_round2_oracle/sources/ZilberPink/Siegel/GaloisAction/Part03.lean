import ZilberPink.Siegel.GaloisAction.TameCharacter
import ZilberPink.Siegel.ThetaNullArithmetic.NumberField.LevelFourNulls

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MarkingGaloisAction
open Matrix Complex SiegelZilberPink.P1
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelZilberPink.SiegelHeightBound

theorem mk2_of (smk : MarkingOfThetaConjugate) (car : MarkingFixesProjector) (aut : F.ComplexAutomorphismExtension₂) (sys : SiegelNullsSystem) : TameInertiaMarking := by
  rintro g M lv c₀ τ k 𝔥 N₀ v l a₁ O z π ⟨hτ, fd, ζk, rk⟩ n0 a p lp lt v1 πk π0 vπ mx vz la
  obtain ⟨𝒯, ⟨M0, d, -⟩, -⟩ := lv.2.1
  have : NumberField k := ⟨⟩
  have l0 := lp.pos
  have : NeZero l := ⟨l0.ne'⟩
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 d; omega)
  obtain ⟨S, H⟩ := sys_and_nz_un_of_nul_ne_zero sys l0 hτ n0
  rw [← Nat.cast_mul] at v1
  have vl := v_dvd O (Dvd.intro_left M rfl) v1
  have v2 : O.valuation 2 = 1 := v_dvd O (a := 2) ((Dvd.dvd.trans (by norm_num) d).mul_right l) v1
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π l0
  have t0 : t ≠ 0 := by rintro rfl; exact π0 (zero_pow l0.ne')
  have ta := (ThetaNullArithmetic.fld_alg k πk).of_pow l0
  obtain ⟨q, q0, vq⟩ := ThetaNullArithmetic.ex_char O (ThetaNullArithmetic.fld_alg k πk) π0 vπ
  rw [map_pow] at vπ mx vz
  have vt : O.valuation t < 1 := (pow_lt_one_iff_of_nonneg zero_le' l0.ne').1 vπ
  obtain ⟨σ, fx, ine, ne⟩ := ThetaNullArithmetic.unr k (ThetaNullArithmetic.aut_of aut) O q0 vq ta fun b hb e =>
    (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 t0)) vt lp.one_lt).not_ge (e ▸ mx b hb (e ▸ vt))
  have pr := ex_prim l0
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ t / t) (by
    rw [div_pow, ← map_pow, fx _ πk, div_self π0])
  have hi1 : ex (1 / l) ^ i ≠ 1 := fun e => ne ((div_eq_one_iff_eq t0).1 (hi ▸ e))
  obtain ⟨u, mk, cu, κ, hκ⟩ := smk g M lv σ c₀ τ hτ τ hτ n0 (fx _ ζk) fun c => fx _ (rk c₀ c)
  have pL : 0 < 32 * l ^ 2 := by positivity
  have c32 : Cong 32 (u 32) 1 := by
    have : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 lv.1
    exact cong_trans (mk.coh _ _ (by omega) this) (cong_dvd this cu)
  have cm := cm_cong (mk.coh (2 * l * l) _ pL ⟨16, by ring⟩) (car g σ τ u 𝔥 N₀ v mk
    (.inl (cong_trans (mk.coh 4 32 (by norm_num) (by norm_num)) (cong_dvd (by norm_num) c32))) a p _ (by positivity))
  replace c32 := cong_trans (cong_symm (mk.coh _ _ pL (Dvd.intro _ rfl))) c32
  have sy : IsSymplecticMod (32 * l ^ 2) (u (32 * l ^ 2)) := by
    obtain ⟨m, h1, h2⟩ := mk.mul _ pL
    have p1 := ex_prim pL
    rw [apply_eq_self_of_ine_of_pow_eq_one ine (by
      rw [show ((32 * l ^ 2 : ℕ) : ℂ) = 2 ^ 5 * l ^ 2 by push_cast; ring, map_mul, map_pow, map_pow, v2, vl]
      simp) p1.pow_eq_one, div_eq_mul_one_div (m : ℂ), ThetaNullArithmetic.ex_int] at h1
    obtain ⟨c, hc⟩ := (p1.zpow_eq_one_iff_dvd (m - 1)).1 (by
      rw [zpow_sub_one₀ (ex_ne _), ← h1, mul_inv_cancel₀ (ex_ne _)])
    exact cong_trans h2 (ThetaNullArithmetic.cong_iff.2 ⟨c • J (Fin g) ℤ, by rw [smul_smul, ← hc, sub_smul, one_smul]; abel⟩)
  replace hκ := hκ l _ pL dvd_rfl
  generalize u (32 * l ^ 2) = h at *
  obtain ⟨h', -, i2⟩ := exists_rd_inverse_of_sy (K := l) (cong_dvd ⟨32 * l, by ring⟩ sy)
  obtain ⟨m, lm, hm⟩ := unip_pow lp (by simp; omega) (IsUnit.of_mul_eq_one _ i2)
  obtain ⟨N, hN⟩ := ThetaNullArithmetic.cong_iff.1 (ThetaNullArithmetic.cong_32 lo (A := h ^ (m * l * (8 * M ^ 2)))
    (by rw [cong_iff] at c32 ⊢; rw [map_pow, c32, map_one, one_pow]) (cong_refl _ _)
    (by rw [cong_iff, map_pow, pow_mul, hm, one_pow, map_one]))
  have eN : h ^ (m * l * (8 * M ^ 2)) = 1 + (2 * l : ℤ) • (16 : ℤ) • N := by rw [hN]; push_cast; module
  have sy2 : IsSymplecticMod (2 * l * l) h := cong_dvd ⟨16, by ring⟩ sy
  have it : ∀ n x, σ^[n] (un l c₀ τ x) = (ex (1 / (8 * M ^ 2)) ^ κ) ^ n * un l c₀ τ (h ^ n *ᵥ x) := fun n x => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_pow, fx _ ζk, hκ, mulVec_mulVec, ← pow_succ',
        ← mul_assoc, ← pow_succ]
  have z1 : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    exact_mod_cast (ex_prim (show 0 < 8 * M ^ 2 by positivity)).pow_eq_one
  refine ⟨(16 : ℤ) • N, (i * (m * (8 * M ^ 2)) * a₁ : ℕ), fun e => ?_,
    nl_of_sy_of_commutesWithTensorMod l0 (eN ▸ isSymplecticMod_pow sy2 _) (eN ▸ cm_pow sy2 cm _), fun b η D j ⟨D0, hv⟩ => ?_⟩
  · have lM : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd M0 e; omega
    have l8 : ¬ l ∣ 8 := fun e => lM (e.trans (Dvd.dvd.trans (by norm_num) lv.1))
    exact lp.not_dvd_mul (lp.not_dvd_mul (fun e => hi1 ((pr.pow_eq_one_iff_dvd i).2 e))
      (lp.not_dvd_mul lm (lp.not_dvd_mul l8 fun e => lM (lp.dvd_of_dvd_pow e)))) la (Int.natCast_dvd_natCast.1 e)
  · rw [vz, ← pow_mul, ← pow_mul] at hv
    obtain ⟨c, s, hs, e⟩ := tame (q := sp (((16 : ℤ) • N) *ᵥ b) b) (n := m * l * (8 * M ^ 2)) ine lp vl t0 ta
      (isAlgebraic_un M0 d l0 S (fun c => ThetaNullArithmetic.fld_alg k (rk c₀ c)) _) pr.pow_eq_one hi1
      (by rw [hi, div_mul_cancel₀ _ t0]) (by
        have e1 : ∀ x, h ^ (m * l * (8 * M ^ 2)) *ᵥ x = x + (4 * (2 * l) : ℤ) • (4 : ℤ) • N *ᵥ x := fun x => by
          rw [eN, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec]; module
        rw [it, pow_right_comm, pow_mul', z1, one_pow, one_pow, one_mul, e1, ThetaNullArithmetic.sys_add_even_period S, ← ThetaNullArithmetic.zC_eq_ex_zpow l0.ne']
        congr 1
        refine ThetaNullArithmetic.zeta_congr_of_period S (8 * sp (N *ᵥ b) η + 8 * sp (N *ᵥ η) b + 4 * l * sp (N *ᵥ η) η) ?_
        simp only [smul_mulVec, mulVec_add, mulVec_smul, ThetaNullArithmetic.sp_add_left, ThetaNullArithmetic.sp_add_right, ThetaNullArithmetic.sp_smul_left, ThetaNullArithmetic.sp_smul_right]
        ring) D0 hv
    exact ⟨c, s, hs, by rw [← e]; push_cast; ring⟩

end SiegelZilberPink.MarkingGaloisAction
