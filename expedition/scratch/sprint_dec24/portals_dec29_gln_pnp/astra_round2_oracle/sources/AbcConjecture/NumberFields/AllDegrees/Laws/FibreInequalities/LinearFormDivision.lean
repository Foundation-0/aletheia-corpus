import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.KernelImageStatement
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.SublatticeSaturation
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.TorsionScalar
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.TorsionCongruence
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.TrivialDegrees
import AbcConjecture.Foundations.Preliminaries.HarderNarasimhan.LinearFormLeftInverse
import AbcConjecture.Foundations.Preliminaries.Primes.LogProductFormula

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace DivisionBoundOf
open AbcNumberFields.DegreeFree.Laws.CurveA.Volume

theorem natAbs_pow_mul_le {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)

theorem natAbs_divUp_le {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (HarderNarasimhan.divUp α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold HarderNarasimhan.divUp
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := natAbs_pow_mul_le hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

theorem natAbs_divDown_le {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (HarderNarasimhan.divDown α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold HarderNarasimhan.divDown
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := natAbs_pow_mul_le hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

variable (A : Host) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem castMatrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intCastMatrix₂ A.F (s * t) = intCastMatrix₂ A.F s * intCastMatrix₂ A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

omit [Fintype ι] [Fintype κ] in
theorem castMatrix_smul_one₂ [DecidableEq ι] (q : ℤ) : intCastMatrix₂ A.F (q • (1 : Matrix ι ι ℤ)) = (q : A.F) • 1 := by
  ext i j
  simp only [intCastMatrix₂, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_map_eq [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (intCastMatrix₂ A.F l)).map (intCastMatrix₂ A.F t) = S := by
  rw [PP.Sub.map_map, ← castMatrix_mul, h, castMatrix_smul_one₂,
    PP.Sub.map_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit, PP.Sub.map_one]

theorem inf_ker_eq_bot [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (intCastMatrix₂ A.F l) ⊓ PP.Sub.comap (intCastMatrix₂ A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← PP.Sub.map_inf_comap, PP.Sub.comap_comap, ← castMatrix_mul, h, castMatrix_smul_one₂,
    PP.Sub.comap_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit, PP.Sub.comap_one, inf_bot_eq, PP.Sub.map_bot]

theorem map_le_comap_sub [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (intCastMatrix₂ A.F l) ≤ PP.Sub.comap (intCastMatrix₂ A.F t - intCastMatrix₂ A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [PP.Sub.map_le_iff_le_comap, PP.Sub.comap_comap, ← TauAtCongr.intMatrixCast_sub, ← castMatrix_mul, Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show intCastMatrix₂ A.F (0 : Matrix ι ι ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
    PP.Sub.comap_zero]
  exact le_top

theorem le_toReal_tauAtE [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.toLeveledPartitionPartyModel.Word (S.map (intCastMatrix₂ A.F l))) :
    padicValInt ℓ q * FiniteLengthSystem.lg S ≤ (A.B.tauAtE ℓ t (S.map (intCastMatrix₂ A.F l))).toReal := by
  have hne : A.B.tauAtE ℓ t (S.map (intCastMatrix₂ A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have hsl : (S.map (intCastMatrix₂ A.F l)).map (intCastMatrix₂ A.F s) = S := by
    simpa using map_map_eq A one_ne_zero (by rw [hs, one_smul]) S
  have e := tauAtCongr barBasics A ℓ t (q • s) (S.map (intCastMatrix₂ A.F l)) (map_le_comap_sub A h hs S)
  rw [e, tauAtSmul barBasics A ℓ q s _ hq, hsl] at hne ⊢
  rw [ENNReal.toReal_add (fun h' => hne (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteLengthSystem.length_nonneg₃ _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem le_tau [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0) (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.toLeveledPartitionPartyModel.Word (S.map (intCastMatrix₂ A.F l))) :
    FiniteLengthSystem.lg S * Real.log |(q : ℝ)| ≤ A.B.tau t (S.map (intCastMatrix₂ A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.tauAtE ℓ t (S.map (intCastMatrix₂ A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((hasSum_log_padicValInt q).mul_left (FiniteLengthSystem.lg S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (le_toReal_tauAtE A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith

theorem mul_le_sub (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith

theorem deg_map_le (hVol : AbcNumberFields.DegreeFree.Laws.CurveA.VolumeBound) {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1) (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)} (hS : A.B.toLeveledPartitionPartyModel.Word S) :
    A.dg.deg (S.map (intCastMatrix₂ A.F l)) ≤ A.dg.deg S - FiniteLengthSystem.lg S * Real.log (c.natAbs : ℝ) + 2 * mg (2 * e + 1) := by
  have hX : A.B.toLeveledPartitionPartyModel.Word (S.map (intCastMatrix₂ A.F l)) := PP.Word.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := hVol A t (S.map (intCastMatrix₂ A.F l)) (c.natAbs ^ (e - 1)) hX (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [inf_ker_eq_bot A hq h, map_map_eq A hq h, (degBotTop A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := le_tau A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at T
  have hm := mul_le_sub e (L := FiniteLengthSystem.lg S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [PP.Sub.eq_of_isEmpty S ⊥, FiniteLengthSystem.length_bot₂]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith

end DivisionBoundOf

open DivisionBoundOf in
theorem divisionBound : ∀ (_ : AbcNumberFields.DegreeFree.Laws.CurveA.VolumeBound), DivisionBound := by
  intro hVol A p e S hcop hS
  obtain ⟨s, hs⟩ := HarderNarasimhan.exists_mul_mulLin_eq_one hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := deg_map_le A hVol hc hs (HarderNarasimhan.divUp_mul _ _ e)
      (natAbs_divUp_le le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := deg_map_le A hVol hc hs (HarderNarasimhan.divDown_mul _ _ e)
      (natAbs_divDown_le (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K

end AbcNumberFields.DegreeFree.Laws.CurveB
