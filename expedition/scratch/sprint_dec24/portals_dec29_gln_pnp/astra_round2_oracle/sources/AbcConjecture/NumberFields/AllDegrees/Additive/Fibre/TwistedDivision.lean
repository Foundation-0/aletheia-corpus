import AbcConjecture.NumberFields.RootDiscriminantBound.TwistedFibreInequality
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.TorsionLowerBound
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.TorsionScalar
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.SublatticeSaturation
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.TrivialDegrees
import AbcConjecture.Foundations.Preliminaries.Primes.LogProductFormula

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace TwistedDivisionOf
open PP PP.Sub AbcNumberFields.DegreeFree.Laws.CurveA.Volume

variable (A : Host) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem op_mono (t : Matrix κ ι A.O) {X Y : (A.pl ℓ).T.toPP.Sub ι} (h : X ≤ Y) :
    A.B.op ℓ t X ≤ A.B.op ℓ t Y := by
  have e := A.B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

omit [Fintype ι] [Fintype μ] in
theorem toField_mul (s : Matrix μ κ A.O) (t : Matrix κ ι A.O) : toField (s * t) = toField s * toField t :=
  Matrix.map_mul (f := algebraMap A.O A.F)

omit [Fintype ι] in
theorem toField_one [DecidableEq ι] : toField (1 : Matrix ι ι A.O) = 1 := by
  ext i j
  simp only [toField, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [Fintype ι] in
theorem toField_smul_one [DecidableEq ι] (c : A.O) :
    toField (c • (1 : Matrix ι ι A.O)) = (c : A.F) • (1 : Matrix ι ι A.F) := by
  ext i j
  simp only [toField, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem toField_intMatrixCast (t : Matrix κ ι ℤ) : toField (intCastMatrix₂ (𝓞 A.F) t) = intCastMatrix₂ A.F t := by
  ext i j
  simp [toField, intCastMatrix₂]

theorem op_one [DecidableEq ι] (X : (A.pl ℓ).T.toPP.Sub ι) : A.B.op ℓ (1 : Matrix ι ι A.O) X = X := by
  have e := A.B.op_int ℓ (1 : Matrix ι ι ℤ) X
  rwa [show intCastMatrix₂ (𝓞 A.F) (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    PP.Sub.map_one] at e

theorem bar_map_of_inv [DecidableEq ι] {t t' : Matrix ι ι A.O} (h : t' * t = 1) (S : A.M.Sub ι) :
    A.B.bar ℓ (S.map (toField t)) = A.B.op ℓ t (A.B.bar ℓ S) := by
  refine le_antisymm ?_ (A.B.bar_op ℓ t S)
  have h' : t * t' = 1 := mul_eq_one_comm.1 h
  calc A.B.bar ℓ (S.map (toField t)) = A.B.op ℓ t (A.B.op ℓ t' (A.B.bar ℓ (S.map (toField t)))) := by
        rw [← A.B.op_mul, h', op_one]
    _ ≤ A.B.op ℓ t (A.B.bar ℓ ((S.map (toField t)).map (toField t'))) := op_mono A ℓ t (A.B.bar_op ℓ t' _)
    _ = A.B.op ℓ t (A.B.bar ℓ S) := by
        rw [PP.Sub.map_map, ← toField_mul, h, toField_one, PP.Sub.map_one]

theorem mulLin_one_zero (e : ℕ) : HarderNarasimhan.mulLin (1 : A.O) 0 e = intCastMatrix₂ (𝓞 A.F) (HarderNarasimhan.mulLin (1 : ℤ) 0 e) := by
  ext i j
  simp only [HarderNarasimhan.mulLin, intCastMatrix₂, Matrix.map_apply]
  split_ifs <;> simp

theorem exists_mul_mulLin_one_zero (e : ℕ) : ∃ r : Matrix (Fin e) (Fin (e + 1)) ℤ, r * HarderNarasimhan.mulLin (1 : ℤ) 0 e = 1 :=
  HarderNarasimhan.exists_mul_mulLin_eq_one isCoprime_one_left e

theorem bar_map_mulLin_one_zero (e : ℕ) (Y : A.M.Sub (Fin e)) :
    A.B.bar ℓ (Y.map (toField (HarderNarasimhan.mulLin (1 : A.O) 0 e))) = (A.B.bar ℓ Y).map (HarderNarasimhan.mulLin (1 : ℤ) 0 e) := by
  obtain ⟨r, hr⟩ := exists_mul_mulLin_one_zero e
  rw [mulLin_one_zero, toField_intMatrixCast]
  exact AbcNumberFields.DegreeFree.Laws.CurveB.TorsionLower.bar_map_split A ℓ hr Y

theorem exists_factor (hM : MoveToZero) {s Q : A.O} (hc : IsCoprime s Q) (e : ℕ) :
    ∃ (u u' : Matrix (Fin (e + 1)) (Fin (e + 1)) A.O) (w w' : Matrix (Fin e) (Fin e) A.O),
      u' * u = 1 ∧ w' * w = 1 ∧ HarderNarasimhan.mulLin Q (-s) e = u' * (HarderNarasimhan.mulLin (1 : A.O) 0 e * w) := by
  obtain ⟨t, t', h⟩ := hM A.O s Q hc
  refine ⟨t (e + 1), t' (e + 1), t e, t' e, (h (e + 1)).1, (h e).1, ?_⟩
  rw [← (h e).2.2, ← Matrix.mul_assoc, (h (e + 1)).1, Matrix.one_mul]

theorem bar_map_mulLin (hM : MoveToZero) {s Q : A.O} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.bar ℓ (S.map (toField (HarderNarasimhan.mulLin Q (-s) e))) = A.B.op ℓ (HarderNarasimhan.mulLin Q (-s) e) (A.B.bar ℓ S) := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := exists_factor A hM hc e
  rw [hl, toField_mul, toField_mul, ← PP.Sub.map_map, ← PP.Sub.map_map,
    bar_map_of_inv A ℓ (mul_eq_one_comm.1 hu), bar_map_mulLin_one_zero, bar_map_of_inv A ℓ hw,
    ← A.B.op_int, ← mulLin_one_zero, ← A.B.op_mul, ← A.B.op_mul, Matrix.mul_assoc]

theorem bAt_map_mulLin (hM : MoveToZero) (hL : OperatorLaws A.B) {q : Nat.Primes} {n : A.X q}
    (hn : A.B.IsStable q n) {s Q : A.O} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.bAt q (S.map (toField (HarderNarasimhan.mulLin Q (-s) e))) n = A.B.bAt q S n := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := exists_factor A hM hc e
  obtain ⟨r, hr⟩ := exists_mul_mulLin_one_zero e
  rw [hl, toField_mul, toField_mul, ← PP.Sub.map_map, ← PP.Sub.map_map,
    hL.unimodular q u' u _ n (mul_eq_one_comm.1 hu) hn, ArithOver.bAt, bar_map_mulLin_one_zero,
    Closed.bSub_map_split hr (A.B.bar_pure q _).1 n.pt.2, ← ArithOver.bAt, hL.unimodular q w w' S n hw hn]


omit [Fintype ι] in
theorem intMatrixCast_smul_one [DecidableEq ι] (c : ℤ) :
    intCastMatrix₂ (𝓞 A.F) (c • (1 : Matrix ι ι ℤ)) = (c : A.O) • (1 : Matrix ι ι A.O) := by
  ext i j
  simp only [intCastMatrix₂, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_map_eq {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.O} {r : Matrix (Fin e) (Fin (e + 1)) A.O} {Q : ℕ}
    (hQ : 0 < Q) (hr : r * l = (Q : A.O) ^ e • 1) (S : A.M.Sub (Fin e)) :
    (S.map (toField l)).map (toField r) = S := by
  have hu : IsUnit ((((Q : A.O) ^ e : A.O) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [PP.Sub.map_map, ← toField_mul, hr, toField_smul_one, PP.Sub.map_smul_of_isUnit hu, PP.Sub.map_one]

theorem inf_ker_eq_bot {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.O} {r : Matrix (Fin e) (Fin (e + 1)) A.O}
    {Q : ℕ} (hQ : 0 < Q) (hr : r * l = (Q : A.O) ^ e • 1) (S : A.M.Sub (Fin e)) :
    S.map (toField l) ⊓ PP.Sub.comap (toField r) (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  have hu : IsUnit ((((Q : A.O) ^ e : A.O) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [← PP.Sub.map_inf_comap, PP.Sub.comap_comap, ← toField_mul, hr, toField_smul_one,
    PP.Sub.comap_smul_of_isUnit hu, PP.Sub.comap_one, inf_bot_eq, PP.Sub.map_bot]

theorem tauOver_eq (hM : MoveToZero) {s : A.O} {Q : ℕ} (hQ : 0 < Q) (hc : IsCoprime s (Q : A.O)) {e : ℕ}
    {r : Matrix (Fin e) (Fin (e + 1)) A.O} (hr : r * HarderNarasimhan.mulLin (Q : A.O) (-s) e = (Q : A.O) ^ e • 1)
    (S : A.M.Sub (Fin e)) :
    A.B.tauOver ℓ r (S.map (toField (HarderNarasimhan.mulLin (Q : A.O) (-s) e))) =
      ENNReal.ofReal (padicValInt ℓ ((Q : ℤ) ^ e) * FiniteLengthSystem.lg S) := by
  have hq : ((Q : ℤ) ^ e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  have hk := TauAtSmul.relIndex_pow_map_eq_mul_length A ℓ (1 : Matrix (Fin e) (Fin e) ℤ) S (barBasics A ℓ 1 S).2.2.1
    (Nat.cast_nonneg (padicValInt ℓ ((Q : ℤ) ^ e)))
  rw [PP.Sub.map_one, show intCastMatrix₂ A.F (1 : Matrix (Fin e) (Fin e) ℤ) = 1 from
    Matrix.map_one _ Int.cast_zero Int.cast_one, PP.Sub.map_one] at hk
  rw [ArithOver.tauOver, map_map_eq A hQ hr, bar_map_mulLin A ℓ hM hc, ← A.B.op_mul, hr,
    show ((Q : A.O) ^ e) = (((Q : ℤ) ^ e : ℤ) : A.O) by push_cast; rfl, ← intMatrixCast_smul_one, A.B.op_int,
    A.B.ell ℓ _ (A.B.bar_pure ℓ S).1.1 _ hq]
  exact hk

def primesUpTo (Q : ℕ) : Finset Nat.Primes := (Finset.range (Q + 1)).subtype Nat.Prime

theorem sum_log_padicValInt {Q : ℕ} (hQ : 0 < Q) (e : ℕ) :
    ∑ ℓ ∈ primesUpTo Q, Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) = e * Real.log Q := by
  rw [← (hasSum_log_padicValInt ((Q : ℤ) ^ e)).unique (hasSum_sum_of_ne_finset_zero ?_)]
  · push_cast
    rw [abs_of_nonneg (by positivity), Real.log_pow]
  · intro ℓ hℓ
    have hlt : Q < (ℓ : ℕ) := by
      have h : ¬ (ℓ : ℕ) < Q + 1 := fun h => hℓ (Finset.mem_subtype.2 (Finset.mem_range.2 h))
      omega
    have hnd : ¬ ((ℓ : ℕ) : ℤ) ∣ (Q : ℤ) ^ e := by
      intro hd
      rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
      exact absurd (Nat.le_of_dvd hQ (ℓ.2.dvd_of_dvd_pow hd)) (by omega)
    rw [padicValInt.eq_zero_of_not_dvd hnd]
    simp

theorem logHouse_pow_mul_pow_le {s : A.O} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) {e : ℕ} {x : A.O}
    (hx : x = 0 ∨ ∃ a < e, x = s ^ a * (Q : A.O) ^ (e - 1 - a)) : lh x ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q := by
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : max 1 (house (x : A.F)) ≤ (Q : ℝ) ^ (e - 1) := by
    refine max_le (one_le_pow₀ hQ1) ?_
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · simp [NumberField.house]
    · have e' : ((s ^ a * (Q : A.O) ^ (e - 1 - a) : A.O) : A.F) = ((Q ^ (e - 1 - a) : ℕ) : A.F) * (s : A.F) ^ a := by
        push_cast
        ring
      rw [e', house_nat_mul]
      calc ((Q ^ (e - 1 - a) : ℕ) : ℝ) * house ((s : A.F) ^ a) ≤ (Q : ℝ) ^ (e - 1 - a) * (Q : ℝ) ^ a := by
            push_cast
            exact mul_le_mul_of_nonneg_left ((house_pow _ a).le.trans
              (pow_le_pow_left₀ (house_nonneg _) hs a)) (by positivity)
        _ = (Q : ℝ) ^ (e - 1) := by rw [← pow_add]; congr 1; omega
  calc lh x = Real.log (max 1 (house (x : A.F))) := rfl
    _ ≤ Real.log ((Q : ℝ) ^ (e - 1)) := Real.log_le_log (by positivity) key
    _ = ((e - 1 : ℕ) : ℝ) * Real.log Q := Real.log_pow _ _

theorem length_le_card₂ (S : A.M.Sub ι) : FiniteLengthSystem.lg S ≤ Fintype.card ι := by
  have h := FiniteLengthSystem.length_strictMono.monotone (le_top : S ≤ ⊤)
  rwa [FiniteLengthSystem.length_top_eq, A.mass, mul_one] at h

end TwistedDivisionOf

open TwistedDivisionOf in
theorem twistedDivisionOf : TwistedDivisionOf := by
  intro hM hD A q n s Q e S hsharp hn hQ hc hs hS
  obtain ⟨r, hr, hent⟩ := hD A.O s (Q : A.O) e
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hc0 : (0 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hQ1)
  obtain ⟨-, K⟩ := hsharp.2 r (S.map (toField (HarderNarasimhan.mulLin (Q : A.O) (-s) e))) _ (primesUpTo Q)
    (PP.Word.map _ hS) hc0 fun k i => logHouse_pow_mul_pow_le A hQ hs (hent k i)
  have hsum : ∑ ℓ ∈ primesUpTo Q, Real.log ℓ *
      (A.B.tauOver ℓ r (S.map (toField (HarderNarasimhan.mulLin (Q : A.O) (-s) e)))).toReal = e * Real.log Q * FiniteLengthSystem.lg S := by
    have ht : ∀ ℓ : Nat.Primes, Real.log ℓ *
        (A.B.tauOver ℓ r (S.map (toField (HarderNarasimhan.mulLin (Q : A.O) (-s) e)))).toReal =
          Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) * FiniteLengthSystem.lg S := fun ℓ => by
      rw [tauOver_eq A ℓ hM hQ hc hr, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteLengthSystem.length_nonneg₃ _)),
        mul_assoc]
    rw [Finset.sum_congr rfl fun ℓ _ => ht ℓ, ← Finset.sum_mul, sum_log_padicValInt hQ]
  rw [inf_ker_eq_bot A hQ hr, map_map_eq A hQ hr, (AbcNumberFields.DegreeFree.Laws.CurveA.Volume.degBotTop A).1, Fintype.card_fin, Fintype.card_fin, hsum,
    show e + 1 + e = 2 * e + 1 by omega] at K
  unfold twistedDegree volumeMargin
  rw [bAt_map_mulLin A hM hsharp.1 hn hc]
  have hlg := length_le_card₂ A S
  rw [Fintype.card_fin] at hlg
  have hlg0 := FiniteLengthSystem.length_nonneg₃ S
  have hσ : 0 ≤ sharpLoss A.F := by unfold sharpLoss; positivity
  have hlog := Real.log_nonneg hQ1
  have hmid : FiniteLengthSystem.lg S * Real.log Q ≤ e * Real.log Q * FiniteLengthSystem.lg S - FiniteLengthSystem.lg S * (((e - 1 : ℕ) : ℝ) * Real.log Q) := by
    rcases e with _ | e
    · have : FiniteLengthSystem.lg S = 0 := le_antisymm (by simpa using hlg) hlg0
      simp [this]
    · rw [Nat.add_sub_cancel]
      push_cast
      linarith
  have hσ' : FiniteLengthSystem.lg S * sharpLoss A.F ≤ e * sharpLoss A.F := mul_le_mul_of_nonneg_right hlg hσ
  push_cast at K ⊢
  nlinarith
end AbcNumberFields.DegreeFree.Layer.Bounded
