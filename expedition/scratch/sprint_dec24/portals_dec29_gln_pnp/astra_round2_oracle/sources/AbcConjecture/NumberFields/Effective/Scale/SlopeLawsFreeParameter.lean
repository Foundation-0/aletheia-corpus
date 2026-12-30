import AbcConjecture.NumberFields.Effective.Scale.Assembly
import AbcConjecture.NumberFields.Effective.FreeScale.Main

noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations

theorem wordSlopeLawsAtScale_of_log_le (model : ModelExists) (kits : ScalePrerequisites) (st : Stages) {T : Template} {s : WittJets.Scale} {m Q' : ℕ}
    {J t : ℝ} (hyp : MachineQ.Hyp T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hQt : ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ t)
    (hT : 10 ^ 6 * ((mW 2000 T.n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ ExponentBound₂ 2000 T.n ≤ J) (hlog : Real.log J ≤ t) :
    MachineQ.WordSlopeLawsAtScale T s m Q' J := by
  obtain ⟨mo⟩ := model
  obtain ⟨A⟩ := arith_of_model mo
  obtain ⟨d⟩ := nonempty_degree A
  obtain ⟨-, n0, hQ, nQ⟩ := order_le_of_hyp hyp
  have c : (2000 : ℝ) ≤ (2000 : ℕ) := by norm_num
  obtain ⟨s₁, s₂⟩ := st.sizeInequalities kits T.n _ _ _ _ J t (FreeScale.big_of c hT hK hlog).1 hQ nQ hQt
  obtain ⟨S, num, big, sizes, -⟩ := FreeScale.exists_lev d (Numerals.heightLaws_2000 d) c hT hK hlog _ s₁ s₂
  exact wordSlopeLawsAtScale_of_pre kits st ⟨num, big, hQ, n0, nQ, hQt, sizes⟩ hyp tol

def preFree (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * ExponentBound₂ 2000 n ^ 2)

theorem pow_le_exp_of_sq_le {x : ℝ} {k : ℕ} (hx : 0 < x) (h : 4 * (k : ℝ) ^ 2 ≤ x) : x ^ k ≤ Real.exp x := by
  have r0 : 0 < √x := Real.sqrt_pos.2 hx
  have r1 : 2 * (k : ℝ) ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have r2 : √x * √x = x := Real.mul_self_sqrt hx.le
  have l1 : Real.log √x ≤ √x := (Real.log_le_sub_one_of_pos r0).trans (by linarith)
  have l2 : Real.log x = 2 * Real.log √x := by rw [Real.log_sqrt hx.le]; ring
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [← Real.exp_log (pow_pos hx k), Real.exp_le_exp, Real.log_pow, l2]
  nlinarith [mul_le_mul_of_nonneg_left l1 k0, mul_le_mul_of_nonneg_right r1 r0.le]

theorem of_preFree_le (model : ModelExists) (kits : ScalePrerequisites) (st : Stages) {T : Template} {s : WittJets.Scale}
    {m Q' : ℕ} {J : ℝ} (hyp : MachineQ.Hyp T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hJ : (preFree T.n m : ℝ) ≤ J) :
    MachineQ.WordSlopeLawsAtScale T s m Q' J := by
  obtain ⟨-, -, hQ, nQ⟩ := order_le_of_hyp hyp
  have k1 : 1 ≤ ExponentBound₂ 2000 T.n := by unfold ExponentBound₂; omega
  have mQ : mW 2000 T.n + 1 ≤ 21 * (100 * m ^ 3) := by unfold mW; omega
  unfold preFree at hJ
  rw [Nat.cast_pow] at hJ
  have Obj29 : (100 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast hQ
  have mQ' : (mW 2000 T.n : ℝ) + 1 ≤ 21 * ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast mQ
  set Q : ℝ := ((100 * m ^ 3 : ℕ) : ℝ)
  have Q1 : (1 : ℝ) ≤ Q := by linarith
  have J0 : 0 < J := (pow_pos (by linarith) _).trans_le hJ
  have logQ : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have k1' : (1 : ℝ) ≤ (ExponentBound₂ 2000 T.n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast k1)
  have logJ : 200 * (ExponentBound₂ 2000 T.n : ℝ) ^ 2 ≤ Real.log J := by
    have := Real.log_le_log (pow_pos (by linarith) _) hJ
    rw [Real.log_pow] at this
    push_cast at this
    nlinarith
  refine wordSlopeLawsAtScale_of_log_le model kits st (t := max (Q ^ 200) (Real.log J)) hyp tol (le_max_left _ _)
    (le_trans ?_ (le_max_left _ _)) ?_ (le_max_right _ _)
  · calc 10 ^ 6 * ((mW 2000 T.n : ℝ) + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 := by
          have h₁ : (10 : ℝ) ^ 6 ≤ Q ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Obj29 3)
          have h₂ : (mW 2000 T.n : ℝ) + 1 ≤ Q * Q := by nlinarith
          gcongr
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := pow_le_pow_right₀ Q1 (by norm_num)
  · rcases le_total (Real.log J) (Q ^ 200) with h | h
    · rw [max_eq_left h, ← pow_mul]
      exact (pow_le_pow_right₀ Q1 (Nat.mul_le_mul_left 200 (Nat.le_self_pow two_ne_zero _))).trans hJ
    · rw [max_eq_right h]
      exact (pow_le_exp_of_sq_le (by linarith) (by linarith)).trans_eq (Real.exp_log J0)

end AbcNumberFields.E.Scale
