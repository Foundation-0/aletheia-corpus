import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Log

noncomputable section
namespace PCurvatureTheory.Abel
open MvPowerSeries
variable {σ L K : Type} [Field L] [CharZero L] [Field K] [CharZero K] {f g l l' : MvPowerSeries σ L}

def Exp (l : MvPowerSeries σ L) : MvPowerSeries σ L := (PowerSeries.exp L).subst l

def Log (f : MvPowerSeries σ L) : MvPowerSeries σ L := (PowerSeries.log L).subst (f - 1)

theorem hasSubst_sub_one (h : constantCoeff f = 1) : PowerSeries.HasSubst (f - 1) := .of_constantCoeff_zero (by simp [h])

theorem subst_one (h : PowerSeries.HasSubst l) : (1 : PowerSeries L).subst l = 1 := by
  rw [← PowerSeries.coe_substAlgHom h, map_one]

theorem constantCoeff_Exp (h : constantCoeff l = 0) : constantCoeff (Exp l) = 1 := by
  simp [Exp, PowerSeries.constantCoeff_subst_of_constantCoeff_zero h]

theorem constantCoeff_Log (h : constantCoeff f = 1) : constantCoeff (Log f) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero (by simp [h]) _ PowerSeries.constantCoeff_log

theorem Exp_Log (h : constantCoeff f = 1) : Exp (Log f) = f := by
  have hs := hasSubst_sub_one h
  rw [Exp, Log, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hs, PowerSeries.subst_exp_log, PowerSeries.subst_add hs,
    subst_one hs, PowerSeries.subst_X hs]
  ring

theorem Log_Exp (h : constantCoeff l = 0) : Log (Exp l) = l := by
  have hs : PowerSeries.HasSubst l := .of_constantCoeff_zero h
  rw [Log, Exp, ← subst_one hs, ← PowerSeries.subst_sub hs, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hs,
    PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X hs]

theorem pderiv_subst (h : constantCoeff l = 0) (i : σ) (p : PowerSeries L) :
    pderiv i (p.subst l) = (PowerSeries.derivative p).subst l * pderiv i l := by
  have hs : PowerSeries.HasSubst l := .of_constantCoeff_zero h
  have key (n : ℕ) : ∀ p : PowerSeries L, l ^ n ∣ pderiv i (p.subst l) - (PowerSeries.derivative p).subst l * pderiv i l := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro p
      obtain ⟨q, c, rfl⟩ : ∃ q c, p = PowerSeries.X * q + PowerSeries.C c := ⟨_, _, p.eq_X_mul_shift_add_const⟩
      obtain ⟨z, hz⟩ := ih q
      refine ⟨z, ?_⟩
      simp only [map_add, Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul, mul_one, add_zero,
        PowerSeries.subst_add hs, PowerSeries.subst_mul hs, PowerSeries.subst_X hs, PowerSeries.subst_C, pderiv_C]
      linear_combination l * hz
  rw [← sub_eq_zero]
  ext α
  obtain ⟨z, hz⟩ := key (α.degree + 1) p
  rw [hz]
  refine coeff_of_lt_order (lt_of_lt_of_le ?_ (le_self_add.trans le_order_mul))
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) (le_order_pow_of_constantCoeff_eq_zero _ h)

theorem mul_pderiv_Log (h : constantCoeff f = 1) (i : σ) : f * pderiv i (Log f) = pderiv i f := by
  have := pderiv_subst (constantCoeff_Log h) i (PowerSeries.exp L)
  rwa [PowerSeries.derivative_exp, ← Exp, Exp_Log h, eq_comm] at this

theorem ne_zero_of_one (h : constantCoeff f = 1) : f ≠ 0 := by rintro rfl; simp at h

theorem Log_mul (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) : Log (f * g) = Log f + Log g := by
  have h : constantCoeff (f * g) = 1 := by simp [hf, hg]
  refine pderiv.ext (fun i => mul_left_cancel₀ (ne_zero_of_one h) ?_) (by simp [constantCoeff_Log, hf, hg])
  rw [mul_pderiv_Log h, Derivation.leibniz, map_add, ← mul_pderiv_Log hf, ← mul_pderiv_Log hg]
  simp only [smul_eq_mul]; ring

theorem Log_one : Log (1 : MvPowerSeries σ L) = 0 := by simpa using Log_mul (σ := σ) (L := L) (f := 1) (g := 1) (by simp) (by simp)

theorem Log_pow (hf : constantCoeff f = 1) (n : ℕ) : Log (f ^ n) = n • Log f := by
  induction n with
  | zero => simp [Log_one]
  | succ n ih => rw [pow_succ, Log_mul (by simp [hf]) hf, ih, succ_nsmul]

theorem Exp_add (h : constantCoeff l = 0) (h' : constantCoeff l' = 0) : Exp (l + l') = Exp l * Exp l' := by
  rw [← Exp_Log (f := Exp l * Exp l') (by simp [constantCoeff_Exp, h, h']), Log_mul (constantCoeff_Exp h) (constantCoeff_Exp h'), Log_Exp h, Log_Exp h']

theorem Exp_mul_Exp_neg (h : constantCoeff l = 0) : Exp l * Exp (-l) = 1 := by
  rw [← Exp_add h (by simp [h]), add_neg_cancel, ← Log_one, Exp_Log (by simp)]

theorem map_Log (φ : L →+* K) (h : constantCoeff f = 1) : map φ (Log f) = Log (map φ f) := by
  simp [Log, PowerSeries.map_subst (hasSubst_sub_one h)]

theorem subst_Log {μ : σ → MvPowerSeries σ L} (hμ : HasSubst μ) (h : constantCoeff f = 1) : subst μ (Log f) = Log (subst μ f) := by
  rw [Log, Log, PowerSeries.subst_def, subst_comp_subst_apply (hasSubst_sub_one h).const hμ, ← coe_substAlgHom hμ, map_sub, map_one]
  rfl

theorem subst_vanish (φ : L →+ K) (h : constantCoeff l = 0) (p : PowerSeries L) (h0 : PowerSeries.coeff 0 p = 0)
    (hp : ∀ d > 0, ∃ q : ℚ, PowerSeries.coeff d p = q) (α : σ →₀ ℕ) (hl : ∀ d > 0, φ (coeff α (l ^ d)) = 0) : φ (coeff α (p.subst l)) = 0 := by
  rw [PowerSeries.coeff_subst (.of_constantCoeff_zero h)]
  refine finsum_induction (φ · = 0) (by simp) (by simp +contextual) fun d => ?_
  obtain rfl | hd := d.eq_zero_or_pos
  · rw [h0]; simp
  obtain ⟨q, hq⟩ := hp d hd
  rw [hq, map_ratCast_smul φ L K, hl d hd, smul_zero]

theorem Log_vanish (φ : L →+ K) (h : constantCoeff f = 1) (α : σ →₀ ℕ) (hl : ∀ d > 0, φ (coeff α ((f - 1) ^ d)) = 0) : φ (coeff α (Log f)) = 0 :=
  subst_vanish φ (by simp [h]) _ (by simp) (fun d hd => ⟨(-1) ^ (d + 1) / d, by simp [hd.ne']⟩) α hl

theorem Exp_vanish (φ : L →+ K) (h : constantCoeff l = 0) (α : σ →₀ ℕ) (hl : ∀ d > 0, φ (coeff α (l ^ d)) = 0) : φ (coeff α (Exp l - 1)) = 0 := by
  have hs : PowerSeries.HasSubst l := .of_constantCoeff_zero h
  rw [Exp, ← subst_one hs, ← PowerSeries.subst_sub hs]
  exact subst_vanish φ h _ (by simp) (fun d hd => ⟨1 / d.factorial, by simp [hd.ne']⟩) α hl

end PCurvatureTheory.Abel
