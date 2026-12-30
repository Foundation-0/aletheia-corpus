module

public import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabels
public import AbcConjecture.Foundations.HarderNarasimhan.TripodContact.SectionCount
public import AbcConjecture.Foundations.Preliminaries.HarderNarasimhan.OperatorMatrices

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.TripodContact
open HarderNarasimhan FiniteLengthSystem HCone
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem exists_small {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra hcon
  push Not at hcon
  have ne : (Finset.range W).Nonempty := Finset.nonempty_range_iff.2 hW.ne'
  have h₁ : ∑ _a ∈ Finset.range W, ∑ _u ∈ Finset.range W, S <
      ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) :=
    Finset.sum_lt_sum_of_nonempty ne fun a ha => Finset.sum_lt_sum_of_nonempty ne fun u hu =>
      hcon a (Finset.mem_range.1 ha) u (Finset.mem_range.1 hu)
  have h₂ : ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, c (s₀ + a) (u + 1) ≤ S := by
    refine le_trans ?_ hS
    simp only [Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_Ico_comm]
    calc ∑ a ∈ Finset.Ico 0 W, ∑ u ∈ Finset.Ico 0 W, c (s₀ + a) (u + 1)
        = ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ u ∈ Finset.range W, c s (u + 1) := by
          rw [← Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      _ ≤ ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ t ∈ Finset.Ico s T, c s (t + 1 - s) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs := Finset.mem_Ico.1 hs
          rw [Finset.sum_Ico_eq_sum_range]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega : W ≤ T - s))
            fun u _ _ => hc _ _).trans_eq (Finset.sum_congr rfl fun u _ => ?_)
          rw [show s + u + 1 - s = u + 1 by omega]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega))
          fun s _ _ => Finset.sum_nonneg fun t _ => hc _ _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h₁
  nlinarith [sq_nonneg (W : ℝ)]

structure TripodIntegerLabels (M : FiniteLengthSystem.{0} K) where
  x₀ : M.F
  x' : M.F
  x₁ : M.F
  R : ℕ
  int₀ : IsIntegerLabel x₀ R
  int' : IsIntegerLabel x' R
  int₁ : IsIntegerLabel x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace TripodIntegerLabels
variable (T : TripodIntegerLabels M)

def nodes (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem det_nodes (v : Fin 3) : (nodes K v).det ≠ 0 := by fin_cases v <;> simp [nodes, Matrix.det_fin_two]

theorem apart_nodes : Pairwise fun v w => nodes K v 0 0 * nodes K w 0 1 ≠ nodes K v 0 1 * nodes K w 0 0 := by
  intro v w h
  fin_cases v <;> fin_cases w <;> simp_all [nodes]

theorem int_labels (v : Fin 3) : IsIntegerLabel (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.int₀, T.int', T.int₁]

def data : Data M 3 := ⟨nodes K, det_nodes, apart_nodes, ![T.x₀, T.x', T.x₁], fun _ => T.R, T.int_labels⟩
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem A_mono : Monotone T.A := fun i j h => T.x₀.anti (by gcongr)
theorem A'_mono : Monotone T.A' := fun i j h => T.x'.anti (by gcongr)
theorem data_totalRange_eq : T.data.RR = 3 * T.R := by simp [Data.RR, data]

theorem A_inf_A' {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := (T.compl (T.R - i)).inf_eq_bot
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
  refine le_bot_iff.1 ((inf_le_inf_left _ (T.x'.anti ?_)).trans h.le)
  have : e - 1 - i + i + 1 ≤ 2 * T.R := by omega
  have : ((e - 1 - i : ℕ) : ℝ) + i + 1 ≤ 2 * T.R := by exact_mod_cast this
  linarith

theorem mean_add_mean : T.x₀.mean + T.x'.mean = 0 := by
  have h₀ := T.int₀.mean_eq
  have h' := T.int'.mean_eq
  rw [← Finset.sum_range_reflect] at h'
  have sum : ∑ i ∈ Finset.range (2 * T.R), lg (T.x₀.step (T.R - i)) +
      ∑ i ∈ Finset.range (2 * T.R), lg (T.x'.step (T.R - (2 * T.R - 1 - i : ℕ))) = 2 * T.R * M.mass := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => M.mass) fun i hi => ?_]
    · simp
    · have hi := Finset.mem_range.1 hi
      have h := T.compl (T.R - i)
      have e : ((2 * T.R - 1 - i : ℕ) : ℝ) = 2 * T.R - 1 - i := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        show 1 - ((T.R : ℝ) - i) = T.R - (2 * T.R - 1 - i) by ring, ← e] at h
      rw [← length_modular₂, h.sup_eq_top, h.inf_eq_bot, length_bot₂, add_zero, FiniteLengthSystem.mass]
  linarith

theorem formMat_inf (e : ℕ) (y : Fin e → M.W) (i : Fin e) : act M.W (formMat (nodes K 1) e) y i = y i.rev := by
  rw [act_apply, Finset.sum_eq_single i.rev (fun j _ hj => ?_) (by simp)]
  · have : e - 1 - (e - (i + 1)) = i := by have := i.2; omega
    simp [formMat, rowLinearForm, nodes, this]
  · have : (i : ℕ) ≠ e - 1 - j := fun h => hj (Fin.ext (by have := j.2; rw [Fin.val_rev]; omega))
    simp [formMat, rowLinearForm, nodes, coeff_X_pow, this]

theorem tay_mul_formMat (e : ℕ) : tay K e * formMat (nodes K 2) e = 1 := by
  ext j k
  have bas : FrobeniusContact.bas (nodes K 2) e k = (X - C 1) ^ (k : ℕ) := by simp [FrobeniusContact.bas, rowLinearForm, nodes, sub_eq_add_neg]
  have h := FrobeniusContact.sum_coeff_op (taylor (1 : K)) (FrobeniusContact.low_bas (nodes K 2) k.2) j
  have tay_bas : taylor (1 : K) (FrobeniusContact.bas (nodes K 2) e k) = X ^ (k : ℕ) := by
    rw [bas, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  simp only [tay_bas, taylor_X_pow, C_1, coeff_X_add_one_pow] at h
  refine h.trans ?_
  simp [coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem Gam_le (e : ℕ) : T.data.Gam e ≤ Sec T.A T.A' T.P e T.R := by
  intro f hf
  have mem : ∀ v, ∃ y : Fin e → M.W, (∀ j : Fin e, y j ∈ el ((T.data.z v).step (T.R - j))) ∧
      act M.W (formMat (nodes K v) e) y = f := fun v => by
    obtain ⟨y, hy, h⟩ := iInf_le (fun v => (directSumSub fun j : Fin e =>
      (T.data.z v).step (T.data.R v - j)).map (formMat (T.data.g v) e)) v hf
    exact ⟨y, (mem_directSumSub _ _).1 hy, h⟩
  refine ⟨(mem_directSumSub _ _).2 fun i => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem 0
    rw [show nodes K 0 = 1 from rfl, formMat_one, act_one]
    exact hy i
  · obtain ⟨y, hy, rfl⟩ := mem 1
    rw [formMat_inf, show e - 1 - i = i.rev by rw [Fin.val_rev]; omega]
    exact hy i.rev
  · obtain ⟨y, hy, rfl⟩ := mem 2
    rw [PP.Sub.coe_comap, SetLike.mem_coe, Submodule.mem_comap, act_act, tay_mul_formMat, act_one]
    refine (mem_directSumSub _ _).2 fun j => ?_
    rw [P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact hy j

def col (s d : ℕ) : ℝ := lg (T.P (T.R - s)) - lg (Val T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem col_nonneg (s d : ℕ) : 0 ≤ T.col s d := sub_nonneg.2 (length_mono₂ (Val_le _ _))

def TripodDefect (e : ℕ) : ℝ := ∑ j ∈ Finset.range e, lg (T.x₁.step ((3 * T.R : ℕ) - j)) - lg (T.data.Gam e)

theorem Df_nonneg {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.TripodDefect e := by
  have := length_mono₂ (T.Gam_le e)
  rw [Sec_eq_bot fun i hi => T.A_inf_A' he hi, length_bot₂] at this
  exact sub_nonneg.2 (this.trans (Finset.sum_nonneg fun _ _ => length_nonneg₃ _))

theorem sum_col_le (t : ℕ) : ∑ s ∈ Finset.range t, T.col s (t - s) ≤ T.TripodDefect (2 * T.R + t) := by
  have h := (length_mono₂ (T.Gam_le (2 * T.R + t))).trans
    (length_tripodSections_le_sum T.A_mono T.A'_mono (fun i hi => T.A_inf_A' le_rfl hi) t T.R)
  simp only [col, Finset.sum_sub_distrib, TripodDefect, Finset.sum_range_add]
  refine sub_le_sub (le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => length_nonneg₃ _) (le_of_eq ?_)) h
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [P]
  congr 2
  push_cast
  ring

variable [Infinite K]

theorem sum_sum_length_eq {z : M.F} {ρ : ℕ} (hz : IsIntegerLabel z ρ) :
    ∑ e ∈ Finset.range (2 * ρ), ∑ j ∈ Finset.range (e + 1), lg (z.step (ρ - j)) =
      (nrm z ^ 2 + (2 * ρ + 1) * z.mean + ρ * (ρ + 1) * M.mass) / 2 := by
  let D : Data M 1 := ⟨fun _ => 1, fun _ => by simp, Subsingleton.pairwise, fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hp : ((1, 1) : K × K) ≠ 0 := by simp
  have hR : D.RR = ρ := by simp [Data.RR, D]
  have h := D.sum_length_sections hp
  simp only [D.length_Gamma_eq_sum_hnCurve_steps hp, hnCurve_fiber_one_node D _ hp, hR, Fin.sum_univ_one] at h
  exact h

theorem sum_Df {q : K × K} (hq : q ≠ 0) :
    ∑ e ∈ Finset.range (2 * (3 * T.R)), T.TripodDefect (e + 1) = (nrm T.x₁ ^ 2 - nrm (T.data.hn.fib q) ^ 2) / 2 := by
  have h := T.data.sum_length_sections hq
  have hm : ∑ v, (T.data.z v).mean = T.x₁.mean := by
    rw [Fin.sum_univ_three]
    exact (congrArg (· + T.x₁.mean) T.mean_add_mean).trans (zero_add _)
  rw [T.data_totalRange_eq, hm] at h
  simp only [TripodDefect, Finset.sum_sub_distrib]
  rw [h, sum_sum_length_eq (T.int₁.mono (by omega : T.R ≤ 3 * T.R))]
  ring

theorem exists_col {q : K × K} (hq : q ≠ 0) {s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.col (s₀ + a) (u + 1) ≤ (nrm T.x₁ ^ 2 - nrm (T.data.hn.fib q) ^ 2) / 2 := by
  refine exists_small T.col_nonneg hW hT ?_
  rw [← T.sum_Df hq, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun e he => T.Df_nonneg (Finset.mem_range.1 he)) ?_
  exact Finset.sum_le_sum fun t _ => T.sum_col_le (t + 1)

end TripodIntegerLabels
end AbcFoundations.JetTheory.TripodContact
