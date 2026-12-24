import Mathlib
import Conjectures.Goldbach.ChowlaReflectedExceptionalPairs
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

/-!
Single-point binary Goldbach-Chowla (Liouville): assembled from the verified modules
ChowlaReflectedExceptionalPairs and ChowlaTypicalLiouvilleCancellation via the machine-checked
reduction in research/reference-proofs/GoldbachChowlaSplit.lean (Moebius parts omitted).
-/

namespace BinaryChowlaLiouvilleAsm

private abbrev BinaryChowlaLiouville : Prop :=
  by
    classical
    exact ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        |∑ n ∈ Finset.Ioo 0 H,
          (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (H - n) : ℝ)| ≤
          C * (H : ℝ) / (Real.log (H : ℝ)) ^ (1 - ε)

private abbrev ReflectedExceptionalPairs : Prop :=
  by
    classical
    exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ k : ℕ, 1 ≤ k →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let hit := fun j n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
            p ∣ n
        let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
        (((Finset.Ioo 0 H).filter (fun n => ¬ typ n ∧ ¬ typ (H - n))).card : ℝ) ≤
          C * (H : ℝ) / L ^ (1 - ε)

private abbrev TypicalLiouvilleCancellation : Prop :=
  by
    classical
    exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 0 < A →
      ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let hit := fun j n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
            p ∣ n
        let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
        ∀ b : Bool,
          |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => typ (H - n) ∧ (b = true → ¬ typ n)),
            (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (H - n) : ℝ)| ≤
            C * (H : ℝ) / L ^ A

private lemma one_lt_log_of_four_le {H : ℕ} (hH : 4 ≤ H) : (1 : ℝ) < Real.log (H : ℝ) := by
  have hHreal : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hpos : (0 : ℝ) < (H : ℝ) := by linarith
  rw [Real.lt_log_iff_exp_lt hpos]
  linarith [Real.exp_one_lt_d9]

private lemma sum_Ioo_involution {H : ℕ} (f : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P n), f n * f (H - n)) =
      ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H - n)), f n * f (H - n) := by
  refine Finset.sum_bij (fun n _ => H - n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hn ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    simpa [Nat.sub_sub_self (le_of_lt hn.1.2)] using hn.2
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Ioo] at ha hb
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hm
    refine ⟨H - m, ?_, Nat.sub_sub_self (le_of_lt hm.1.2)⟩
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨by omega, by omega⟩, hm.2⟩
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hn
    rw [Nat.sub_sub_self (le_of_lt hn.1.2), mul_comm]

private lemma three_way_reflected_bound {H : ℕ} (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
    (P : ℕ → Prop) [DecidablePred P] {B₁ B₂ B₃ : ℝ}
    (h1 : |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H - n)), f n * f (H - n)| ≤ B₁)
    (h2 : |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H - n) ∧ ¬ P n), f n * f (H - n)| ≤ B₂)
    (h3 : (((Finset.Ioo 0 H).filter (fun n => ¬ P n ∧ ¬ P (H - n))).card : ℝ) ≤ B₃) :
    |∑ n ∈ Finset.Ioo 0 H, f n * f (H - n)| ≤ B₁ + B₂ + B₃ := by
  classical
  let I := Finset.Ioo 0 H
  have hsplit1 :
      (∑ n ∈ I, f n * f (H - n)) =
        (∑ n ∈ I.filter P, f n * f (H - n)) +
          ∑ n ∈ I.filter (fun n => ¬ P n), f n * f (H - n) :=
    (Finset.sum_filter_add_sum_filter_not I P (fun n => f n * f (H - n))).symm
  have hsplit2 :
      (∑ n ∈ I.filter (fun n => ¬ P n), f n * f (H - n)) =
        (∑ n ∈ (I.filter (fun n => ¬ P n)).filter (fun n => P (H - n)), f n * f (H - n)) +
          ∑ n ∈ (I.filter (fun n => ¬ P n)).filter (fun n => ¬ P (H - n)), f n * f (H - n) :=
    (Finset.sum_filter_add_sum_filter_not (I.filter (fun n => ¬ P n))
      (fun n => P (H - n)) (fun n => f n * f (H - n))).symm
  have hf2 :
      (I.filter (fun n => ¬ P n)).filter (fun n => P (H - n)) =
        I.filter (fun n => P (H - n) ∧ ¬ P n) := by
    ext n; simp only [Finset.mem_filter]; tauto
  have hf3 :
      (I.filter (fun n => ¬ P n)).filter (fun n => ¬ P (H - n)) =
        I.filter (fun n => ¬ P n ∧ ¬ P (H - n)) := by
    ext n; simp only [Finset.mem_filter]; tauto
  rw [hsplit1, hsplit2, hf2, hf3, sum_Ioo_involution f P]
  have hterm3 :
      |∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n)| ≤ B₃ := by
    calc
      |∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n)|
          ≤ ∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), |f n * f (H - n)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul]
            have h1' := hf n
            have h2' := hf (H - n)
            nlinarith [abs_nonneg (f n), abs_nonneg (f (H - n))]
      _ = ((I.filter (fun n => ¬ P n ∧ ¬ P (H - n))).card : ℝ) := by simp
      _ ≤ B₃ := h3
  calc
    |(∑ n ∈ I.filter (fun n => P (H - n)), f n * f (H - n)) +
        ((∑ n ∈ I.filter (fun n => P (H - n) ∧ ¬ P n), f n * f (H - n)) +
          ∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n))|
        ≤ |∑ n ∈ I.filter (fun n => P (H - n)), f n * f (H - n)| +
            |(∑ n ∈ I.filter (fun n => P (H - n) ∧ ¬ P n), f n * f (H - n)) +
              ∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n)| :=
          abs_add_le _ _
    _ ≤ |∑ n ∈ I.filter (fun n => P (H - n)), f n * f (H - n)| +
          (|∑ n ∈ I.filter (fun n => P (H - n) ∧ ¬ P n), f n * f (H - n)| +
            |∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n)|) := by
          gcongr; exact abs_add_le _ _
    _ ≤ B₁ + (B₂ + B₃) := by linarith
    _ = B₁ + B₂ + B₃ := by ring

private lemma div_log_le_div_log_rpow {H : ℕ} {C ε : ℝ}
    (hH : 4 ≤ H) (hC : 0 < C) (hε0 : 0 < ε) :
    C * (H : ℝ) / (Real.log (H : ℝ)) ^ (1 : ℝ) ≤
      C * (H : ℝ) / (Real.log (H : ℝ)) ^ (1 - ε) := by
  have hL : (1 : ℝ) < Real.log (H : ℝ) := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < Real.log (H : ℝ) := by linarith
  have hrpow_pos : (0 : ℝ) < (Real.log (H : ℝ)) ^ (1 - ε) := Real.rpow_pos_of_pos hLpos _
  have hrpow_le : (Real.log (H : ℝ)) ^ (1 - ε) ≤ (Real.log (H : ℝ)) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hL) (by linarith)
  have hnum : (0 : ℝ) ≤ C * (H : ℝ) := by positivity
  exact div_le_div_of_nonneg_left hnum hrpow_pos hrpow_le
private lemma abs_liouville_real_le_one (n : ℕ) : |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.liouville_apply hn]
    simp

theorem binary_chowla_liouville_of_split :
    ReflectedExceptionalPairs → TypicalLiouvilleCancellation → BinaryChowlaLiouville := by
  classical
  intro hexc htyp ε hε0 hε1
  obtain ⟨k, hk, C₁, hC₁, H₁, hH₁, hbound₁⟩ := htyp ε hε0 hε1 1 zero_lt_one
  obtain ⟨C₂, hC₂, H₂, hH₂, hbound₂⟩ := hexc ε hε0 hε1 k hk
  refine ⟨2 * C₁ + C₂, by linarith, max H₁ H₂, le_trans hH₁ (le_max_left _ _), ?_⟩
  intro H hH heven
  have hH_ge4 : 4 ≤ H := le_trans (le_trans hH₁ (le_max_left _ _)) hH
  have h1_all := hbound₁ H (le_trans (le_max_left _ _) hH) heven
  have h2_exc := hbound₂ H (le_trans (le_max_right _ _) hH) heven
  let L := Real.log (H : ℝ)
  let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
  let hit := fun j n : ℕ =>
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
      Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
      p ∣ n
  let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
  have hb_false :
      |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => typ (H - n)),
        (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (H - n) : ℝ)| ≤
        C₁ * (H : ℝ) / L ^ (1 - ε) := by
    have hraw := h1_all false
    have hfilt :
        (Finset.Ioo 0 H).filter (fun n => typ (H - n) ∧ (false = true → ¬ typ n)) =
          (Finset.Ioo 0 H).filter (fun n => typ (H - n)) := by
      ext n; simp
    rw [hfilt] at hraw
    exact le_trans hraw (div_log_le_div_log_rpow hH_ge4 hC₁ hε0)
  have hb_true :
      |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => typ (H - n) ∧ ¬ typ n),
        (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (H - n) : ℝ)| ≤
        C₁ * (H : ℝ) / L ^ (1 - ε) := by
    have hraw := h1_all true
    have hfilt :
        (Finset.Ioo 0 H).filter (fun n => typ (H - n) ∧ (true = true → ¬ typ n)) =
          (Finset.Ioo 0 H).filter (fun n => typ (H - n) ∧ ¬ typ n) := by
      ext n; simp
    rw [hfilt] at hraw
    exact le_trans hraw (div_log_le_div_log_rpow hH_ge4 hC₁ hε0)
  have hmain := three_way_reflected_bound (fun n => (ArithmeticFunction.liouville n : ℝ))
    abs_liouville_real_le_one typ hb_false hb_true h2_exc
  calc
    |∑ n ∈ Finset.Ioo 0 H,
        (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (H - n) : ℝ)|
        ≤ C₁ * (H : ℝ) / L ^ (1 - ε) + C₁ * (H : ℝ) / L ^ (1 - ε) +
            C₂ * (H : ℝ) / L ^ (1 - ε) := hmain
    _ = (2 * C₁ + C₂) * (H : ℝ) / L ^ (1 - ε) := by ring


end BinaryChowlaLiouvilleAsm

theorem Conjectures.Goldbach.BinaryChowlaLiouville : (by
  classical
  exact ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      |∑ n ∈ Finset.Ioo 0 H,
        (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (H - n) : ℝ)| ≤
        C * (H : ℝ) / (Real.log (H : ℝ)) ^ (1 - ε)) :=
  BinaryChowlaLiouvilleAsm.binary_chowla_liouville_of_split
    Conjectures.Goldbach.ChowlaReflectedExceptionalPairs
    Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
