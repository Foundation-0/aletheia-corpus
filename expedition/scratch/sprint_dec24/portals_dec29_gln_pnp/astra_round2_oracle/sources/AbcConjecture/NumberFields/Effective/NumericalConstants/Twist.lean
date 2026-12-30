module

public import AbcConjecture.Foundations.Places.FiltrationHeights
public import AbcConjecture.Foundations.Places.TwistBound
public import AbcConjecture.Foundations.Places.TwistBound.GridBound
public import AbcConjecture.NumberFields.Effective.NumericalConstants.ReductionLaws

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace TwistBound
private theorem sum_le_of_choice {β B a ϱ ε t : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (hϱ : 0 < ϱ) (hε : 0 ≤ ε) {Λ : ℝ} (hΛ : Λ = 2 * β * a / ϱ) (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have β0 : 0 < β := one_pos.trans_le hβ
  have Λ0 : 0 < Λ := by rw [hΛ]; positivity
  have hs : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (by positivity)
  have s0 := Real.sqrt_nonneg (ε / Λ)
  set s := √(ε / Λ)
  have gain : B * a * t ≤ β ^ 2 * a * (2 * a / Λ + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * a * t) ^ 2 = B ^ 2 * a ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * a ^ 2 * (B * (2 * a / Λ + 8 * s) ^ 2) := by gcongr
      _ = B ^ 3 * (a * (2 * a / Λ + 8 * s)) ^ 2 := by ring
      _ = _ := by rw [← hB]; ring
  have first : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by rw [hΛ]; field_simp
  have second : β ^ 2 * a * (2 * a / Λ) = β * a * ϱ := by rw [hΛ]; field_simp
  have third : β ^ 2 * a * (8 * s) ≤ β * a * ϱ + 8 * (β ^ 2 * ε) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (β ^ 2 * a * (8 * s)) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, mul_pow 8, hs, hΛ]; field_simp; ring
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have : ε ≤ β ^ 2 * ε := le_mul_of_one_le_left hε (one_le_pow₀ hβ)
  linarith

private theorem log_mesh_le {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have one : 1 ≤ B * a ^ 2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ ha)
  have low : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have high : (⌈2 * B * a ^ 2⌉₊ : ℝ) ≤ 3 * (B * a ^ 2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B * a ^ 2 by positivity)]
  have t0 : 0 ≤ R * B * a := by positivity
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by positivity) (by linarith)) ?_
  calc 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 2 * R * (3 * (B * a ^ 2)) := by gcongr
    _ = 6 * (R * B * a ^ 2) * 1 := by ring
    _ ≤ 6 * (R * B * a ^ 2) * (R * B) := by gcongr; exact one_le_mul_of_one_le_of_one_le hR hB
    _ = 6 * (R * B * a) ^ 2 := by ring
    _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4]

private theorem mesh_of_intLab {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {y : M.F} {R N : ℕ} (hN : 0 < N)
    (h : HarderNarasimhan.IsIntegerLabel y R) : Mesh y (N : ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (mesh_iff_intLab.2 h).2⟩
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have same : ⌈(⌈a * N⌉ : ℝ) / N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ N0, ← Int.cast_natCast, ← Int.cast_mul, Int.cast_le, Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ N0]
  rw [h.1 a, h.1 (_ * _), div_inv_eq_mul, inv_mul_eq_div, same]

variable {A : Arith} (d : Degree A) (ν : A.Twist) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y : A.M.F}

private theorem bound_large [NeZero B] {I : Fin B → Finset Name} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ stab (fine (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (size_le : ∀ i, size ν c i ≤ a)
    {C β : ℝ} (hC : d.BoxLaw C) (C0 : 0 ≤ C) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (βB : β ≤ B) (ha : 1 ≤ a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (fy : A.Fin' y) (hy : HarderNarasimhan.IsIntegerLabel y R) :
    -d.Dnu ν y ≤ 3 * β * a * nrm y.ctr + (18 * C + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have B1 : (1 : ℝ) ≤ B := hβ.trans βB
  have logN := log_mesh_le hR B1 ha
  have half : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have leN : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have hN : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * B * a ^ 2⌉₊
  set L := Real.log (2 + R * B * a)
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have range : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by push_cast; field_simp
  have y0 := nrm_nonneg y.ctr
  set ϱ := nrm y.ctr + a⁻¹ with hϱ
  have aϱ : a * ϱ = a * nrm y.ctr + 1 := by rw [hϱ]; field_simp
  have ϱ0 : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have Λ0 : 0 < Λ := by positivity
  have ΛN : Λ * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), hΛ, div_le_iff₀ ϱ0]
    calc 2 * β * a = 2 * β * a * 1 := by ring
      _ ≤ 2 * B * a * (a * ϱ) := by gcongr; rw [aϱ]; exact le_add_of_nonneg_left (by positivity)
      _ = 2 * B * a ^ 2 * ϱ := by ring
      _ ≤ N * ϱ := by gcongr
  obtain ⟨t, ht, le⟩ := exists_bound d ν c hI fixed size_le (z := y) (ε := (2 * C + 3) * R * L) (r := R * N) hC
    (δ := (N : ℝ)⁻¹) (by positivity) Λ0 (by positivity) (by rw [range]; exact (inv_le_one_of_one_le₀ N1).trans hR)
    (by
      rw [range, div_inv_eq_mul]
      have := mul_le_mul_of_nonneg_left logN (show 0 ≤ C * R by positivity)
      have := mul_le_mul_of_nonneg_left ΛN (show (0 : ℝ) ≤ R by positivity)
      have := mul_le_mul_of_nonneg_left half (show (0 : ℝ) ≤ R by positivity)
      linarith)
    ⟨fy, by rw [range]; exact mesh_of_intLab hN hy⟩
  have total := sum_le_of_choice hβ hB (by positivity) ϱ0 (by positivity) hΛ ht
  have penalty : Λ / 2 * nrm y.ctr ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have rest : β * 1 * 1 * (1 / 2) ≤ β * β * R * L := by gcongr
  have split : β * (a * ϱ) = β * (a * nrm y.ctr + 1) := by rw [aϱ]
  linarith

private theorem bound_small [NeZero B] (size_le : ∀ i, size ν c i ≤ a) {R : ℕ} (small : a ≤ 1 ∨ R = 0)
    (fy : A.Fin' y) (hy : HarderNarasimhan.IsIntegerLabel y R) : -d.Dnu ν y ≤ B * R := by
  have a0 : 0 ≤ a := (size_nonneg ν c 0).trans (size_le 0)
  have le := neg_Dnu_part_le d ν c size_le .univ fy
  have range := norm_ctr_le_of_mesh (mass_one A) R.cast_nonneg (mesh_iff_intLab.2 hy)
  rw [part_univ] at le
  refine le.trans ((mul_le_mul_of_nonneg_left range (by positivity)).trans ?_)
  rcases small with h | rfl
  · calc B * a * R ≤ B * 1 * R := by gcongr
      _ = B * R := by ring
  · simp

private theorem bound [NeZero B] {I : Fin B → Finset Name} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ stab (fine (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (size_le : ∀ i, size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.BoxLaw C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (fy : A.Fin' y)
    (hy : HarderNarasimhan.IsIntegerLabel y R) : -d.Dnu ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * nrm y.ctr + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
  have a0 : 0 ≤ a := (size_nonneg ν c 0).trans (size_le 0)
  have B1 : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.one_le
  have hβ : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow B1 (by norm_num)
  have βB : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1 (by norm_num : 3 / 4 ≤ (1 : ℝ))
  have Bβ : B ≤ (B : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have two : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg]; norm_num
  have four : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = B ^ 3 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg, ← Real.rpow_natCast]; norm_num
  have half : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have y0 := nrm_nonneg y.ctr
  have C2 : 2 ≤ C := by linarith
  rw [two] at Bβ ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  by_cases small : a ≤ 1 ∨ R = 0
  · calc -d.Dnu ν y ≤ B * R := bound_small d ν c size_le small fy hy
      _ = 2 * B * R * (1 / 2) := by ring
      _ ≤ C * β ^ 2 * R * Real.log (2 + R * B * a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at small
    refine (bound_large d ν c hI fixed size_le hC₀ C0 hβ four βB small.1.le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 small.2) fy hy).trans ?_
    gcongr
    norm_num
end TwistBound

namespace Degree
variable {A : Arith} (d : Degree A)

theorem _root_.AbcNumberFields.E.Numerals.twistGainLaw_of {C₀ C : ℝ} (box : d.BoxLaw C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) : d.TwistGainLaw C := by
  intro B I g ν c a hI fixed size_le y R fy hy
  have : NeZero B := ⟨(c ⟨2, Nat.prime_two⟩).pos.ne'⟩
  rw [← TwistBound.Dnu_move d ν g⁻¹ fy, ← TwistBound.norm_centered_move g⁻¹ y]
  refine TwistBound.bound d _ c hI (fun ℓ hℓ h hh => ?_) (fun i => (TwistBound.size_move ν c g⁻¹ i).trans_le (size_le i)) box C0 hC
    (fy.mv g⁻¹) (mesh_iff_intLab.1 (TwistBound.mesh_mv g⁻¹ (mesh_iff_intLab.2 hy)))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, fixed ℓ hℓ h hh]


theorem _root_.AbcNumberFields.E.Numerals.twistGainLaw_ge {C : ℝ} (hC : 18 * 96 + 33 ≤ C) : d.TwistGainLaw C :=
  AbcNumberFields.E.Numerals.twistGainLaw_of d (box := AbcNumberFields.E.Numerals.boxLaw_ge d (le_refl (96 : ℝ))) (C0 := by norm_num) hC

end Degree
end AbcFoundations
