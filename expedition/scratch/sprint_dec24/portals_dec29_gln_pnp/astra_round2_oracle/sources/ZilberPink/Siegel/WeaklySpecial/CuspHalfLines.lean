import Mathlib
import ZilberPink.Siegel.SiegelMethodStatements
import ZilberPink.Siegel.WeaklySpecial.CuspHalfLines.PreimageDistance
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix Complex

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {g : ℕ}

private lemma abs_inv_apply_le {y : Matrix (Fin g) (Fin g) ℝ} {c : ℝ} (hc : 0 < c) (hy : y.PosDef)
    (h : ∀ m : Fin g → ℝ, c * ∑ i, m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m) (i j : Fin g) : |y⁻¹ i j| ≤ 1 / c := by
  have hu : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det y).mp hy.isUnit
  set w : Fin g → ℝ := fun k => y⁻¹ k j with hw
  have hyw : y *ᵥ w = Pi.single j 1 := by
    ext k
    have := congrFun (congrFun (Matrix.mul_nonsing_inv y hu) k) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Matrix.mulVec, dotProduct, hw, this, Pi.single_apply]
  have hq : w ⬝ᵥ y *ᵥ w = w j := by rw [hyw, dotProduct_single, mul_one]
  have hN := h w
  rw [hq] at hN
  set N := ∑ k, w k ^ 2 with hNdef
  have hk : ∀ k, w k ^ 2 ≤ N := fun k =>
    Finset.single_le_sum (f := fun k => w k ^ 2) (fun k _ => sq_nonneg (w k)) (Finset.mem_univ k)
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun k _ => sq_nonneg (w k)
  have h1 : c ^ 2 * N ≤ 1 := by
    rcases eq_or_lt_of_le hN0 with h0 | hpos
    · rw [← h0]; norm_num
    · have hsq : (c * N) ^ 2 ≤ N :=
        (pow_le_pow_left₀ (by positivity) hN 2).trans (hk j)
      have : c ^ 2 * N * N ≤ 1 * N := by nlinarith
      exact le_of_mul_le_mul_right this hpos
  have h2 : (c * |w i|) ^ 2 ≤ 1 := by
    rw [mul_pow, sq_abs]
    exact (mul_le_mul_of_nonneg_left (hk i) (sq_nonneg c)).trans h1
  have h3 : c * |w i| ≤ 1 := by nlinarith [abs_nonneg (w i), hc]
  show |w i| ≤ 1 / c
  rw [le_div_iff₀ hc]
  linarith [mul_comm c |w i|]

private lemma abs_mul_apply_le {A B : Matrix (Fin g) (Fin g) ℝ} {α β : ℝ}
    (hA : ∀ i j, |A i j| ≤ α) (hB : ∀ i j, |B i j| ≤ β) (i j : Fin g) :
    |(A * B) i j| ≤ g * (α * β) := by
  rw [Matrix.mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin g, α * β := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hA i k))
    _ = g * (α * β) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma norm_complexStructure_add_nil_le (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, ∀ τ : Pt g, Reduced c τ → ‖cx τ + nil (τ.map im)‖ ≤ K := by
  set β : ℝ := 1 / 2 + 1 / c ^ 2 with hβ
  have hβ0 : 0 ≤ β := by positivity
  refine ⟨β + g * β ^ 2 + g ^ 2 * β ^ 3, fun τ hτ => ?_⟩
  obtain ⟨hs, hdiag, -, hq, hre⟩ := hτ
  have hxb : ∀ i j, |(τ.map re) i j| ≤ β := fun i j => by
    have h1 := hre i j
    have h2 : 0 ≤ 1 / c ^ 2 := by positivity
    simp only [Matrix.map_apply]
    linarith
  have hyb : ∀ i j, |(τ.map im)⁻¹ i j| ≤ β := fun i j => by
    have h := abs_inv_apply_le (c := c ^ 2) (by positivity) hs.2 (fun m => by
      have h1 : c * ∑ i, m i ^ 2 ≤ ∑ i, (τ i i).im * m i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)
      calc c ^ 2 * ∑ i, m i ^ 2 = c * (c * ∑ i, m i ^ 2) := by ring
        _ ≤ c * ∑ i, (τ i i).im * m i ^ 2 := mul_le_mul_of_nonneg_left h1 hc.le
        _ ≤ _ := hq m) i j
    have : (0 : ℝ) ≤ 1 / 2 := by norm_num
    linarith
  have hmat : cx τ + nil (τ.map im) = fromBlocks (τ.map re * (τ.map im)⁻¹)
      (-(τ.map re * (τ.map im)⁻¹ * τ.map re)) (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) := by
    simp only [cx, nil, fromBlocks_add]
    congr 1 <;> abel
  have hxy := abs_mul_apply_le hxb hyb
  have hyx := abs_mul_apply_le hyb hxb
  have hxyx := abs_mul_apply_le hxy hxb
  have e2 : 0 ≤ (g : ℝ) * β ^ 2 := by positivity
  have e3 : 0 ≤ (g : ℝ) ^ 2 * β ^ 3 := by positivity
  rw [hmat, Matrix.norm_le_iff (by positivity)]
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Real.norm_eq_abs, Matrix.neg_apply, abs_neg]
  · linarith [hxy i j, show (g : ℝ) * (β * β) = g * β ^ 2 by ring]
  · linarith [hxyx i j, show (g : ℝ) * (g * (β * β) * β) = g ^ 2 * β ^ 3 by ring]
  · linarith [hyb i j]
  · linarith [hyx i j, show (g : ℝ) * (β * β) = g * β ^ 2 by ring]

private lemma abs_quad_le (A : Matrix (Fin g) (Fin g) ℝ) (w m : Fin g → ℝ) {κ : ℝ}
    (h₁ : ∀ i j, |A i j| ≤ κ * w i) (h₂ : ∀ i j, |A i j| ≤ κ * w j) :
    |m ⬝ᵥ A *ᵥ m| ≤ κ * g * ∑ i, w i * m i ^ 2 := by
  have hterm : ∀ i j, |m i * (A i j * m j)| ≤ κ / 2 * (w i * m i ^ 2) + κ / 2 * (w j * m j ^ 2) := by
    intro i j
    rw [abs_mul, abs_mul]
    have h2 : 2 * (|m i| * |m j|) ≤ m i ^ 2 + m j ^ 2 := by
      nlinarith [sq_nonneg (|m i| - |m j|), sq_abs (m i), sq_abs (m j)]
    have hA := abs_nonneg (A i j)
    have e1 := mul_le_mul_of_nonneg_left h2 hA
    have e2 := mul_le_mul_of_nonneg_right (h₁ i j) (sq_nonneg (m i))
    have e3 := mul_le_mul_of_nonneg_right (h₂ i j) (sq_nonneg (m j))
    nlinarith
  calc |m ⬝ᵥ A *ᵥ m| = |∑ i, ∑ j, m i * (A i j * m j)| := by
        simp [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, |m i * (A i j * m j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, (κ / 2 * (w i * m i ^ 2) + κ / 2 * (w j * m j ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = κ * g * ∑ i, w i * m i ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring


private lemma reduced_shift {c δ η b : ℝ} {τ : Pt g} {S : Matrix (Fin g) (Fin g) ℝ}
    {I : Finset (Fin g)} (hc : 0 < c) (hc1 : c ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (hδg : δ * g ≤ c / 4) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 4) (hηg : η * (2 * g) ≤ c ^ 2 / 2)
    (hτ : Reduced c τ) (hI : ∀ i ∈ I, b ≤ (τ i i).im)
    (hS : S.IsSymm) (hSI : ∀ i j, i ∉ I ∨ j ∉ I → S i j = 0)
    (hSy : ∀ i ∈ I, ∀ j ∈ I, |S i j - (τ i j).im| ≤ δ * b) (z : ℂ) (hz : -η ≤ z.im) :
    ∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧
      Reduced (c / 8) (τ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ)) := by
  obtain ⟨⟨hsym, -⟩, hdiag, hoff, hquad, -⟩ := hτ
  set t := z.im with ht
  let B : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j => -round ((τ i j).re + z.re * S i j)
  have hB : B.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp [B, hsym.apply i j, hS.apply i j]
  refine ⟨B, hB, ?_⟩
  set τ' := τ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ) with hτ'
  have him : ∀ i j, (τ' i j).im = (τ i j).im + t * S i j := by
    intro i j; simp [τ', B, ht]
  have hre : ∀ i j, (τ' i j).re = (τ i j).re + z.re * S i j - round ((τ i j).re + z.re * S i j) := by
    intro i j; simp [τ', B]; ring
  have hsym' : τ'.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp [τ', B, hsym.apply i j, hS.apply i j]
  have hy0 : ∀ i, 0 ≤ (τ i i).im := fun i => hc.le.trans (hdiag i)
  have hSii : ∀ i, (1 - δ) * (if i ∈ I then (τ i i).im else 0) ≤ S i i ∧
      S i i ≤ (1 + δ) * (if i ∈ I then (τ i i).im else 0) := by
    intro i
    by_cases hi : i ∈ I
    · have h1 := abs_le.mp (hSy i hi i hi)
      have h2 := mul_le_mul_of_nonneg_left (hI i hi) hδ
      simp only [hi, ite_true]
      constructor <;> nlinarith [h1.1, h1.2]
    · simp [hi, hSI i i (Or.inl hi)]
  have hSii0 : ∀ i, 0 ≤ S i i := fun i => by
    have := (hSii i).1
    have : 0 ≤ (1 - δ) * (if i ∈ I then (τ i i).im else 0) :=
      mul_nonneg (by linarith) (by split_ifs <;> simp [hy0])
    linarith
  have hcS : ∀ i j, c * |S i j| ≤ 2 * (τ i i).im := by
    intro i j
    by_cases hij : i ∈ I ∧ j ∈ I
    · have h1 : |S i j| ≤ |(τ i j).im| + δ * b := by
        have := hSy i hij.1 j hij.2
        calc |S i j| = |(S i j - (τ i j).im) + (τ i j).im| := by ring_nf
          _ ≤ |S i j - (τ i j).im| + |(τ i j).im| := abs_add_le _ _
          _ ≤ _ := by linarith
      have h2 := mul_le_mul_of_nonneg_left (hI i hij.1) hδ
      have h3 := hoff i j
      have h4 : c * (δ * b) ≤ (τ i i).im := by
        have : c * δ ≤ 1 := by nlinarith
        have hb : 0 ≤ δ * b := by
          by_cases hb : 0 ≤ b
          · positivity
          · nlinarith [abs_nonneg (S i j - (τ i j).im), hSy i hij.1 j hij.2]
        nlinarith [hy0 i]
      nlinarith
    · rw [not_and_or] at hij
      rw [hSI i j hij, abs_zero, mul_zero]
      linarith [hy0 i]
  have hdiag' : ∀ i, (τ i i).im / 2 ≤ (τ' i i).im := by
    intro i
    rw [him]
    have h1 := (hSii i).2
    have h2 : S i i ≤ (5 / 4) * (τ i i).im := by
      by_cases hi : i ∈ I
      · simp only [hi, ite_true] at h1; nlinarith [hy0 i]
      · simp only [hi, ite_false, mul_zero] at h1; linarith [hy0 i]
    nlinarith [mul_le_mul_of_nonneg_right (show -(1 / 4 : ℝ) ≤ t by linarith) (hSii0 i), hy0 i]
  have hpos' : ∀ i, c / 8 ≤ (τ' i i).im := fun i => by linarith [hdiag' i, hdiag i]
  have hmat : τ'.map im = τ.map im + t • S := by
    ext i j; simp [him]
  have hq : ∀ m : Fin g → ℝ, c / 8 * ∑ i, (τ' i i).im * m i ^ 2 ≤ m ⬝ᵥ τ'.map im *ᵥ m := by
    intro m
    set w : Fin g → ℝ := fun i => if i ∈ I then (τ i i).im else 0 with hw
    set mI : Fin g → ℝ := fun i => if i ∈ I then m i else 0 with hmI
    set Q := ∑ i, (τ i i).im * m i ^ 2 with hQ
    set QI := ∑ i, w i * m i ^ 2 with hQI
    set D := ∑ i, S i i * m i ^ 2 with hD
    let Y : Matrix (Fin g) (Fin g) ℝ := Matrix.of fun i j => if i ∈ I ∧ j ∈ I then (τ i j).im else 0
    have hw0 : ∀ i, 0 ≤ w i := fun i => by simp only [hw]; split_ifs <;> simp [hy0]
    have hwy : ∀ i, w i ≤ (τ i i).im := fun i => by simp only [hw]; split_ifs <;> simp [hy0]
    have hQI0 : 0 ≤ QI := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _)
    have hQIQ : QI ≤ Q := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hwy i) (sq_nonneg _)
    have hDlo : (1 - δ) * QI ≤ D := by
      rw [hQI, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hSii i).1 (sq_nonneg _)
    have hDhi : D ≤ (1 + δ) * QI := by
      rw [hQI, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hSii i).2 (sq_nonneg _)
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => mul_nonneg (hSii0 i) (sq_nonneg _)
    have hdsum : ∑ i, (τ' i i).im * m i ^ 2 = Q + t * D := by
      simp only [him, hQ, hD, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have hsplit : m ⬝ᵥ τ'.map im *ᵥ m = m ⬝ᵥ τ.map im *ᵥ m + t * (m ⬝ᵥ S *ᵥ m) := by
      rw [hmat, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hSY : m ⬝ᵥ S *ᵥ m = mI ⬝ᵥ τ.map im *ᵥ mI + m ⬝ᵥ (S - Y) *ᵥ m := by
      have : m ⬝ᵥ Y *ᵥ m = mI ⬝ᵥ τ.map im *ᵥ mI := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [Y, hmI, hi, hj]
      rw [← this, sub_mulVec, dotProduct_sub]; ring
    have hyI : c * QI ≤ mI ⬝ᵥ τ.map im *ᵥ mI := by
      have := hquad mI
      have e : ∑ i, (τ i i).im * mI i ^ 2 = QI := Finset.sum_congr rfl fun i _ => by
        by_cases hi : i ∈ I <;> simp [hw, hmI, hi]
      rwa [e] at this
    have hE : |m ⬝ᵥ (S - Y) *ᵥ m| ≤ δ * g * QI := by
      have hEij : ∀ i j, |(S - Y) i j| ≤ δ * w i ∧ |(S - Y) i j| ≤ δ * w j := by
        intro i j
        by_cases hij : i ∈ I ∧ j ∈ I
        · have h1 := hSy i hij.1 j hij.2
          have eY : (S - Y) i j = S i j - (τ i j).im := by simp [Y, hij.1, hij.2]
          have ewi : w i = (τ i i).im := by simp [hw, hij.1]
          have ewj : w j = (τ j j).im := by simp [hw, hij.2]
          rw [eY, ewi, ewj]
          exact ⟨h1.trans (mul_le_mul_of_nonneg_left (hI i hij.1) hδ),
            h1.trans (mul_le_mul_of_nonneg_left (hI j hij.2) hδ)⟩
        · have h0 := hSI i j (not_and_or.mp hij)
          have eY : (S - Y) i j = 0 := by simp [Y, hij, h0]
          rw [eY, abs_zero]
          exact ⟨mul_nonneg hδ (hw0 i), mul_nonneg hδ (hw0 j)⟩
      exact abs_quad_le (S - Y) w m (fun i j => (hEij i j).1) (fun i j => (hEij i j).2)
    have hSq : |m ⬝ᵥ S *ᵥ m| ≤ 2 / c * g * Q := by
      have h1 : ∀ i j, |S i j| ≤ 2 / c * (τ i i).im := fun i j => by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith [hcS i j]
      refine abs_quad_le S (fun i => (τ i i).im) m h1 fun i j => ?_
      rw [← hS.apply i j]; exact h1 j i
    have hy := hquad m
    rw [hdsum, hsplit]
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => mul_nonneg (hy0 i) (sq_nonneg _)
    have hδQ : δ * g * QI ≤ c / 4 * QI := mul_le_mul_of_nonneg_right hδg hQI0
    rcases le_or_gt 0 t with h0 | h0
    · have hSlow : 3 * c / 4 * QI ≤ m ⬝ᵥ S *ᵥ m := by
        rw [hSY]; linarith [neg_abs_le (m ⬝ᵥ (S - Y) *ᵥ m)]
      have e1 := mul_le_mul_of_nonneg_left hSlow h0
      have e2 := mul_le_mul_of_nonneg_left hDhi h0
      have e3 : 0 ≤ t * QI := mul_nonneg h0 hQI0
      have f1 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ c / 8 by positivity)
      have f2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ1 e3) hc.le
      have f3 : 0 ≤ c * Q := mul_nonneg hc.le hQ0
      have f4 : 0 ≤ c * (t * QI) := mul_nonneg hc.le e3
      nlinarith
    · have e1 : -(η * |m ⬝ᵥ S *ᵥ m|) ≤ t * (m ⬝ᵥ S *ᵥ m) := by
        have : |t| ≤ η := by rw [abs_of_neg h0]; linarith
        have := mul_le_mul_of_nonneg_right this (abs_nonneg (m ⬝ᵥ S *ᵥ m))
        rw [← abs_mul] at this
        linarith [neg_abs_le (t * (m ⬝ᵥ S *ᵥ m))]
      have e2 : η * |m ⬝ᵥ S *ᵥ m| ≤ c / 2 * Q := by
        calc η * |m ⬝ᵥ S *ᵥ m| ≤ η * (2 / c * g * Q) := mul_le_mul_of_nonneg_left hSq hη
          _ = (η * (2 * g)) / c * Q := by ring
          _ ≤ (c ^ 2 / 2) / c * Q := by gcongr
          _ = c / 2 * Q := by field_simp
      have e3 : t * D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0.le hD0
      nlinarith
  refine ⟨⟨hsym', ?_⟩, hpos', ?_, hq, ?_⟩
  ·
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
    · refine Matrix.IsHermitian.ext fun i j => ?_
      simp [him, hsym.apply i j, hS.apply i j]
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      have hpos : 0 < ∑ i, (τ' i i).im * x i ^ 2 :=
        Finset.sum_pos' (fun i _ => mul_nonneg (by linarith [hpos' i]) (sq_nonneg _))
          ⟨k, Finset.mem_univ _, mul_pos (by linarith [hpos' k])
            (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk)))⟩
      have := hq x
      simp only [star_trivial]
      nlinarith
  · intro i j
    rw [him i j, him i i]
    by_cases hi : i ∈ I
    · have hSii' := (hSii i).1
      simp only [hi, ite_true] at hSii'
      have habs : |(τ i j).im + t * S i j| ≤ |(τ i j).im| + |t| * |S i j| := by
        rw [← abs_mul]; exact abs_add_le _ _
      have h1 := mul_le_mul_of_nonneg_left (hcS i j) (abs_nonneg t)
      have h2 := hoff i j
      have h3 : c / 8 * |(τ i j).im + t * S i j| ≤ (τ i i).im / 8 + |t| * (τ i i).im / 4 := by
        nlinarith [abs_nonneg (S i j)]
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at h3
        have f1 := mul_le_mul_of_nonneg_left hSii' h0
        have f2 := mul_le_mul_of_nonneg_right hδ1 (mul_nonneg h0 (hy0 i))
        nlinarith [hy0 i, mul_nonneg h0 (hy0 i)]
      · rw [abs_of_neg h0] at h3
        have := hdiag' i
        rw [him] at this
        nlinarith [hy0 i]
    · rw [hSI i j (Or.inl hi), hSI i i (Or.inl hi), mul_zero, add_zero, add_zero]
      have := hoff i j
      nlinarith [abs_nonneg (τ i j).im]
  · intro i j
    rw [hre]
    have := abs_sub_round ((τ i j).re + z.re * S i j)
    exact this

private lemma exists_gap (d : Fin g → ℝ) {R₀ C : ℝ} (hR₀ : 0 < R₀) (hC : 1 < C) :
    ∃ j ≤ g, ∀ i, d i < R₀ * C ^ j ∨ R₀ * C ^ (j + 1) ≤ d i := by
  by_contra h
  push Not at h
  choose f hf using fun j : Fin (g + 1) => h j (Nat.lt_succ_iff.mp j.isLt)
  have hne : ∀ j k : Fin (g + 1), j < k → f j ≠ f k := by
    intro j k hjk hfe
    have h1 := (hf j).2
    have h2 := (hf k).1
    rw [hfe] at h1
    have : R₀ * C ^ ((j : ℕ) + 1) ≤ R₀ * C ^ (k : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC.le (Nat.succ_le_of_lt hjk)) hR₀.le
    linarith
  have hinj : Function.Injective f := by
    intro j k hjk
    by_contra hjk'
    rcases lt_or_gt_of_ne hjk' with hlt | hlt
    · exact hne j k hlt hjk
    · exact hne k j hlt hjk.symm
  have := Fintype.card_le_of_injective f hinj
  simp at this

private lemma norm_nil_le (S : Matrix (Fin g) (Fin g) ℝ) : ‖nil S‖ ≤ ‖S‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).2 fun i j => ?_
  rcases i with i | i <;> rcases j with j | j
  · simp [nil]
  · exact Matrix.norm_entry_le_entrywise_sup_norm S
  · simp [nil]
  · simp [nil]

private def blockIm (I : Finset (Fin g)) (τ : Pt g) : Matrix (Fin g) (Fin g) ℝ :=
  Matrix.of fun i j => if i ∈ I ∧ j ∈ I then (τ i j).im else 0

private lemma blockIm_isSymm {c : ℝ} {τ : Pt g} (I : Finset (Fin g)) (hτ : Reduced c τ) :
    (blockIm I τ).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [blockIm, Matrix.of_apply, hτ.1.1.apply i j, and_comm]

private lemma blockIm_of_not {I : Finset (Fin g)} {τ : Pt g} (i j : Fin g) (h : i ∉ I ∨ j ∉ I) :
    blockIm I τ i j = 0 := by
  simp only [blockIm, Matrix.of_apply]
  split_ifs with h'
  · tauto
  · rfl

private lemma norm_im_sub_blockIm_le {c a : ℝ} {τ : Pt g} {I : Finset (Fin g)} (hc : 0 < c)
    (ha : 0 ≤ a) (hτ : Reduced c τ) (hsmall : ∀ i ∉ I, (τ i i).im < a) :
    ‖τ.map im - blockIm I τ‖ ≤ a / c := by
  refine (Matrix.norm_le_iff (by positivity)).2 fun i j => ?_
  rw [Real.norm_eq_abs, le_div_iff₀ hc]
  simp only [blockIm, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs with h
  · simp only [sub_self, abs_zero, zero_mul]
    exact ha
  · rw [sub_zero]
    rcases not_and_or.1 h with hi | hj
    · have h1 := hτ.2.2.1 i j
      have h2 := hsmall i hi
      linarith [mul_comm c |(τ i j).im|]
    · have h1 := hτ.2.2.1 j i
      have h2 := hsmall j hj
      rw [show (τ j i).im = (τ i j).im by rw [hτ.1.1.apply i j]] at h1
      linarith [mul_comm c |(τ i j).im|]

private lemma trace_bound {δ a b : ℝ} {τ : Pt g} {S : Matrix (Fin g) (Fin g) ℝ}
    {I : Finset (Fin g)} {i₁ : Fin g} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (ha : 0 ≤ a)
    (hgab : g * a ≤ b) (hI : ∀ i ∈ I, b ≤ (τ i i).im)
    (hsmall : ∀ i ∉ I, (τ i i).im < a) (hi₁ : i₁ ∈ I) (hSI : ∀ i j, i ∉ I ∨ j ∉ I → S i j = 0)
    (hSy : ∀ i ∈ I, ∀ j ∈ I, |S i j - (τ i j).im| ≤ δ * b) :
    3 * trIm τ ≤ 8 * S.trace := by
  have hb0 : 0 ≤ b := le_trans (mul_nonneg (Nat.cast_nonneg g) ha) hgab
  set w : Fin g → ℝ := fun i => if i ∈ I then (τ i i).im else 0 with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    simp only [hw]
    split_ifs with hi
    · linarith [hI i hi]
    · rfl
  have hSii : ∀ i, (1 - δ) * w i ≤ S i i := fun i => by
    by_cases hi : i ∈ I
    · have h1 := hSy i hi i hi
      have h2 := mul_le_mul_of_nonneg_left (hI i hi) hδ0
      simp only [hw, hi, ↓reduceIte]
      rw [abs_le] at h1
      linarith
    · rw [hSI i i (Or.inl hi)]
      simp [hw, hi]
  have hyii : ∀ i, (τ i i).im ≤ w i + a := fun i => by
    by_cases hi : i ∈ I
    · simp only [hw, hi, ↓reduceIte]
      linarith
    · simp only [hw, hi, ↓reduceIte]
      linarith [hsmall i hi]
  have hsumw : b ≤ ∑ i, w i := by
    have := Finset.single_le_sum (fun i _ => hw0 i) (Finset.mem_univ i₁)
    simp only [hw, hi₁, ↓reduceIte] at this
    linarith [hI i₁ hi₁]
  have h1 : trIm τ ≤ ∑ i, (w i + a) := Finset.sum_le_sum fun i _ => hyii i
  rw [Finset.sum_add_distrib] at h1
  have h2 : ∑ _i : Fin g, a = g * a := by simp
  have h3 : (1 - δ) * ∑ i, w i ≤ ∑ i, S i i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hSii i
  have h4 : S.trace = ∑ i, S i i := rfl
  have hsw : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw0 i
  have h5 := mul_le_mul_of_nonneg_right hδ1 hsw
  linarith

theorem A1_holds : A1 := by
  intro g c hc
  have hg0 : (0 : ℝ) ≤ g := by positivity
  refine ⟨c / 8, c ^ 2 / (4 * (g + 1)), by positivity, by linarith, by positivity, ?_⟩
  intro U J₀
  obtain ⟨K₀, hK₀⟩ := norm_complexStructure_add_nil_le (g := g) c hc
  obtain ⟨CU, hCU0, hCU⟩ := PreimageDistance.exists_near_block U
  set δ : ℝ := c / (4 * (g + 1)) with hδdef
  have hδ0 : 0 < δ := by positivity
  set K₁ : ℝ := |K₀| + ‖J₀‖ with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set R₀ : ℝ := c * K₁ + 1 with hR₀def
  have hR₀ : 0 < R₀ := by positivity
  have hCU' : 0 ≤ 2 * CU / (c * δ) := by positivity
  set C : ℝ := 2 * CU / (c * δ) + g + 2 with hCdef
  have hC1 : 1 < C := by linarith only [hCU', hg0, hCdef]
  have hCg : (g : ℝ) ≤ C := by linarith only [hCU', hCdef]
  have hδC : 2 * CU / c ≤ δ * C := by
    have e : δ * (2 * CU / (c * δ)) = 2 * CU / c := by field_simp
    have h1 : 0 ≤ δ * g := by positivity
    rw [hCdef, mul_add, mul_add, e]
    linarith only [h1, hδ0]
  refine ⟨g * R₀ * C ^ (g + 1) + 1, ?_⟩
  intro τ hτ hU hR
  have hpos : 0 < trIm τ := lt_of_lt_of_le (by positivity) hR
  obtain ⟨i₀⟩ : Nonempty (Fin g) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [trIm] at hpos
  have hc1 : c ≤ 1 := by
    have h2 := hτ.2.2.1 i₀ i₀
    have h1 := hτ.2.1 i₀
    rw [abs_of_pos (by linarith)] at h2
    exact le_of_mul_le_mul_right (by linarith : c * (τ i₀ i₀).im ≤ 1 * (τ i₀ i₀).im) (by linarith)
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_max_image Finset.univ (fun i => (τ i i).im)
    ⟨i₀, Finset.mem_univ _⟩
  have htr : trIm τ ≤ g * (τ i₁ i₁).im := by
    calc trIm τ = ∑ i, (τ i i).im := rfl
      _ ≤ ∑ _i : Fin g, (τ i₁ i₁).im := Finset.sum_le_sum fun i _ => hi₁ i (Finset.mem_univ _)
      _ = g * (τ i₁ i₁).im := by simp
  have norms_le_uniformBound : R₀ * C ^ (g + 1) ≤ (τ i₁ i₁).im := by
    have h1 : (g : ℝ) * (R₀ * C ^ (g + 1)) < g * (τ i₁ i₁).im := by
      have : (g : ℝ) * R₀ * C ^ (g + 1) = g * (R₀ * C ^ (g + 1)) := by ring
      linarith only [this, hR, htr]
    exact (lt_of_mul_lt_mul_left h1 hg0).le
  obtain ⟨j, hjg, hgap⟩ := exists_gap (fun i => (τ i i).im) hR₀ hC1
  have ha0 : R₀ ≤ R₀ * C ^ j := le_mul_of_one_le_right hR₀.le (one_le_pow₀ hC1.le)
  have hba : R₀ * C ^ (j + 1) = C * (R₀ * C ^ j) := by rw [pow_succ]; ring
  have hgab : (g : ℝ) * (R₀ * C ^ j) ≤ R₀ * C ^ (j + 1) := by
    rw [hba]; exact mul_le_mul_of_nonneg_right hCg (by positivity)
  have hb1 : R₀ * C ^ (j + 1) ≤ (τ i₁ i₁).im :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC1.le (by omega)) hR₀.le) norms_le_uniformBound
  have ha : 0 ≤ R₀ * C ^ j := hR₀.le.trans ha0
  set a : ℝ := R₀ * C ^ j with hadef
  set b : ℝ := R₀ * C ^ (j + 1) with hbdef
  set I : Finset (Fin g) := Finset.univ.filter fun i => b ≤ (τ i i).im with hIdef
  have hI : ∀ i ∈ I, b ≤ (τ i i).im := fun i hi => (Finset.mem_filter.1 hi).2
  have hsmall : ∀ i ∉ I, (τ i i).im < a := fun i hi => by
    rcases hgap i with h | h
    · exact h
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩) hi
  have hi₁I : i₁ ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ i₁, hb1⟩
  have hu : J₀ - cx τ ∈ U := by simpa using U.neg_mem hU
  obtain ⟨S, hSs, hSI, hSU, hSn⟩ :=
    hCU I (blockIm I τ) (blockIm_isSymm I hτ) blockIm_of_not (J₀ - cx τ) hu
  have hsplit : nil (blockIm I τ) - (J₀ - cx τ) =
      (cx τ + nil (τ.map im)) - J₀ - nil (τ.map im - blockIm I τ) := by
    ext i k
    rcases i with i | i <;> rcases k with k | k <;> simp [nil]
    ring
  have hdist : ‖nil (blockIm I τ) - (J₀ - cx τ)‖ ≤ 2 * a / c := by
    rw [hsplit]
    have h1 := norm_sub_le (cx τ + nil (τ.map im) - J₀) (nil (τ.map im - blockIm I τ))
    have h2 := norm_sub_le (cx τ + nil (τ.map im)) J₀
    have h3 := hK₀ τ hτ
    have h4 := norm_nil_le (τ.map im - blockIm I τ)
    have h5 := norm_im_sub_blockIm_le hc ha hτ hsmall
    have h6 : K₁ ≤ a / c := by
      rw [le_div_iff₀ hc]
      linarith only [ha0, hR₀def, mul_comm K₁ c]
    have h7 : 2 * a / c = a / c + a / c := by ring
    linarith only [h1, h2, h3, h4, h5, h6, h7, le_abs_self K₀, hK₁]
  have hYS : ‖blockIm I τ - S‖ ≤ δ * b := by
    have h1 := mul_le_mul_of_nonneg_left hdist hCU0
    have h2 : CU * (2 * a / c) = 2 * CU / c * a := by ring
    have h3 := mul_le_mul_of_nonneg_right hδC ha
    have h4 : δ * C * a = δ * b := by rw [hba]; ring
    linarith only [hSn, h1, h2, h3, h4]
  have hSy : ∀ i ∈ I, ∀ k ∈ I, |S i k - (τ i k).im| ≤ δ * b := fun i hi k hk => by
    have := Matrix.norm_entry_le_entrywise_sup_norm (blockIm I τ - S) (i := i) (j := k)
    rw [Real.norm_eq_abs, Matrix.sub_apply, abs_sub_comm] at this
    simpa [blockIm, hi, hk] using this.trans hYS
  have hδ1 : δ ≤ 1 / 4 := by
    rw [hδdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hc1, hg0]
  have hδg : δ * g ≤ c / 4 := by
    rw [hδdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc, hg0]
  have hη1 : c ^ 2 / (4 * (g + 1)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc1, hc, hg0]
  have hηg : c ^ 2 / (4 * (g + 1)) * (2 * g) ≤ c ^ 2 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [sq_nonneg c, hg0]
  have htrS := trace_bound hδ0.le hδ1 ha hgab hI hsmall hi₁I hSI hSy
  refine ⟨S, hSU, ?_, fun z hz => reduced_shift hc hc1 hδ0.le hδ1 hδg (by positivity) hη1 hηg hτ
    hI hSs hSI hSy z hz⟩
  have h1 := mul_le_mul_of_nonneg_right hη1 hpos.le
  linarith only [h1, htrS, hpos]

end SiegelZilberPink
