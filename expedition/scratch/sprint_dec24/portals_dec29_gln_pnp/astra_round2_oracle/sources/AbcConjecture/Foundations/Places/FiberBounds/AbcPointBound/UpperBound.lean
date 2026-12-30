module

public import AbcConjecture.Foundations.Places.FiberBounds.PointEvaluation
public import AbcConjecture.Foundations.Places.FiberBounds.AbcPointBound.Nodes
public import AbcConjecture.Foundations.Places.FiberBounds.AbcPointBound.Sums

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace AbcPoint
open HCone Arith Matrix
variable {A : Arith}

theorem exists_integral_data {k : ℕ} (E : HarderNarasimhan.Data A.M k) (fin : ∀ v, A.Fin' (E.z v)) (l : Fin k → ℤ × ℤ)
    (prim : ∀ v, IsCoprime (l v).1 (l v).2) (rows : ∀ v, E.g v 0 = ![((l v).1 : ℚ), (l v).2]) :
    ∃ E' : IntegerNodeData A k, (∀ v, E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p, E'.u v p = (l v).1 * p.1 + (l v).2 * p.2 := by
  choose x y h using prim
  let gz : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![(l v).1, (l v).2; -y v, x v]
  have one : ∀ v, (gz v).det = 1 := fun v => by
    rw [det_fin_two_of, ← h v]
    ring
  have first : ∀ v, intCastMatrix₂ ℚ (gz v) 0 = E.g v 0 := fun v => by
    rw [rows]
    ext i
    fin_cases i <;> rfl
  refine ⟨⟨⟨fun v => intCastMatrix₂ ℚ (gz v), fun v => ?_, fun v w h => ?_, E.z, E.R, E.int⟩, gz, fun _ => rfl, one, fin,
    Finset.univ.sup fun v => supNorm (gz v), fun v => Finset.le_sup (f := fun v => supNorm (gz v))
      (Finset.mem_univ v)⟩, first, rfl, rfl, fun _ _ => rfl⟩
  · rw [intCastMatrix₂, ← Int.cast_det, one]
    simp
  · simpa only [first] using E.apart h

structure Four (a b c : ℕ) (E : HarderNarasimhan.Data A.M 4) (R₀ R₁ : ℕ) (ν : Twist A) : Prop where
  a_pos : 1 ≤ a
  le : a ≤ b
  add : a + b = c
  cop : Nat.Coprime a b
  R₀_pos : 1 ≤ R₀
  R₁_pos : 1 ≤ R₁
  fin : ∀ v, A.Fin' (E.z v)
  range : E.R = ![R₀, R₀, R₀, R₁]
  rows : (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]]
  off : ∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)

namespace Four
variable {a b c : ℕ} {E : HarderNarasimhan.Data A.M 4} {R₀ R₁ : ℕ} {ν : Twist A} (h : Four a b c E R₀ R₁ ν)
include h

theorem RR : E.RR = 3 * R₀ + R₁ := by
  simp [HarderNarasimhan.Data.RR, h.range, Fin.sum_univ_four]
  ring
theorem a_ne : a ≠ 0 := by have := h.a_pos; omega
theorem b_ne : b ≠ 0 := by have := h.a_pos; have := h.le; omega
theorem c_ne : c ≠ 0 := by have := h.a_pos; have := h.add; omega
theorem cop_ac : Nat.Coprime a c := by rw [← h.add]; simpa using h.cop
theorem coprime_b_c : Nat.Coprime b c := by rw [← h.add]; simpa using h.cop.symm
theorem int₃ : HarderNarasimhan.IsIntegerLabel (E.z 3) R₁ := by simpa [h.range] using E.int 3
theorem int (v : Fin 3) : HarderNarasimhan.IsIntegerLabel (E.z v.castSucc) R₀ := by
  have := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using this
theorem disjoint {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (hu₀ : u ≠ 0) : Disjoint (primes u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ => h.off ℓ h₂ (((mem_primes hu₀).1 h₁).trans hu)

theorem off_neg_one : E.Off (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (c : ℚ) + a ≠ 0 := by have := h.a_pos; positivity
  rw [HarderNarasimhan.Data.lin, congrFun h.rows v]
  fin_cases v <;> simp [this]

theorem above (d : Degree A) {C : ℝ} (hC : d.PointEvalLaw C) :
    d.degTw ν (E.Gam (2 * E.RR)) + Real.log c * ((E.RR + ∑ v, (E.z v).mean) * (R₁ - (E.z 3).mean)) ≤
      -d.Dnu ν (E.fib (1, -1)) + Real.log c * nrm (E.z 3).ctr * nrm (E.fib (1, -1)).ctr +
        Real.log 2 * (R₁ * E.RR) + C * E.RR ^ 2 * Real.log (2 * E.RR) := by
  obtain ⟨E', hg, hz, hR, hu⟩ := exists_integral_data E h.fin ![(1, 0), (-1, 1), (0, 1), (c, -a)]
    (fun v => by
      fin_cases v
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_right,
        (Nat.isCoprime_iff_coprime.2 h.cop_ac.symm).neg_right])
    (fun v => by rw [congrFun h.rows v]; fin_cases v <;> simp)
  have pt : qq (1, -1) = (1, -1) := by simp [qq]
  have hac : a + c ≠ 0 := by have := h.a_pos; omega
  obtain ⟨off, fib⟩ := fib_congr hg hz hR h.off_neg_one
  have RR : E'.RR = E.RR := by rw [HarderNarasimhan.Data.RR, hR]; rfl
  have u₃ : E'.u 3 (1, -1) = (a + c : ℕ) := by simp [hu, add_comm]
  have star := (hC E' (1, -1) ν (fun v => if v = 3 then primes (a + c) else ∅) isCoprime_one_left (pt ▸ off)
    (fun v w hvw => by by_cases hv : v = 3 <;> simp [hv, show v = 3 → w ≠ 3 from fun e e' => hvw (e.trans e'.symm)])
    (fun v => by
      split_ifs
      exacts [h.disjoint (dvd_mul_left _ _) hac, Finset.disjoint_empty_left _])).1
  have ln : logPartOn (primes (a + c)) (a + c : ℕ) = Real.log (a + c : ℕ) := by
    simp only [logPartOn, ← sum_primes_log hac, mul_comm]
  have ln₀ : ∀ u, logPartOn ∅ u = 0 := fun _ => Finset.sum_empty
  have ht₀ : ht (1, -1) = 0 := by simp [ht]
  simp only [pt, fib, RR, Gam_congr hg hz hR, hz, hR, h.range, Fin.sum_univ_four, Fin.reduceEq, reduceIte, u₃, ln,
    ln₀, ht₀, ← gain_eq hac, Finset.sum_empty, mul_zero, zero_mul, zero_add, add_zero] at star
  have hp : ((1, -1) : ℚ × ℚ) ≠ 0 := h.off_neg_one.1
  have lab : HarderNarasimhan.IsIntegerLabel (E.fib (1, -1)) E.RR := E.hnCurve_fiber_of_off h.off_neg_one ▸ E.intLab_fib hp
  have mean : (E.fib (1, -1)).mean = ∑ v, (E.z v).mean := E.hnCurve_fiber_of_off h.off_neg_one ▸ E.mean_fib hp
  have gain := (abs_le.1 (abs_gain_le (Int.natCast_ne_zero.2 hac) (E.fib (1, -1)) (E.z 3))).2
  rw [Int.cast_natCast, Nat.abs_cast] at gain
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.c_ne)
  have low : Real.log c ≤ Real.log (a + c : ℕ) := Real.log_le_log hc (by exact_mod_cast Nat.le_add_left c a)
  have high : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hac) ?_
    exact_mod_cast (by have := h.add; omega : a + c ≤ 2 * c)
  have n₀ := mul_nonneg (nrm_nonneg (E.z 3).ctr) (nrm_nonneg (E.fib (1, -1)).ctr)
  have n₁ := mul_le_mul (norm_centering_le h.int₃) (norm_centering_le lab) (nrm_nonneg _) R₁.cast_nonneg
  have m₀ : 0 ≤ (E.RR + (E.fib (1, -1)).mean) * (R₁ - (E.z 3).mean) :=
    mul_nonneg (by linarith [(abs_le.1 (abs_mean_le lab)).1]) (by linarith [(abs_le.1 (abs_mean_le h.int₃)).2])
  have h₁ := mul_le_mul_of_nonneg_right low m₀
  have h₂ := mul_le_mul_of_nonneg_right high n₀
  have h₃ := mul_le_mul_of_nonneg_left n₁ (Real.log_nonneg one_le_two)
  rw [← mean]
  simp only [cons_val] at star
  rw [RR] at star
  linarith

end Four
end AbcPoint
end AbcFoundations
