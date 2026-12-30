import PCurvature.Basic.Operations
import PCurvature.Frobenius.Divisibility
import PCurvature.Frobenius.Defs
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section
namespace PCurvatureTheory
open Polynomial
open scoped PowerSeries

variable {p : ℕ} [Fact p.Prime] {q P : ℤ_[p][X]} {f g : ℤ_[p]⟦X⟧} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Frob.dvd_pow_sub_expand (P : ℤ_[p][X]) : (p : ℤ_[p][X]) ∣ P ^ p - expand ℤ_[p] p P := by
  have : (P ^ p - expand ℤ_[p] p P).map PadicInt.toZMod = 0 := by simp [map_expand, ZMod.expand_card]
  refine natCast_dvd_poly.2 fun n => ?_
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, ← coeff_map, this, coeff_zero]

namespace Overconvergent

theorem of_le (C D : ℕ) (h : ∀ j, ∃ (k : ℕ) (G : ℤ_[p][X]), k ≤ C * j + D ∧ G.natDegree ≤ C * j + D ∧
    (p : ℤ_[p]⟦X⟧) ^ j ∣ (q : ℤ_[p]⟦X⟧) ^ k * f - G) : Overconvergent q f := by
  refine ⟨C + D, fun j => ?_⟩
  obtain rfl | j0 := j.eq_zero_or_pos
  · exact ⟨0, 0, by simp⟩
  obtain ⟨k, G, a, b, d⟩ := h j
  exact ⟨k, G, by nlinarith, by nlinarith, d⟩

theorem coe (P : ℤ_[p][X]) : Overconvergent q P := of_le 0 P.natDegree fun _ => ⟨0, P, by simp⟩
protected theorem C (c : ℤ_[p]) : Overconvergent q (.C c) := by simpa using coe (q := q) (C c)
theorem zero : Overconvergent q 0 := by simpa using coe (q := q) 0
theorem one : Overconvergent q 1 := by simpa using coe (q := q) 1

theorem add (hf : Overconvergent q f) (hg : Overconvergent q g) : Overconvergent q (f + g) := by
  obtain ⟨C, hf⟩ := hf
  obtain ⟨D, hg⟩ := hg
  refine ⟨(C + D) * (q.natDegree + 1), fun j => ?_⟩
  obtain ⟨k, F, hk, hF, a, ha⟩ := hf j
  obtain ⟨l, G, hl, hG, b, hb⟩ := hg j
  refine ⟨k + l, q ^ l * F + q ^ k * G, ?_, natDegree_add_le_of_degree_le ?_ ?_, q ^ l * a + q ^ k * b, ?_⟩
  · grw [hk, hl]; ring_nf; omega
  · grw [natDegree_mul_le, natDegree_pow_le, hl, hF]; ring_nf; omega
  · grw [natDegree_mul_le, natDegree_pow_le, hk, hG]; ring_nf; omega
  · push_cast; linear_combination (q : ℤ_[p]⟦X⟧) ^ l * ha + (q : ℤ_[p]⟦X⟧) ^ k * hb

theorem mul (hf : Overconvergent q f) (hg : Overconvergent q g) : Overconvergent q (f * g) := by
  obtain ⟨C, hf⟩ := hf
  obtain ⟨D, hg⟩ := hg
  refine ⟨C + D, fun j => ?_⟩
  obtain ⟨k, F, hk, hF, a, ha⟩ := hf j
  obtain ⟨l, G, hl, hG, b, hb⟩ := hg j
  refine ⟨k + l, F * G, by linarith, natDegree_mul_le.trans (by linarith), a * (q ^ l * g) + F * b, ?_⟩
  push_cast; linear_combination (q : ℤ_[p]⟦X⟧) ^ l * g * ha + (F : ℤ_[p]⟦X⟧) * hb

theorem neg (hf : Overconvergent q f) : Overconvergent q (-f) := by simpa using (Overconvergent.C (-1)).mul hf

variable (q) in
def subring : Subring ℤ_[p]⟦X⟧ where
  carrier := {f | Overconvergent q f}
  zero_mem' := zero
  one_mem' := one
  add_mem' := add
  mul_mem' := mul
  neg_mem' := neg

theorem sub (hf : Overconvergent q f) (hg : Overconvergent q g) : Overconvergent q (f - g) := (subring q).sub_mem hf hg
theorem pow (hf : Overconvergent q f) (n : ℕ) : Overconvergent q (f ^ n) := (subring q).pow_mem hf n
theorem sum {κ : Type*} {s : Finset κ} {f : κ → ℤ_[p]⟦X⟧} (h : ∀ i ∈ s, Overconvergent q (f i)) : Overconvergent q (∑ i ∈ s, f i) :=
  (subring q).sum_mem h
theorem prod {κ : Type*} {s : Finset κ} {f : κ → ℤ_[p]⟦X⟧} (h : ∀ i ∈ s, Overconvergent q (f i)) : Overconvergent q (∏ i ∈ s, f i) :=
  (subring q).prod_mem h

theorem matrix_mul {M N : Matrix ι ι ℤ_[p]⟦X⟧} (hM : ∀ a b, Overconvergent q (M a b)) (hN : ∀ a b, Overconvergent q (N a b)) (a b) :
    Overconvergent q ((M * N) a b) := sum fun c _ => (hM a c).mul (hN c b)

theorem det {M : Matrix ι ι ℤ_[p]⟦X⟧} (h : ∀ a b, Overconvergent q (M a b)) : Overconvergent q M.det := by
  rw [M.det_apply']
  exact sum fun _ _ => mul (intCast_mem (subring q) _) (prod fun _ _ => h _ _)

theorem adjugate {M : Matrix ι ι ℤ_[p]⟦X⟧} (h : ∀ a b, Overconvergent q (M a b)) (a b) : Overconvergent q (M.adjugate a b) := by
  rw [M.adjugate_apply]
  refine det fun i j => ?_
  rw [Matrix.updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [one, zero, h i j]

theorem exists_common {κ : Type*} [Finite κ] {f : κ → ℤ_[p]⟦X⟧} (h : ∀ i, Overconvergent q (f i)) : ∃ C : ℕ, ∀ j : ℕ, ∃ k ≤ C * j,
    ∃ G : κ → ℤ_[p][X], ∀ i, (G i).natDegree ≤ C * j ∧ (p : ℤ_[p]⟦X⟧) ^ j ∣ (q : ℤ_[p]⟦X⟧) ^ k * f i - G i := by
  choose C k G hk hG d using h
  obtain ⟨D, hD⟩ := Finite.exists_le C
  refine ⟨D * (q.natDegree + 1), fun j => ⟨D * j, by ring_nf; omega, fun i => q ^ (D * j - k i j) * G i j, fun i => ⟨?_, ?_⟩⟩⟩
  · grw [natDegree_mul_le, natDegree_pow_le, Nat.sub_le, hG, hD]; ring_nf; omega
  · rw [← pow_sub_mul_pow (q : ℤ_[p]⟦X⟧) (show k i j ≤ D * j by grw [hk, hD]), Polynomial.coe_mul, Polynomial.coe_pow, mul_assoc, ← mul_sub]
    exact (d i j).mul_left _

theorem of_mul (d : P ∣ q ^ n) (h : Overconvergent q (P * f)) : Overconvergent q f := by
  obtain ⟨C, h⟩ := h
  obtain ⟨R, e⟩ := d
  refine of_le C (n + R.natDegree) fun j => ?_
  obtain ⟨k, F, hk, hF, a, ha⟩ := h j
  refine ⟨n + k, R * F, by omega, natDegree_mul_le.trans (by omega), R * a, ?_⟩
  rw [pow_add, ← Polynomial.coe_pow, e]
  push_cast; linear_combination (R : ℤ_[p]⟦X⟧) * ha

protected theorem derivative (hf : Overconvergent q f) : Overconvergent q (PowerSeries.derivative f) := by
  obtain ⟨C, h⟩ := hf
  refine of_le C (q.natDegree + 1) fun j => ?_
  obtain ⟨k, F, hk, hF, a, ha⟩ := h j
  have := natDegree_derivative_le F
  have := natDegree_derivative_le q
  refine ⟨k + 1, q * derivative F - k * derivative q * F, by omega, (natDegree_sub_le _ _).trans (max_le ?_ ?_),
    q * PowerSeries.derivative a - k * (derivative q : ℤ_[p][X]) * a, ?_⟩
  · grw [natDegree_mul_le]; omega
  · grw [natDegree_mul_le, natDegree_mul_le, natDegree_natCast]; omega
  have e := congr(PowerSeries.derivative $ha)
  have l := Fund.leibniz_pow (PowerSeries.derivative (R := ℤ_[p])) (by simp) q k
  have c : PowerSeries.derivative ((p : ℤ_[p]⟦X⟧) ^ j) = 0 := by simp
  have n : ((k : ℤ_[p][X]) : ℤ_[p]⟦X⟧) = k := map_natCast coeToPowerSeries.ringHom k
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, c, PowerSeries.derivative_coe] at e l
  simp only [Polynomial.coe_sub, Polynomial.coe_mul, n]
  linear_combination (q : ℤ_[p]⟦X⟧) * e - f * l - k * ((derivative q : ℤ_[p][X]) : ℤ_[p]⟦X⟧) * ha

theorem exists_quotient (q : ℤ_[p][X]) : ∃ D, ∀ k j, ∃ H : ℤ_[p][X], H.natDegree ≤ j * D ∧
    (p : ℤ_[p][X]) ^ j ∣ (q ^ p) ^ (k + j) - expand ℤ_[p] p q ^ k * H := by
  obtain ⟨r, e⟩ := Frob.dvd_pow_sub_expand q
  generalize q ^ p = Q at e ⊢
  refine ⟨Q.natDegree + r.natDegree, fun k => ?_⟩
  induction k with
  | zero => exact fun j => ⟨Q ^ j, natDegree_pow_le_of_le j (by omega), by simp⟩
  | succ k ih =>
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ij =>
      obtain ⟨F, hF, a, ha⟩ := ih (j + 1)
      obtain ⟨G, hG, b, hb⟩ := ij
      exact ⟨F + p * r * G, natDegree_add_le_of_degree_le hF (by grw [natDegree_mul_le, natDegree_mul_le, natDegree_natCast]; linarith [Q.natDegree.zero_le]),
        expand ℤ_[p] p q * a + r * b, by linear_combination expand ℤ_[p] p q * ha + p * r * hb + Q ^ (k + j + 1) * e⟩

protected theorem expand (hf : Overconvergent q f) : Overconvergent q (f.expand p (NeZero.ne p)) := by
  obtain ⟨C, h⟩ := hf
  obtain ⟨D, hD⟩ := exists_quotient q
  refine ⟨p * (C + 1) + D, fun j => ?_⟩
  obtain ⟨k, F, hk, hF, a, ha⟩ := h j
  obtain ⟨H, hH, b, hb⟩ := hD k j
  refine ⟨p * (k + j), H * expand ℤ_[p] p F, ?_, ?_, H * a.expand p (NeZero.ne p) + b * f.expand p (NeZero.ne p), ?_⟩
  · grw [hk]; ring_nf; omega
  · grw [natDegree_mul_le, natDegree_expand, hH, hF]; ring_nf; omega
  have ha := congr(PowerSeries.expand p (NeZero.ne p) $ha)
  have hb := congr(coeToPowerSeries.ringHom $hb)
  simp only [map_sub, map_mul, map_pow, map_natCast, ← Fund.coe_expand] at ha hb
  simp only [coeToPowerSeries.ringHom_apply] at hb
  rw [pow_mul, Polynomial.coe_mul]
  linear_combination (H : ℤ_[p]⟦X⟧) * ha + f.expand p (NeZero.ne p) * hb

end Overconvergent
end PCurvatureTheory
