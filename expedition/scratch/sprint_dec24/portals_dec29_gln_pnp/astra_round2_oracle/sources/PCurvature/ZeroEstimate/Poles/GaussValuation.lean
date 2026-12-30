import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

noncomputable section
namespace PCurvatureTheory.Zero.Poles
open Polynomial IsLocalRing
variable {K : Type*} [Field K] (O : ValuationSubring K)

def size (f : K[X]) : O.ValueGroup := f.support.sup fun k => O.valuation (f.coeff k)

theorem size_le {f : K[X]} {γ} : size O f ≤ γ ↔ ∀ k, O.valuation (f.coeff k) ≤ γ := by
  rw [size, Finset.sup_le_iff]
  refine ⟨fun h k => ?_, fun h k _ => h k⟩
  by_cases hk : f.coeff k = 0
  · simp [hk]
  · exact h k (by simpa)

theorem size_eq (c : K) {g : O[X]} (hg : g.map (residue O) ≠ 0) : size O (C c * g.map O.subtype) = O.valuation c := by
  refine le_antisymm ((size_le O).2 fun k => ?_) ?_
  · simpa using mul_le_of_le_one_right' (O.valuation_le_one (g.coeff k))
  · have h := mt leadingCoeff_eq_zero.1 hg
    rw [leadingCoeff, coeff_map] at h
    have h1 := (O.valuation_eq_one_iff _).1 ((residue_ne_zero_iff_isUnit _).1 h)
    simpa [h1] using (size_le O (f := C c * g.map O.subtype)).1 le_rfl (g.map (residue O)).natDegree

theorem exists_primitive (f : K[X]) : ∃ (c : K) (g : O[X]), g.map (residue O) ≠ 0 ∧ f = C c * g.map O.subtype := by
  obtain rfl | hf := eq_or_ne f 0
  · exact ⟨0, 1, by simp, by simp⟩
  obtain ⟨k, hk, h⟩ := f.support.exists_mem_eq_sup (by simpa) fun k => O.valuation (f.coeff k)
  have hk : f.coeff k ≠ 0 := by simpa using hk
  obtain ⟨g, hg⟩ := (mem_lifts _).1 <| (lifts_iff_coeff_lifts (f := O.subtype) (C (f.coeff k)⁻¹ * f)).2 fun n =>
    ⟨⟨(C (f.coeff k)⁻¹ * f).coeff n, O.mem_of_valuation_le_one _ (by
      rw [coeff_C_mul, map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ ((size_le O).1 h.le n) zero_le)⟩, rfl⟩
  refine ⟨f.coeff k, g, fun h0 => ?_, by rw [hg, ← mul_assoc, ← C_mul]; simp [hk]⟩
  have h1 : g.coeff k = 1 := by simpa [hk] using congr(($hg).coeff k)
  simpa [h1] using congr(($h0).coeff k)

def gauss : Valuation K[X] O.ValueGroup where
  toFun := size O
  map_zero' := by simpa using size_eq O 0 (g := 1) (by simp)
  map_one' := by simpa using size_eq O 1 (g := 1) (by simp)
  map_mul' f f' := by
    obtain ⟨c, g, hg, rfl⟩ := exists_primitive O f
    obtain ⟨c', g', hg', rfl⟩ := exists_primitive O f'
    rw [size_eq O c hg, size_eq O c' hg', ← map_mul, ← size_eq O _ (g := g * g') (by simp [hg, hg'])]
    congr 1; simp only [map_mul, Polynomial.map_mul]; ring
  map_add_le_max' f g := (size_le O).2 fun k => by
    rw [coeff_add]
    exact (O.valuation.map_add _ _).trans (max_le_max ((size_le O).1 le_rfl k) ((size_le O).1 le_rfl k))

theorem gauss_le {f : K[X]} {γ} : gauss O f ≤ γ ↔ ∀ k, O.valuation (f.coeff k) ≤ γ := size_le O

theorem le_gauss (f : K[X]) (k) : O.valuation (f.coeff k) ≤ gauss O f := (gauss_le O).1 le_rfl k

theorem gauss_le_one {f : K[X]} : gauss O f ≤ 1 ↔ ∀ k, f.coeff k ∈ O := by simp [gauss_le, O.valuation_le_one_iff]

@[simp] theorem gauss_C (c : K) : gauss O (C c) = O.valuation c := by
  show size O _ = _; simpa using size_eq O c (g := 1) (by simp)

@[simp] theorem gauss_X : gauss O X = 1 := by
  show size O _ = _; simpa using size_eq O 1 (g := X) (by simp)

theorem gauss_derivative (f : K[X]) : gauss O (derivative f) ≤ gauss O f := (gauss_le O).2 fun k => by
  rw [coeff_derivative, map_mul]
  exact mul_le_of_le_of_le_one (le_gauss O f _) (O.valuation_le_one (k + 1))

theorem exists_eval [Infinite (ResidueField O)] (f : K[X]) : ∃ x : O, O.valuation (f.eval ↑x) = gauss O f := by
  obtain ⟨c, g, hg, rfl⟩ := exists_primitive O f
  obtain ⟨x, hx⟩ : ∃ x, (g.map (residue O)).eval x ≠ 0 := by
    by_contra! h; exact hg (Polynomial.funext (by simpa using h))
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [eval_map_apply] at hx
  refine ⟨x, Eq.trans ?_ (size_eq O c hg).symm⟩
  have : (g.map O.subtype).eval ↑x = ↑(g.eval x) := eval_map_apply O.subtype x
  simp [this, (O.valuation_eq_one_iff _).1 ((residue_ne_zero_iff_isUnit _).1 hx)]

theorem det_le {R Γ n : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ] [Fintype n] [DecidableEq n] (w : Valuation R Γ)
    {M : Matrix n n R} {γ : Γ} (h : ∀ i j, w (M i j) ≤ γ) : w M.det ≤ γ ^ Fintype.card n := by
  rw [Matrix.det_apply]
  refine w.map_sum_le fun σ _ => ?_
  have := Finset.prod_le_pow_card .univ (fun i => w (M (σ i) i)) γ fun i _ => h _ _
  rcases Int.units_eq_one_or σ.sign with h | h <;> simpa [h] using this

end PCurvatureTheory.Zero.Poles
