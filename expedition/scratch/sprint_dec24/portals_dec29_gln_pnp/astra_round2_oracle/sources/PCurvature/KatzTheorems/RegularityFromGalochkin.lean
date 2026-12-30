import PCurvature.KatzTheorems.DualLattice
import PCurvature.KatzTheorems.NilpotentCurvature

namespace PCurvatureTheory
open Polynomial Katz
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

theorem regular_of_galochkin {q : K[X]} {A : Matrix ι ι K[X]} (hq : q ≠ 0)
    (ha : ∀ k, IsAlgebraic ℤ (q.coeff k) ∧ ∀ i j, IsAlgebraic ℤ ((A i j).coeff k))
    (h : ∃ C : ℕ, ∀ n, ∃ D : ℕ, 0 < D ∧ D ≤ C ^ n ∧ ∀ m < n, ∀ i j k, IsIntegral ℤ (D * (higher q A m i j).coeff k / m.factorial)) :
    (∀ s, Regular (taylor s q) (A.map fun a => X * taylor s a)) ∧
      ∀ d, q.natDegree < d → (∀ i j, (A i j).natDegree < d) → Regular (reflect d q) (A.map fun a => -reflect d (X * a)) := by
  have ha : Arith q A := ha
  have hv := frequently_vanishes h
  refine ⟨fun s => ?_, fun d hd hA => regular_of_stable (by simpa) (ratio_infty hd hA ▸ ha.stable _ hq hv)⟩
  by_cases hs : q.eval s = 0
  swap
  · exact ⟨1, A.map fun a => X * taylor s a, taylor s q, by simp, by simpa, by
      rw [show (1 : Matrix ι ι K[X]).map derivative = 0 from Matrix.ext fun i j => by by_cases h : i = j <;> simp [h]]; simp⟩
  have hs := ha.root hq hs
  have h0 : taylor s q ≠ 0 := by simpa
  exact regular_of_stable h0 fun i => (ratio_zero (q := taylor s q) (A := A.map (taylor s)) ▸ (ha.taylor hs).stable 1 h0
    ((hv.and_eventually (eventually_mem hs)).mono fun _ ⟨⟨n, h⟩, hs⟩ => ⟨n, h.taylor hs⟩) i :)

end PCurvatureTheory
