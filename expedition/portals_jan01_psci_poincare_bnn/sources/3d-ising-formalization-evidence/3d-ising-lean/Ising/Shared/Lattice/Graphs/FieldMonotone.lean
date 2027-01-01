import Ising.Shared.Pressure.Convergence.PressureExists
import Ising.Shared.Foundations.BondsDensity

/-!
# The pressure in a field versus the zero-field pressure
-/

open Filter Topology

namespace Ising3D

/-- Flipping all the spins of `Λ` negates the spin at every site of `Λ`. -/
theorem spin_flip_of_mem (Λ S : Finset Site) {x : Site} (hx : x ∈ Λ) :
    spin (Λ \ S) x = -spin S x := by
  by_cases hS : x ∈ S <;> simp [spin, hS, hx]

/-- The global spin flip keeps the bond energy and negates the magnetisation. -/
theorem boltzmann_flip (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) (S : Finset Site) :
    boltzmann Λ K h (Λ \ S) = Real.exp (∑ b ∈ bonds Λ,
      K b.2 * spin S b.1 * spin S (b.1 + unitVec b.2) - h * ∑ x ∈ Λ, spin S x) := by
  unfold boltzmann
  congr 1
  have hb : ∀ b ∈ bonds Λ, K b.2 * spin (Λ \ S) b.1 * spin (Λ \ S) (b.1 + unitVec b.2) =
      K b.2 * spin S b.1 * spin S (b.1 + unitVec b.2) := by
    intro b hb
    rw [mem_bonds_iff] at hb
    rw [spin_flip_of_mem Λ S hb.1, spin_flip_of_mem Λ S hb.2]
    ring
  rw [Finset.sum_congr rfl hb, Finset.sum_congr rfl fun x hx ↦ spin_flip_of_mem Λ S hx,
    Finset.sum_neg_distrib]
  ring

/-- The partition function written as a sum over flipped configurations. -/
theorem partitionFn_eq_sum_flip (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) :
    partitionFn Λ K h = ∑ S ∈ Λ.powerset, boltzmann Λ K h (Λ \ S) := by
  unfold partitionFn
  refine Finset.sum_nbij' (fun S ↦ Λ \ S) (fun S ↦ Λ \ S) ?_ ?_ ?_ ?_ ?_
  · intro S _
    simp
  · intro S _
    simp
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
  · intro S hS
    simp only [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)]

/-- A field does not decrease the partition function: `Z_Λ(K, 0) ≤ Z_Λ(K, h)`. -/
theorem partitionFn_zero_field_le (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) :
    partitionFn Λ K 0 ≤ partitionFn Λ K h := by
  have key : 2 * partitionFn Λ K 0 ≤ partitionFn Λ K h + partitionFn Λ K h := by
    nth_rewrite 2 [partitionFn_eq_sum_flip Λ K h]
    rw [partitionFn, Finset.mul_sum, partitionFn, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    rw [boltzmann_flip, boltzmann, boltzmann, zero_mul, add_zero, Real.exp_add,
      Real.exp_sub]
    set E := ∑ b ∈ bonds Λ, K b.2 * spin S b.1 * spin S (b.1 + unitVec b.2)
    set t := h * ∑ x ∈ Λ, spin S x
    have h1 := Real.add_one_le_exp t
    have h2 := Real.add_one_le_exp (-t)
    have hE := Real.exp_pos E
    have ht := Real.exp_pos t
    rw [Real.exp_neg] at h2
    rw [div_eq_mul_inv]
    nlinarith [mul_pos hE ht, mul_inv_cancel₀ ht.ne']
  linarith

/-- A field `h ≥ 0` multiplies the partition function by at most `exp (h |Λ|)`. -/
theorem partitionFn_field_le_exp (Λ : Finset Site) (K : Fin 3 → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    partitionFn Λ K h ≤ Real.exp (h * Λ.card) * partitionFn Λ K 0 := by
  rw [partitionFn, partitionFn, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  rw [boltzmann, boltzmann, zero_mul, add_zero, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hm : ∑ x ∈ Λ, spin S x ≤ Λ.card := by
    have := Finset.sum_le_card_nsmul Λ (spin S) 1 fun x _ ↦ by
      unfold spin
      split_ifs <;> norm_num
    simpa using this
  have := mul_le_mul_of_nonneg_left hm hh
  linarith

set_option linter.unusedVariables false in
/-- `ψ(K, 0) ≤ ψ(K, h)` for `h ≥ 0` (spin-flip symmetry and `cosh ≥ 1`). (The hypothesis
`0 ≤ h` is not needed: `Z_Λ(K, 0) ≤ Z_Λ(K, h)` for every real `h`.) -/
theorem isoPressure_le_pressure_field (K h : ℝ) (hh : 0 ≤ h) :
    isoPressure K ≤ pressure (fun _ ↦ K) h := by
  refine le_of_tendsto_of_tendsto' (tendsto_pressure (fun _ ↦ K) 0)
    (tendsto_pressure (fun _ ↦ K) h) fun L ↦ ?_
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (partitionFn_pos _ _ _) (partitionFn_zero_field_le _ _ _))
    (Nat.cast_nonneg _)

/-- `ψ(K, h) - h ≤ ψ(K, 0)` for `h ≥ 0`. -/
theorem pressure_field_sub_le (K h : ℝ) (hh : 0 ≤ h) :
    pressure (fun _ ↦ K) h - h ≤ isoPressure K := by
  refine le_of_tendsto_of_tendsto' ((tendsto_pressure (fun _ ↦ K) h).sub_const h)
    (tendsto_pressure (fun _ ↦ K) 0) fun L ↦ ?_
  set N : ℝ := ((L 0 * L 1 * L 2 : ℕ) : ℝ)
  have hcard : ((box L).card : ℝ) = N := by
    rw [card_box]
  have hlog : Real.log (partitionFn (box L) (fun _ ↦ K) h) ≤
      h * N + Real.log (partitionFn (box L) (fun _ ↦ K) 0) := by
    rw [← hcard, ← Real.log_exp (h * _), ← Real.log_mul (Real.exp_pos _).ne'
      (partitionFn_pos _ _ _).ne']
    exact Real.log_le_log (partitionFn_pos _ _ _) (partitionFn_field_le_exp _ _ hh)
  rcases (Nat.cast_nonneg _ : (0 : ℝ) ≤ N).eq_or_lt with hN | hN
  · have hN0 : N = 0 := hN.symm
    rw [hN0, div_zero, div_zero]
    linarith
  · rw [sub_le_iff_le_add, div_add' _ _ _ hN.ne', div_le_div_iff_of_pos_right hN]
    linarith

end Ising3D
