module

public import Mathlib

@[expose] public section

open Finset Filter Topology Polynomial

namespace AbcFoundations.Tell

def node {N : ℕ} (ρ : Fin N) : ℚ := (ρ : ℕ)

theorem node_injective {N : ℕ} : Function.Injective (node (N := N)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

noncomputable def lag {N : ℕ} (j : Fin N) : ℚ[X] := Lagrange.basis univ node j

theorem eval_lagrangeBasisPoly {N : ℕ} (j k : Fin N) : (lag j).eval (node k) = if j = k then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self node_injective.injOn (mem_univ _)
  · exact Lagrange.eval_basis_of_ne h (mem_univ _)

theorem natDegree_lagrangeBasisPoly_le {N : ℕ} (j : Fin N) : (lag j).natDegree ≤ N := by
  rw [lag, Lagrange.natDegree_basis node_injective.injOn (mem_univ _)]
  simp

theorem coeff_eq_sum_eval {N : ℕ} (p : ℚ[X]) (hp : p.natDegree < N) (k : ℕ) :
    p.coeff k = ∑ ρ : Fin N, (lag ρ).coeff k * p.eval (node ρ) := by
  have hd : p.degree < (univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  conv_lhs => rw [Lagrange.eq_interpolate node_injective.injOn hd]
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, lag]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem sum_lagrange_coeff_mul_node_pow {N m : ℕ} (hm : m < N) (k : ℕ) :
    ∑ ρ : Fin N, (lag ρ).coeff k * node ρ ^ m = if k = m then 1 else 0 := by
  have := coeff_eq_sum_eval (X ^ m : ℚ[X]) (by simpa using hm) k
  simpa [coeff_X_pow] using this.symm

theorem le_of_mul_le_add {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  rw [div_lt_iff₀ (by linarith)] at hn
  have := h n
  nlinarith

theorem le_of_mul_le_add_log {a b G : ℝ} (D : ℕ) (hG : 0 ≤ G)
    (h : ∀ n : ℕ, n * a ≤ n * b + G * Real.log (D * n + 1)) : a ≤ b := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ := η / (G * D + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hGδ : G * D * δ ≤ η := by
    rw [hδ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  refine le_of_mul_le_add (c := G * (δ - Real.log δ)) fun n => (h n).trans ?_
  have h1 := Real.log_le_sub_one_of_pos (x := δ * (D * n + 1)) (by positivity)
  rw [Real.log_mul hδ0.ne' (by positivity)] at h1
  have h2 : G * Real.log (D * n + 1) ≤ G * (δ * (D * n + 1) - Real.log δ) :=
    mul_le_mul_of_nonneg_left (by linarith) hG
  have h3 := mul_le_mul_of_nonneg_left hGδ (Nat.cast_nonneg (α := ℝ) n)
  nlinarith

end AbcFoundations.Tell
