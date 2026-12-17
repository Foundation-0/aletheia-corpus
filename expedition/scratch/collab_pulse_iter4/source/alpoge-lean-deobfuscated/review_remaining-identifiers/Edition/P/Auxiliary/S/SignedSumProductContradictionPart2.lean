/- Reading edition
Combines the diagonal and permutation approximation hypotheses within the signed
sum-product framework to derive a contradiction.
-/

module
public import P.Auxiliary.F.FrameFlatnessAndBoxAssemblyPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open DecodeBudget

theorem off_lines_criterion (h₁ : DiagonalApproximationHypothesis) (h₂ : PermutationApproximationHypothesis) : False := by
  obtain ⟨a, e, K, n₀, ha, he, hK, L⟩ := exists_recursiveStep h₁ h₂
  obtain ⟨cp, hCp⟩ := exists_injective_bucket_routing
  obtain ⟨e', heBound, hP⟩ := exists_exponent_for_admissibility ⟨a, e, K, n₀, cp⟩ ha he hK
  obtain ⟨x, c, c₂, C, hc, hcx, hc₂, hCSpec4, hxC, hW⟩ := exists_expansion_constants e'
  have hCPowLe : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) heBound).trans hcx
  obtain ⟨C', hT⟩ := exists_bound_of_parameter_estimates hc hCPowLe hCSpec4 hxC hc₂ hW
  obtain ⟨C₂, hX⟩ := log_stage_bound_of_uniform_spread (hc.trans ((Nat.le_self_pow (by norm_num) c).trans hCPowLe)) hT
  obtain ⟨C₃, hY⟩ := exists_uniform_box_bound (by omega) hc hcx hCSpec4 hxC hc₂ hW hT
  obtain ⟨hPolar, β, kappa, hKAux, hq⟩ := exists_witness_above_cubic_threshold h₁ (x + 1)
  obtain ⟨P, h⟩ := hP ⟨e', x, C, C₂, C₃, hPolar, β, kappa⟩ rfl hKAux
  set k : ConstParams := ⟨a, e, K, n₀, cp⟩
  obtain ⟨φ, hφ⟩ := hq P.C₀ P.C₀' P.n h.x1 h.scaled_C_zero_add_beta_le_C_zero_aux h.cubic_constant_bound_le_n
  obtain ⟨ε⟩ := nonempty_binary_prod_add_equiv P.T' (P.l + 1)
  obtain ⟨ψ, hψ, hΘ⟩ := hCp P.T (P.H + 1) P.π P.q P.b P.baseScale2 h.l1 (Nat.succ_pos _) h.H_succ_le_two_pow_b h.b_le_T h.routing_lower_bound
    (le_trans (by omega) h.routing_index_count_le_two_pow_T) h.routing_cost_le_q_mul_overflow h.overflow_le_bucket_capacity
  obtain ⟨cn⟩ : Nonempty (Fin (P.H + 1) × Fin P.π ⊕ Fin P.firstRadius × Bool ⊕ Fin P.layoutScale ↪ BinaryVector P.T) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm, Nat.add_assoc] using h.routing_index_count_le_two_pow_T)
  have h0 : card (@Val.Index7 Val.empty2) = 0 := Fintype.card_eq_zero_iff.2 ⟨nofun⟩
  have hfac : card (@LocalRelation Val.empty2) = 6561 := by rw [@card_relations Val.empty2, h0]; simp
  obtain ⟨V₁, E, v1, v2, v3, -, hE, hEProp, hS⟩ := L Val.empty2 P.D₁ 1 (P.l + 1) P.I₁ P.Co P.coefficientScale P.no
    (k.a * P.I₁ + 1) P.γ₁ P.zetaEq nofun h.one_le_I_one h.three_le_two_pow_I_one h.one_le_Co h.K_mul_Co_le_first_aux_constant h.first_cubic_bound_le_no h.no_dvd_two_pow_l_succ h.K_mul_no_le_two_pow_l_succ h.first_scaled_no_le_D_one h.one_le_gamma_one h.gamma_one_le_two_pow_I_one le_rfl
    (by rw [hfac]; exact h.first_offset_lt_two_pow_first_width)
  have hPl : card (P.toLayout k ε ψ cn).Place2 = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.layoutScale) := by simp
  refine false_of_approximation_and_cells (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.constant_sum_mul_n_le_D)) (E := E) hψ
    (fun Kv _ => ?_) (fun z => ⟨(norm_antitone_denominator h.D_one_pos h.D1 _).trans (hE z).1, (hE z).2⟩) (fun f hf => ?_)
    fun j => gradedFamily h L hX hY hKAux hφ v1 v2 (by simpa [h0] using v3)
      (hEProp P.q₁ h.scaled_gamma_one_le_two_pow_l_succ (by rw [hfac]; exact h.first_offset_add_width_le_q_one) h.a_add_thousand_le_q_one h.l_succ_le_q_one) ε ψ cn j
  · obtain ⟨Θ, hR, hx⟩ := hΘ Kv
    exact ⟨Θ, by simpa [Nat.mul_assoc] using hR, hx⟩
  · have hSApplied := hS P.T' P.T P.y P.n₁ P.σ₁ ε (P.toLayout k ε ψ cn).Place2 ⟨P.Frame2 k, P.firstScale, 1, 1, P.c₁, P.σ₁⟩
      (fun b => cond b (16 * k.a * 2 ^ (k.a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.BlockIndex))) h.one_le_y
      (hPl ▸ h.rank_index_count_le_y) rfl h.scaled_y_le_two_pow_T_prime h.scaled_sigma_one_le_n_one h.D1 rfl (frame_flat_initial h) h.first_scale_cost_le_first_height h.first_admissible_scale (by rw [hPl]; exact h.first_combined_count_bound)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) f hf
    exact eval_of_tagged_product_expansion hSApplied le_rfl (by simp) h.b1 h.b2 (Nat.two_pow_pos _) h.first_index_card_le_two_pow_T h.H_succ_le_two_pow_b h.ten_pow_eight_le_T h.b_le_T h.first_construction_cost_le_size h.first_size_le_two_pow_T

end
end AuxiliaryTheory.SignedSumProduct
