/- Reading edition
Shows that mapping nested generated subobjects by an injective integer matrix with entries
bounded by N lowers their score difference by at most a dimension-weighted log N term plus
explicit size and cardinality costs.
-/

module
public import P.AuxiliaryBounds.F.FrobeniusFamilyScoreInvariance
public import P.ZeroEstimates.R.RegularRepresentationAlgebra
public import P.ZeroEstimates.I.InjectiveMatrixDegreeDifferenceBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem score_diff_le_map_of_bounded_matrix {S S' : h.W.M.Sub κ} (hS : h.W.Generated S) (hS' : h.W.Generated S') (hle : S' ≤ S)
    (g : Matrix κ' κ (𝓞 L)) (hg : Function.Injective (reg2 h.ω g).mulVec) {N : ℕ} (hN : 1 ≤ N)
    (hEntriesBounded2 : entriesBoundedBy (intMatrixCast ℚ (reg2 h.ω g)) N) :
    h.normalizedDegreeScore S - h.normalizedDegreeScore S' - (FiniteRankModel.size2 S - FiniteRankModel.size2 S') * Real.log N -
        3 * sizeLogCost (Fintype.card κ + 2 * Fintype.card κ') -
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D) ≤
      h.normalizedDegreeScore (S.map (toF g)) - h.normalizedDegreeScore (S'.map (toF g)) := by
  have hMapCompat : ∀ T : h.W.M.Sub κ, h.e κ' (T.map (toF g)) = ArithmeticModel.mapIntMatrix (reg2 h.ω g) (h.e κ T) := by
    intro T
    rw [h.e_map, reg_toF_eq_map_intCast h.ω h.b h.b_eq]
  have key := ZeroEstimates.deg_sub_le_image_sub_of_injective h.deg (h.generated_e S hS) (h.generated_e S' hS') (OrderHomClass.mono (h.e κ) hle)
    (reg2 h.ω g) hg hN hEntriesBounded2
  rw [h.eqMap, h.eqMap, Fintype.card_prod, Fintype.card_prod] at key
  have hDNonempty : Nonempty h.D := h.ω.index_nonempty
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast Fintype.card_pos
  have hCardExprEq : sizeLogCost (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      (Fintype.card h.D : ℝ) * (sizeLogCost (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) := by
    have hc : Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
        (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D := by ring
    rw [hc]
    unfold sizeLogCost
    rcases Nat.eq_zero_or_pos (Fintype.card κ + 2 * Fintype.card κ') with h0 | h0
    · have hZero10 : (Fintype.card κ : ℝ) + 2 * Fintype.card κ' = 0 := by exact_mod_cast h0
      rw [h0]
      simp [hZero10]
    · have hZero10 : (0 : ℝ) < Fintype.card κ + 2 * Fintype.card κ' := by exact_mod_cast h0
      push_cast
      rw [show (2 : ℝ) * ((Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D) =
          (2 * (Fintype.card κ + 2 * Fintype.card κ')) * Fintype.card h.D  by ring,
        Real.log_mul (by positivity) hd.ne']
      ring
  rw [hCardExprEq] at key
  unfold normalizedDegreeScore
  rw [hMapCompat S, hMapCompat S']
  have hDivCardLe := div_le_div_of_nonneg_right key hd.le
  calc _ = (h.deg.deg (h.e κ S) - h.deg.deg (h.e κ S') -
          (Fintype.card h.D * FiniteRankModel.size2 S - Fintype.card h.D * FiniteRankModel.size2 S') * Real.log N -
          3 * ((Fintype.card h.D : ℝ) * (sizeLogCost (Fintype.card κ + 2 * Fintype.card κ') +
            (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)))) /
          Fintype.card h.D := by
        field_simp
        ring
    _ ≤ _ := hDivCardLe
    _ = _ := by ring

end Ext

end ZeroEstimates.Field
