module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Defs

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace CellLayout
variable (𝓛 : CellLayout)

def chain (A B : 𝓛.StrandState) (t : Fin (𝓛.H + 2)) : 𝓛.StrandState := fun g p => if p.1.1.val < t.val then B g p else A g p

lemma faces_eq_iff (c : Fin (𝓛.H + 1)) (s s' : 𝓛.StrandState) :
    (𝓛.cutAt c s).2 = (𝓛.cutAt c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g p
    exact h g ((c.succAbove p.1, p.2.1), p.2.2) (c.succAbove_ne p.1)

lemma eq_chain_iff (A B : 𝓛.StrandState) (sg : Fin (𝓛.H + 2) → 𝓛.StrandState) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.cutAt c (sg c.castSucc)).2 = (𝓛.cutAt c (sg c.succ)).2) ↔ sg = 𝓛.chain A B := by
  simp only [faces_eq_iff]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    funext t g p
    unfold chain
    split_ifs with ht
    · induction t using Fin.reverseInduction with
      | last => rfl
      | cast t ih => exact (h t g p (Fin.ne_of_lt ht)).trans (ih (Nat.lt_succ_of_lt ht))
    · induction t using Fin.induction with
      | zero => rfl
      | succ t ih =>
        exact (h t g p (Fin.ne_of_gt (not_lt.1 ht))).symm.trans (ih fun o => ht (Nat.lt_succ_of_lt o))
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c g p hp => ?_⟩
    · funext g p; simp [chain]
    · funext g p; simp [chain, p.1.1.2]
    · have hne := Fin.val_ne_of_ne hp
      simp only [chain, Fin.val_succ, Fin.val_castSucc]
      exact if_congr (by omega) rfl rfl

lemma cutAt_chain_castSucc_fst (A B : 𝓛.StrandState) (c : Fin (𝓛.H + 1)) :
    (𝓛.cutAt c (𝓛.chain A B c.castSucc)).1 = (𝓛.cutAt c A).1 := by
  funext g p; simp [cutAt, chain]

lemma cutAt_chain_succ_fst (A B : 𝓛.StrandState) (c : Fin (𝓛.H + 1)) :
    (𝓛.cutAt c (𝓛.chain A B c.succ)).1 = (𝓛.cutAt c B).1 := by
  funext g p; simp [cutAt, chain]

lemma line_id (A B : 𝓛.StrandState) (G : Fin (𝓛.H + 1) → 𝓛.CellVariable → 𝓛.CellVariable → WeightRing) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.StrandState, ind (sg 0 = A) * ind (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.cutAt c (sg c.castSucc)).1 (𝓛.cutAt c (sg c.succ)).1 *
        ind ((𝓛.cutAt c (sg c.castSucc)).2 = (𝓛.cutAt c (sg c.succ)).2) =
      ∏ c, G c (𝓛.cutAt c A).1 (𝓛.cutAt c B).1 := by
  have key : ∀ sg : Fin (𝓛.H + 2) → 𝓛.StrandState, ind (sg 0 = A) * ind (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.cutAt c (sg c.castSucc)).1 (𝓛.cutAt c (sg c.succ)).1 *
        ind ((𝓛.cutAt c (sg c.castSucc)).2 = (𝓛.cutAt c (sg c.succ)).2) =
      ind (sg = 𝓛.chain A B) *
        ∏ c : Fin (𝓛.H + 1), G c (𝓛.cutAt c (sg c.castSucc)).1 (𝓛.cutAt c (sg c.succ)).1 := fun sg => by
    rw [prod_mul_distrib, prod_ind, ind_mul, mul_comm (∏ c, _), ← mul_assoc, ind_mul,
      ind_congr (𝓛.eq_chain_iff A B sg)]
  rw [sum_congr rfl fun sg _ => key sg, sum_ind']
  simp only [cutAt_chain_castSucc_fst, cutAt_chain_succ_fst]
end CellLayout

end
end AbcFoundations.Diagonal
