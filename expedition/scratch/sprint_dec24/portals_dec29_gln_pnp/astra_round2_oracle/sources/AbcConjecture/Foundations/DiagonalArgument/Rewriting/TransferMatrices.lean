module

public import AbcConjecture.Foundations.DiagonalArgument.Rewriting.Pushforward

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open Fintype (card)
noncomputable section
variable {S : Type} [Fintype S] {D lo hi : ℕ}

def chainWt : {B : ℕ} → (Fin B → S → S → WeightRing) → (S → WeightRing) → S → WeightRing
  | 0, _, v => v
  | _ + 1, Tm, v => fun s => ∑ s', Tm 0 s s' * chainWt (fun c => Tm c.succ) v s'

lemma chain_succ {B : ℕ} (Tm : Fin (B + 1) → S → S → WeightRing) (v : S → WeightRing) (s : S) :
    chainWt Tm v s = ∑ s', Tm 0 s s' * chainWt (fun c => Tm c.succ) v s' := rfl

lemma sum_mul_chain_succ {B : ℕ} (u : S → WeightRing) (Tm : Fin (B + 1) → S → S → WeightRing) (v : S → WeightRing) :
    ∑ s, u s * chainWt Tm v s = ∑ s', (∑ s, u s * Tm 0 s s') * chainWt (fun c => Tm c.succ) v s' := by
  simp only [chain_succ Tm, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

lemma sum_fin_cons {n : ℕ} (G : (Fin (n + 1) → S) → WeightRing) :
    ∑ sg, G sg = ∑ s, ∑ sg : Fin n → S, G (Fin.cons s sg) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => S) _ _ fun _ => rfl).symm

lemma sum_path {B : ℕ} (u : S → WeightRing) (Tm : Fin B → S → S → WeightRing) (v : S → WeightRing) :
    ∑ sg : Fin (B + 1) → S, u (sg 0) * v (sg (.last B)) * ∏ c, Tm c (sg c.castSucc) (sg c.succ) =
      ∑ s, u s * chainWt Tm v s := by
  induction B generalizing u with
  | zero => rw [sum_fin_cons]; simp [chainWt]
  | succ B ih =>
    rw [sum_mul_chain_succ, ← ih, sum_fin_cons, sum_comm]
    refine sum_congr rfl fun sg _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [← Fin.succ_last, Fin.cons_succ, Fin.cons_zero, Fin.castSucc_zero, ← Fin.succ_castSucc]
    ring

lemma epochs_chainWt {B : ℕ} {Tm : Fin B → S → S → WeightRing} {v : S → WeightRing} (h : ∀ c s s', VariablesInRange lo hi (Tm c s s'))
    (hv : ∀ s, VariablesInRange lo hi (v s)) (s : S) : VariablesInRange lo hi (chainWt Tm v s) := by
  induction B generalizing s with
  | zero => exact hv s
  | succ B ih => exact VariablesInRange.sum fun s' _ => (h 0 s s').mul (ih (fun c => h c.succ) s')

lemma nrm_chain {B g m : ℕ} {Tm : Fin B → S → S → WeightRing} {v : S → WeightRing} (hS : card S ≤ 2 ^ g)
    (h : ∀ c s s', nrm D (Tm c s s') ≤ 2 ^ m) (hv : ∀ s, nrm D (v s) ≤ 2 ^ m) (s : S) :
    nrm D (chainWt Tm v s) ≤ 2 ^ (B * (g + m) + m) := by
  induction B generalizing s with
  | zero => simpa [chainWt] using hv s
  | succ B ih =>
    refine (nrm_sum_le _ _).trans ((sum_nrm_le_card hS fun s' =>
      nrm_mul_le_pow (h 0 s s') (ih (fun c => h c.succ) s')).trans (le_of_eq ?_))
    congr 1
    ring

end
end AbcFoundations.Diagonal
