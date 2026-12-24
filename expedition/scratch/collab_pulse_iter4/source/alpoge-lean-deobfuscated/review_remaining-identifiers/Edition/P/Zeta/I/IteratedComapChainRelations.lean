/- Reading edition
Defines a chain by repeatedly intersecting with comaps of zero, shows it stays closed and
monotone, and telescopes the relation between two nested subspaces into a sum over chain
steps.
-/

module

public import P.Zeta.L.LocalDefectAndRelativeIndexLemmas

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.BlockChain

open AuxiliaryTheory

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def comapChain (T : Closed2) (S : T.Sub ι) (r : ℕ → Matrix κ ι ℤ) : ℕ → T.Sub ι
  | 0 => S
  | t + 1 => comapChain T S r t ⊓ SubmoduleModel.Sub.comap2 (r t) ⊥

theorem chain_mem_closed (T : Closed2) {S : T.Sub ι} (hS : S ∈ T.C ι) (r : ℕ → Matrix κ ι ℤ) (t : ℕ) :
    comapChain T S r t ∈ T.C ι := by
  induction t with
  | zero => exact hS
  | succ t ih => exact T.inf_comap (r t) (comapChain T S r t) ih ⊥ (T.bot_mem' κ)

theorem chain_of_normal_mono (T : Closed2) {S S' : T.Sub ι} (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (t : ℕ) :
    comapChain T S' r t ≤ comapChain T S r t := by
  induction t with
  | zero => exact h
  | succ t ih => exact inf_le_inf_right _ ih

theorem sum_rel_chain_add_eq (T : Closed2) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (n : ℕ) :
    ∑ t ∈ Finset.range n, T.rel ((comapChain T S r t).map (r t)) ((comapChain T S' r t).map (r t)) +
      T.rel (comapChain T S r n) (comapChain T S' r n) = T.rel S S' := by
  induction n with
  | zero => simp [comapChain]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, ← ih]
    congr 1
    exact (rel_eq_rel_map_add_rel_kernel T (chain_mem_closed T hS r n) (chain_mem_closed T hS' r n) (chain_of_normal_mono T h r n) (r n)).symm

theorem sum_rel_chain_le (T : Closed2) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (n : ℕ) :
    ∑ t ∈ Finset.range n, T.rel ((comapChain T S r t).map (r t)) ((comapChain T S' r t).map (r t)) ≤
      T.rel S S' := by
  rw [← sum_rel_chain_add_eq T hS hS' h r n]
  exact le_self_add

end ZetaTheory.Probabilistic.BlockChain
