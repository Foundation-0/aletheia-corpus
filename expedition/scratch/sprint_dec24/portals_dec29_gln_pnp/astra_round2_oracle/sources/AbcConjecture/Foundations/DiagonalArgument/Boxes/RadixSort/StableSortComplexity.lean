module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.RadixSort.Reduction
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.StableSort
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace AbcFoundations.Diagonal.RadixSort
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil

variable {I J J' Kt Kv Kv' : Type}

def IsStableSort [LinearOrder I] (f : I → ℕ) (σ : I → I) : Prop :=
  ∀ p q, p < q → f (σ p) < f (σ q) ∨ f (σ p) = f (σ q) ∧ σ p < σ q

def perm (σ : (I × Kv → F) → Equiv.Perm I) (x : I × Kv → F) (p : I × Kv) : F := x (σ x p.1, p.2)

def pad (e : J → J') (f : Kv' → Kv) (y : J × ((Bool ⊕ Kt) ⊕ Kv) → F) (p : J' × ((Bool ⊕ Kt) ⊕ Kv')) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma literal_pad [Nonempty J] (e : J → J') (f : Kv' → Kv) (p : J' × ((Bool ⊕ Kt) ⊕ Kv')) : Lit (pad e f · p) :=
  Lit.dite (fun _ => .var _) fun _ => .const _

lemma pad_apply {e : J → J'} (he : e.Injective) (f : Kv' → Kv) (y : J × ((Bool ⊕ Kt) ⊕ Kv) → F) (j k) :
    pad e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ i, e i = e j := ⟨j, rfl⟩
  rw [pad, dite_eq_left o, he o.choose_spec]

lemma pairCheckIndicator_pad {e : J → J'} (he : e.Injective) {f : Kv' → Kv} (hf : f.Surjective) (y : J × ((Bool ⊕ Kt) ⊕ Kv) → F) :
    PairCheckIndicator y = PairCheckIndicator (pad e f y) := by
  have h1 : PairCheckIndicator y = PairCheckIndicator fun p : J × ((Bool ⊕ Kt) ⊕ Kv') => y (p.1, p.2.map id f) := by
    simp only [PairCheckIndicator, hf.forall, Sum.map_inl, Sum.map_inr, id]
  rw [h1, pairCheckIndicator_eq_prod_of_cover (K := Unit) (fun _ (p : J × ((Bool ⊕ Kt) ⊕ Kv')) => y (p.1, p.2.map id f)) (pad e f y) fun _ => e]
  · simp
  · intro j hj
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, (pad_apply he ..).symm.trans hj, rfl⟩
    · simp [pad, o] at hj
  · intro _ i _
    simp only [pad_apply he]
    exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun j _ => ⟨fun o => he o, trivial⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma plainNetReduction_stableSortGraph [Nonempty Kv] (ky : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ) (hv : card Kv ≤ v) :
    PlainNetReduction (N * (5 * (h + τ) + 3)) (N * τ) (StableSortGraph (n := n + 1) ky) (PairCheckIndicator (J := Fin (2 * N)) (Kt := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, h1, h2, h3, h4⟩ := stableSort_of_pairCheck_signed ky (hn.trans hN)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
    (by simp; omega)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using hv)
  refine PlainNetReduction.target ⟨_, inferInstance, L, r, ?_, isPlainNet_mono h2 ?_, h3, h1, h4⟩ _ (literal_pad e _)
    (pairCheckIndicator_pad e.injective (Function.invFun_surjective e'.injective))
  · simpa using Nat.mul_le_mul_right τ hn
  · exact Nat.mul_le_mul_right _ (by omega)

lemma sort_red [Nonempty I] [Nonempty Kv] (ky : Fin h → Kv) (hI : card I ≤ N) (hN : N ≤ 2 ^ τ) (hv : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, IsStableSort (fun p => nv fun b => x (p, ky b)) (σ x)) ∧
      GraphReducesLocally (N * (5 * (h + τ) + 3)) (N * τ) (perm σ) (PairCheckIndicator (J := Fin (2 * N)) (Kt := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => nv fun b => x (o q, ky b)), fun x p q l => ?_, ?_⟩
  · obtain ⟨a, b⟩ := Tuple.eq_sort_iff.1 (rfl : Tuple.sort (fun q => nv fun b => x (o q, ky b)) = _)
    have l := o.symm.strictMono l
    exact (a l.le).lt_or_eq.imp id fun c => ⟨c, o.strictMono (b _ _ l c)⟩
  · refine ((plainNetReduction_stableSortGraph ky (e.symm.trans_le hI) hN hv).comp (fun (x : I × Kv ⊕ I × Kv → F) y =>
      x (cond y.1 Sum.inr Sum.inl (o y.2.1, y.2.2))) fun _ => .var _).congr fun x => ind_congr ?_
    rw [funext_iff, Prod.forall, o.surjective.forall]
    simp [perm]

end
end AbcFoundations.Diagonal.RadixSort
