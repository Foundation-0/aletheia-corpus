module

public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.Placement.Stage
import AbcConjecture.Foundations.DiagonalArgument.Boxes.StableSort

@[expose] public section

namespace AbcFoundations.Diagonal.Place
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil

variable {J : Type} [Fintype J] {n : ℕ}

def Grouped {R : Type} (e : J ≃ Fin n) (k : J → R) : Prop :=
  ∀ s s' s'', e s ≤ e s' → e s' ≤ e s'' → k s = k s'' → k s' = k s

lemma sorter {C : Type} [Fintype C] [Nonempty C] (e : J ≃ Fin (n + 1)) {T : ℕ} (hn : n + 1 ≤ 2 ^ T)
    (hC : card C ≤ T + 1) : ∃ σ : (J → C → F) → J ≃ J, (∀ c : J → C → F, Grouped e fun s => c (σ c s)) ∧
      IsPlainNet (10 ^ 5 * (n + 1) * (T + 1) ^ 3) fun x : Bool × J × C → F =>
        ind (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t)) := by
  let ky := (Fintype.equivFin C).symm
  let f := fun (c : J → C → F) (p : Fin (n + 1)) => nv fun i => c (e.symm p) (ky i)
  obtain ⟨L, r, h1, h2, h3⟩ := stableSort_of_pairCheck (n := n) ky hn
  refine ⟨fun c => e.trans ((Tuple.sort (f c)).trans e.symm), fun c s s' s'' l l' k => ?_, ?_⟩
  · have m := Tuple.monotone_sort (f c)
    have k' : f c (Tuple.sort (f c) (e s)) = f c (Tuple.sort (f c) (e s'')) :=
      congrArg (fun r : C → F => nv fun i => r (ky i)) k
    have := binaryValue_injective (le_antisymm ((m l').trans k'.ge) (m l))
    exact funext (ky.surjective.forall.2 (congrFun this))
  have h4 := isPlainNet_pairCheckIndicator (J := Bool × Fin (n + 1)) (Kt := Fin T) (Kv := C) (N := 2 * (n + 1)) (k := T + 1) (b := 8 * (T + 1))
    (by simp) (by rw [pow_succ]; omega) (by simp; omega)
  have h5 : IsPlainNet _ (StableSortGraph (n := n + 1) ky) := plainNet_congr (isPlainNet_sum (h2.mul (h4.comp h1))) h3
  refine (plainNet_rename h5 fun y => (y.1, e.symm y.2.1, y.2.2)).mono ?_ fun x => ind_congr ?_
  · have a1 : (T + 1 + 1) ^ 2 ≤ (2 * (T + 1)) ^ 2 := by gcongr; omega
    have a2 : T + 1 ≤ (T + 1) ^ 3 := Nat.le_self_pow (by simp) _
    have a3 : n * (5 * (card C + T) + 3) ≤ (n + 1) * (13 * (T + 1) ^ 3) := by gcongr <;> omega
    have a4 : (n + 1) * T ≤ (n + 1) * (T + 1) ^ 3 := by gcongr; omega
    have a5 := Nat.mul_le_mul_left (2 * (n + 1) * (8 * (T + 1))) a1
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((n + 1) * (T + 1) ^ 3)]
  · simp only [e.symm.surjective.forall, Equiv.trans_apply, Equiv.apply_symm_apply, f]

variable {J' Kv : Type} {b s s' : ℕ} {Good : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}

lemma StageNet.fixed [Nonempty J] (h : StageNet Kv s Good φ) (k : J → Option (Fin b) → F) :
    IsRecordMovingNet Kv s (Good k) (φ k) :=
  IsPlainNet.comp h (g := fun x => Sum.elim x fun p => k p.1 p.2) (by rintro (_ | _); exacts [Lit.var _, Lit.const _])

lemma StageNet.sorted (h : StageNet Kv s Good φ) {σ : (J → Option (Fin b) → F) → J ≃ J}
    (h' : IsPlainNet s' fun x : Bool × J × Option (Fin b) → F =>
      ind (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t))) :
    IsRecordMovingNet Kv (card J * (b + 1) + (s' + s)) (fun c => Good (fun s => c (σ c s)) c) fun c => φ (fun s => c (σ c s)) c := by
  have n1 := h'.comp (g := fun (y : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F) i =>
    y (cond i.1 (.inr i.2) (.inl (.inl i.2.1, .inl i.2.2)))) fun _ => Lit.var _
  refine isPlainNet_mono (plainNet_elim_forced (plainNet_and n1 h) (fun x i => x (.inl (σ (fun a t => x (.inl a, .inl t)) i.1), .inl i.2))
    fun x u => ?_) (by simp)
  simp only [Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun H => funext fun i => H i.1 i.2, fun H _ _ => congrFun H _⟩).trans (and_congr_right ?_)
  rintro rfl
  rfl

end
end AbcFoundations.Diagonal.Place
