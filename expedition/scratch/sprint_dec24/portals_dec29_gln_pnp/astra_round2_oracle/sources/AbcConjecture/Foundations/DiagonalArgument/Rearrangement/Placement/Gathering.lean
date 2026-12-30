module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Arithmetic

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.nil

def partShift {l : ℕ} (L : Finset (Fin l)) (s : Bits l) : Bits l := ∑ i ∈ L, Pi.single i (s i)

lemma partShift_univ {l : ℕ} (s : Bits l) : partShift univ s = s := univ_sum_single s

lemma plainNet_partShift {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → Bits l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → Bits l} {u : (ι → F) → Bits l × Q → F} {v : (ι → F) → K → F},
      (∀ i, Lit (s · i)) → (∀ p, Lit (u · p)) → (∀ k, Lit (v · k)) →
      IsPlainNet (129 * #L * card (Bits l × Q) + card K) fun x =>
        ind (∀ k, v x k = u x ((r k).1 + partShift L (s x), (r k).2)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v _ hu hv
    refine (isPlainNet_forall fun k => isPlainNet_one_ind (hv k) (hu (r k)) (hv k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [partShift]
  | insert i L hi ih =>
    intro ι s u v hs hu hv
    have layer : IsPlainNet (card (Bits l × Q) * 128) fun x : ι ⊕ Bits l × Q → F => ind (∀ p : Bits l × Q, x (.inr p) =
        u (fun j => x (.inl j)) (p.1 + Pi.single i (s (fun j => x (.inl j)) i), p.2)) := by
      refine plainNet_congr (isPlainNet_forall fun p : Bits l × Q => pc4 (.var (.inr p)) ((hs i).ren .inl) ((hu p).ren .inl)
        ((hu (p.1 + Pi.single i 1, p.2)).ren .inl) fun w c a b => w = if c = 1 then b else a) fun x => ?_
      rcases f01 (s (fun j => x (.inl j)) i) with c | c <;> simp [c]
    have rest := ih (ι := ι ⊕ Bits l × Q) (u := fun x p => x (.inr p)) (fun i => (hs i).ren .inl) (fun _ => .var _)
      fun k => (hv k).ren .inl
    refine isPlainNet_mono (plainNet_elim_forced (plainNet_and layer rest) (fun x p => u x (p.1 + Pi.single i (s x i), p.2)) fun x w => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff (f := w)]
      refine and_congr_right fun e => ?_
      simp only [e, partShift, sum_insert hi, add_comm (Pi.single i (s x i) : Bits l), add_assoc]
    · rw [card_insert_of_notMem hi]
      exact le_of_eq (by ring)

lemma plainNet_barrel_shift {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → Bits l × Q) {s : (ι → F) → Bits l}
    {u : (ι → F) → Bits l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, Lit (s · i)) (hu : ∀ p, Lit (u · p))
    (hv : ∀ k, Lit (v · k)) :
    IsPlainNet (129 * l * card (Bits l × Q) + card K) fun x => ind (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa only [partShift_univ, card_univ, Fintype.card_fin] using plainNet_partShift r univ hs hu hv

lemma rc_gather {l T : ℕ} (τ : Bits l → Bits T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → Bits l × Q) :
    HasCoverNet (card (Bits l × Q) + ((129 * l * card (Bits l × Q) + card (Bits l × Q)) +
      (129 * l * card (Bits l × Q) + card K))) fun z : Bits T → Fin l ⊕ Bits l × Q ⊕ K → F =>
      ind (∀ g k, ∀ d, d = (r k).1 + (fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i => z (g + τ d) (.inl i), (r k).2)))) := by
  have stageA := plainNet_barrel_shift (ι := Bits T × ((Fin l ⊕ Bits l × Q ⊕ K) ⊕ Bits l × Q)) id
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (0, .inl (.inr (.inl p))))
    (v := fun w p => w (0, .inr p)) (fun _ => .var _) (fun _ => .var _) fun _ => .var _
  have stageBC := plainNet_barrel_shift (ι := Bits T × ((Fin l ⊕ Bits l × Q ⊕ K) ⊕ Bits l × Q)) r
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (τ p.1, .inr p))
    (v := fun w k => w (0, .inl (.inr (.inr k)))) (fun _ => .var _) (fun _ => .var _) fun _ => .var _
  refine rc_congr (rc_sum (rc_of (plainNet_and stageA stageBC))) le_rfl fun z => ?_
  simp only [prod_ind, add_zero, Sum.elim_inl, Sum.elim_inr, id, forall_and, forall_eq]
  refine (Diagonal.NetAux.sum_ind (fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2)))) fun y => ?_).symm
  rw [funext_iff]
  simp only [funext_iff]
  exact and_congr_right fun e => by simp only [e]

theorem gather' {T' l T : ℕ} (ε : Bits T' × Bits l ≃+ Bits T) (Q : Type) [Fintype Q] (S : Bits l → Prop) :
    IsSingleAdviceNet (1000 * (l + 1) * 2 ^ l * card Q) T fun x : Bits T → Bits l × Q ⊕ Q × {j // S j} → F =>
      ind (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  have hl : l ≤ T := by
    have h : 2 ^ (T' + l) = 2 ^ T := by simpa [pow_add] using Fintype.card_congr ε.toEquiv
    have := Nat.pow_right_injective le_rfl h
    omega
  have hK : card (Q × {j // S j}) ≤ card (Bits l × Q) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
    exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
  refine ⟨Fin l, inferInstance, _, fun _ g => (ε.symm g).2, by simpa using hl,
    rc_congr (rc_gather (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)) ?_ fun _ => rfl,
    fun _ x => ind_congr ?_⟩
  · rw [mul_assoc (1000 * (l + 1)), show 2 ^ l * card Q = card (Bits l × Q) by simp]
    nlinarith [Nat.zero_le (l * card (Bits l × Q))]
  have two : ∀ a b : Bits l, a + (b + a) = b := fun a b => funext fun i => by
    have : ∀ c e : F, c + (e + c) = e := by decide
    exact this _ _
  have two' : ∀ a b : Bits l, b + a + b = a := fun a b => by rw [add_comm, add_comm b a, two]
  rw [ε.surjective.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, forall_eq, Prod.forall, ← map_add, AddEquiv.symm_apply_apply,
    Prod.mk_add_mk, add_zero, two, two', Subtype.forall]

end
end AbcFoundations.Diagonal
