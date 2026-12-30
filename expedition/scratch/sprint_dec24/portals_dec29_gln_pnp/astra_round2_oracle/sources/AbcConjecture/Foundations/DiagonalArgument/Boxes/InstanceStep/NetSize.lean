module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.InstanceStep.Layout

@[expose] public section

namespace AbcFoundations.Diagonal.InstanceStep
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s s' : ℕ} {J Kt T T' ι : Type} [Fintype J] [Fintype Kt] [Fintype T] [Fintype T']
  {A : RemovalHostPair x w} {Lc : Trs J Kt T x w} (et : Kt ↪ T) (em : MaskIndex x ↪ Fin w) (e : (Option (AuxiliarySlotIndex x) ⊕ TransferKind₂ x) ⊕ T ↪ T')

lemma pc_Yf_comp (r : Bool × Ln x w → ι) : IsPlainNet (x * w) fun z : ι → F => FacesEqualIndicator fun q => z (r q) := by
  simpa [FacesEqualIndicator] using isPlainNet_forall fun k : Ln x w => isPlainNet_one_ind (.var (r (false, k))) (.var (r (true, k))) (.var (r (true, k)))
    fun a b _ => a = b

lemma pc_phi_comp (hA : ∀ b, IsPlainNet s (A b)) (c : Bool ⊕ Kt → ι) (u : MaskAndAuxiliaryIndex x w → ι) (σ : HalfAxisShareIndex x w → ι) (y : Ln x w → ι)
    (t : Bool × Ln x w → ι) : IsPlainNet (200 * (s + x * w + card (MaskAndAuxiliaryIndex x w) + card (HalfAxisShareIndex x w))) fun z : ι → F =>
      phi A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k)) fun k => z (t k) := by
  have : Nonempty ι := ⟨c (.inl true)⟩
  have a : ∀ b, IsPlainNet s fun z : ι → F => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) := fun b =>
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact .var _)
  exact isPlainNet_mono (plainNet_ite (.var _) (plainNet_ite (.var _) (a _) ((a _).mul (pc_Yf_comp t)))
    ((plainNet_and (isPlainNet_eq (fun _ => .var _) fun _ => .const _) (isPlainNet_eq (fun _ => .var _) fun _ => .const _)).mul (pc_Yf_comp t)))
    (by omega)

lemma pc_ind_flags_eq {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    IsPlainNet (card Q) fun z => ind ((fun q => z (f q)) = g z) := by
  refine (isPlainNet_forall (s := 1) (p := fun q z => z (f q) = g z q) fun q => ?_).mono (by simp)
    fun z => ind_congr funext_iff.symm
  rcases h q with h | ⟨a, b, h⟩ <;> simp only [h]
  exacts [isPlainNet_one_ind (.var (f q)) (.var (f q)) (.var (f q)) fun a _ _ => a = 0,
    isPlainNet_one_ind (.var (f q)) (.var a) (.var b) fun a b c => a = b * c]

lemma pc_net_size (hA : ∀ b, IsPlainNet s (A b)) (hL : ∀ κ, IsPlainNet s' (Lc κ)) :
    IsPlainNet (card (Bool × InstanceFlagPlace J x) + (card (Bool × InstanceFlagPlace J x) +
      (card J * (200 * (s + x * w + card (MaskAndAuxiliaryIndex x w) + card (HalfAxisShareIndex x w))) + card (TransferKind₂ x) * s'))) (LL A Lc) := by
  refine (pc_ind_flags_eq _ ?_).mul ((pc_ind_flags_eq (ι := InstanceBitIndex J Kt T x w) (fun q => .inl (.inr (.inr q))) ?_).mul
    ((isPlainNet_prod fun j => pc_phi_comp (ι := InstanceBitIndex J Kt T x w) hA (fun k => .inl (.inl (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inr k)))) (fun k => .inl (.inl (.inl (j, .inr k))))
      fun q => .inl (.inl (.inr (q.1, j, q.2)))).mul (isPlainNet_prod fun κ : TransferKind₂ x => (hL κ.2).comp ?_)))
  · rintro ⟨b, j | r⟩
    exacts [.inl fun _ => rfl, .inr ⟨_, _, fun _ => rfl⟩]
  · rintro ⟨b, j | r⟩
    exacts [.inr ⟨_, _, fun _ => rfl⟩, .inl fun _ => rfl]
  · rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact .var _

lemma variablesInRange_and_norm_instanceNet (hA : ∀ b y, VariablesInRange i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s))
    (hL : ∀ κ y, VariablesInRange (i + 1) (i + 1 + 1) (Lc κ y) ∧ nrm D (Lc κ y) ≤ 2 ^ s') (z : InstanceBitIndex J Kt T x w → F) :
    VariablesInRange i (i + 2) (LL A Lc z) ∧ nrm D (LL A Lc z) ≤ 2 ^ (card J * (2 * s) + card (TransferKind₂ x) * s') := by
  refine ⟨(IsSignOrZero.ind _).ep.mul ((IsSignOrZero.ind _).ep.mul (((Phi_size hA _ _).1.mono le_rfl (by omega)).mul
    (VariablesInRange.prod fun κ _ => (hL ..).1.mono (by omega) le_rfl))), ?_⟩
  rw [LL, mul_comm, ok1, mul_comm (ind _), pow_add]
  exact nrm_mul_ind (nrm_mul_ind (nrm_mul_le.trans (mul_le_mul (Phi_size hA _ _).2 (nrm_prod_pow fun κ => (hL ..).2)
    (nrm_nonneg ..) (by positivity))) _) _

lemma literal_rr (q : NewPairCheckItem J x × ((Bool ⊕ T') ⊕ Fin w)) : Lit fun z : InstanceBitIndex J Kt T x w → F => rr et em e z q := by
  have : Nonempty (InstanceBitIndex J Kt T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine literal_merge e _ ?_ q
  rintro ⟨⟨_ | r, j⟩ | κ, ((_ | _) | t) | t⟩ <;> first
    | exact .var _
    | exact Lit.dite (fun _ => .var _) fun _ => .const _

end
end AbcFoundations.Diagonal.InstanceStep
