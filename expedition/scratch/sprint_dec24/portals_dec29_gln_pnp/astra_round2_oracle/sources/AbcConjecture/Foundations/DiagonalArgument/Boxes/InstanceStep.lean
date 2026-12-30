module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Transfer
import AbcConjecture.Foundations.DiagonalArgument.Boxes.InstanceStep.NetSize
import AbcConjecture.Foundations.DiagonalArgument.Boxes.InstanceStep.CutBound
import AbcConjecture.Foundations.DiagonalArgument.Boxes.InstanceStep.BitCounts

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
variable [Val]

abbrev IVar (J Kt : Type) (x w : ℕ) := J × ((Bool ⊕ Kt) ⊕ Ln x w) ⊕ Bool × J × Ln x w

def Inst (D i : ℕ) (p : UseSizes) (x w s C : ℕ) : Prop := ∀ (J Kt : Type) [Fintype J] [Fintype Kt] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card Kt ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ (A₁ A₂ J' Fl Nm : Type) (_ : Fintype A₁) (_ : Fintype A₂) (_ : Fintype J') (_ : Fintype Fl) (_ : Fintype Nm)
    (F₁ : (IVar J Kt x w → F) → (A₁ → F) → WeightRing) (Lc : ((IVar J Kt x w ⊕ A₁) ⊕ A₂ → F) → WeightRing)
    (r : ((IVar J Kt x w ⊕ A₁) ⊕ A₂ → F) → J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F)
    (f₁ : Bool → Fl → A₁) (f₂ : Bool → Fl → A₂) (nm : ((IVar J Kt x w ⊕ A₁) ⊕ A₂ → F) → Nm → F),
    card A₁ + card A₂ ≤ C * N * w ∧ card J' ≤ 100 * (x + 2) ^ 2 * N ∧ card Fl ≤ C * N ∧ card Nm ≤ C * N * (τ + 1) ∧
    IsPlainNet (C * N * (s + w)) Lc ∧ (∀ z, VariablesInRange i (i + 2) (Lc z) ∧ nrm D (Lc z) ≤ 2 ^ (C * N * (s + w))) ∧
    (∀ j, Lit (r · j)) ∧
    Exp D i p N (C * N * w) (fun z : IVar J Kt x w → F => PairCheckIndicator (fun j => z (.inl j)) *
      ind (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) F₁ (fun _ a c => wt fun j => a (f₁ c j)) ∧
    Exp D (i + 1) p (C * N) (C * N * (s + w)) (fun z : (IVar J Kt x w → F) × (A₁ → F) => F₁ z.1 z.2)
      (fun z a => Lc (Sum.elim (Sum.elim z.1 z.2) a) * PairCheckIndicator (r (Sum.elim (Sum.elim z.1 z.2) a)))
      (fun _ a c => wt fun j => a (f₂ c j)) ∧
    (∀ z z', nm z = nm z' → (∀ j, r z (j, .inl (.inl true)) = r z' (j, .inl (.inl true))) ∧
      ∀ c j, z (.inl (.inr (f₁ c j))) = z' (.inl (.inr (f₁ c j))) ∧ z (.inr (f₂ c j)) = z' (.inr (f₂ c j))) ∧
    ∀ ν, ∃ b : Bool → ℝ, (∀ h, Cut (Sum.elim (fun _ => false) fun q : Bool × J × Ln x w => q.1 == h) (b h)
        fun z : IVar J Kt x w → F => ∑ a₁, ∑ a₂, ind (nm (Sum.elim (Sum.elim z a₁) a₂) = ν) *
          (Lc (Sum.elim (Sum.elim z a₁) a₂) * PairCheckIndicator (r (Sum.elim (Sum.elim z a₁) a₂)))) ∧
      ∀ z, nm z = ν → Lc z * PairCheckIndicator (r z) ≠ 0 → b false + b true ≤ 2 * (card J * (x * w)) + 9 * N * w -
        wt (fun j => r z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
          ∑ c, (wt (fun j => z (.inl (.inr (f₁ c j)))) + wt fun j => z (.inr (f₂ c j)) : ℕ)

open InstanceStep in
theorem inst_of (x C₁ : ℕ) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : UseSizes) (w s : ℕ), WireRemoval D i p x w s →
    (∀ x' ≤ x + 1, AnonymousTransfer D (i + 1) p (x + 1) x' w s (2 * (x + 2)) C₁) → Inst D i p x w s C := by
  refine ⟨2000 * (x + 2) ^ 2 * (C₁ + 1),
    fun V D i p w s ⟨A, r1, r2, r3, r4, r5, r6⟩ tr J Kt _ _ N k τ hJ hN hT hk hw => ?_⟩
  have q := le_sq (x := x)
  have c1 : 3 * x + 8 + C₁ ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.mul_le_mul_right C₁ q]
  have c2 : 100 * (x + 2) ^ 2 ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.zero_le ((x + 2) ^ 2 * C₁)]
  have n1 := size_le (C₁ := C₁) (s := s) (x := x) (w := w) hJ
  have n2 := norm_le (C₁ := C₁) (s := s) (x := x) (w := w) hJ
  generalize 2000 * (x + 2) ^ 2 * (C₁ + 1) = C at *
  have w1 : C + τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 1 ≤ C by omega)]
  choose Lc t1 t2 t3 using fun c : Fin (x + 2) => tr c (Nat.le_of_lt_succ c.2) J Kt N k τ hJ hN hT hk
    ((Nat.mul_le_mul_right _ (by omega)).trans hw)
  obtain ⟨et⟩ := Function.Embedding.nonempty_of_card_le (α := Kt) (β := Fin (τ + C₁)) (by simp; omega)
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := MaskIndex x) (β := Fin w) (by simp; omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := (Option (AuxiliarySlotIndex x) ⊕ TransferKind₂ x) ⊕ Fin (τ + C₁))
    (β := Fin (τ + C)) (by simp; omega)
  have tc : TrCut Lc (N * w / (2 * (x + 2))) := fun κ c v α => ((t3 κ c v).2.2.2 α).mono (le_of_eq (by
    simp only [gain]; push_cast; ring))
  refine ⟨A1 J x w, A2 J (Fin (τ + C₁)) x w, NewPairCheckItem J x, InstanceFlagPlace J x, TermLabelBitIndex J Kt x, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, FirstExpansionTerm A, LL A Lc, rr et em e, fun c j => .inr (c, j), fun c j => .inr (c, j),
    fun z q => z (nmI q), (card_A hJ (by omega) (by omega)).trans (by gcongr), card_newPairCheckItem_le hJ,
    (card_instanceFlagPlace_le hJ).trans (Nat.mul_le_mul_right _ (by omega)), (card_termName_le hJ hT).trans (by gcongr),
    isPlainNet_mono (pc_net_size r1 t1) (n1 (by omega)), fun z => (variablesInRange_and_norm_instanceNet r2 t2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two n2.1), literal_rr et em e, (first_expansion_with_flags r3 r4 r5).mono hJ (Nat.zero_le _),
    (second_expansion_with_flags Lc et em e r4 r2 fun κ c v => (t3 κ c v).1).mono ?_ n2.2, name_fixes et em e, fun ν =>
    ⟨_, name_cut Lc et em e r3 r4 r6 tc (fun κ c v => (t3 κ c v).2.2.1) ν, fun z hz h => ?_⟩⟩
  · rw [card_transferKind, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · subst hz
    have := name_bound et em e r4 (fun κ c v => (t3 κ c v).2.1) hJ h
    rw [Fintype.sum_bool, add_comm] at this
    exact this

end
end AbcFoundations.Diagonal
