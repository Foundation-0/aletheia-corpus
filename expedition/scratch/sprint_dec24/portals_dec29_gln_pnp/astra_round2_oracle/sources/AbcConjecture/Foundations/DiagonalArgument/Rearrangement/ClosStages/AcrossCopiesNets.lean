module

public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.ClosStages.AcrossCopiesSemantics
public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.ClosStages.Padding

@[expose] public section

namespace AbcFoundations.Diagonal.ClosStages
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil

variable {T η : ℕ} {ι Kt Kv : Type}

lemma card_crossCopyItem : card (CrossCopyItem T η) = 2 ^ T * 2 ^ η := by simp
lemma card_crossCopySlot : card (CrossCopySlot T η) = 2 * (2 ^ T * 2 ^ η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin]
  ring

namespace Geo
variable (G : Geo T η) {m : (ι → F) → CrossCopyItem T η → Bits η}
lemma literal_slotName (hm : ∀ i t, Lit (m · i t)) (s i t) : Lit fun x => G.nam s (m x) i t :=
  (hm i t).map (· + G.part s i.1 t)
lemma literal_mid [Nonempty ι] (hm : ∀ i t, Lit (m · i t)) (i t) : Lit fun x => G.mid (m x) i t := by
  simp only [mid_at]
  exact Lit.dite (fun _ => hm i _) fun _ => .const _

def two (col : (CrossCopyItem T η → Bits T) → CrossCopyItem T η → Bits η) (s : Bool) : CrossCopyItem T η → Bits η :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

lemma plainNet_control_across_copies (hc : ColourSt) (Kt : Type) [Fintype Kt] (hT : 5 ≤ T) (hη : η ≤ T) :
    ∃ m : (CrossCopyItem T η → Bool ⊕ Kt → F) → Bool → CrossCopyItem T η → Bits η, (∀ c, IsValidPairControl c → G.Ok c (m c)) ∧
    ∀ (ι : Type) (c : (ι → F) → CrossCopyItem T η → Bool ⊕ Kt → F) (o : (ι → F) → Bool → CrossCopySlot T η → Option (Bool × Fin η) → F),
      (∀ j t, Lit (c · j t)) → (∀ s p t, Lit (o · s p t)) →
      IsPlainNet (10 ^ 16 * (2 ^ T * 2 ^ η) * (card Kt + T) ^ 5) fun x => ind (o x = G.crossCopySlotControls (c x) (m (c x)) ∧ IsValidPairControl (c x)) := by
  have hJ : 2 ^ T * 2 ^ η ≤ 2 ^ (2 * T) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨col, h1, h2⟩ := names_col_of_names hc (CrossCopyItem T η) Kt (Fin T) (σ := 2 * T) (η := η) (card_crossCopyItem.trans_le hJ) (by omega)
  have ok : ∀ c, IsValidPairControl c → G.Ok c (G.two (col c)) := fun c h => by
    have n0 := (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
    refine ⟨?_, ?_⟩ <;> rintro (_ | _)
    exacts [(h2 c _ h).1, (h2 c _ h).1, n0, (h2 c _ h).2 _ (names_mid_of_names_fst n0)]
  refine ⟨fun c => G.two (col c), ok, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo true (0, 0, 0) none).choose⟩
  let B := Option Bool × CrossCopyItem T η × Fin η
  have lb : ∀ b j t, Lit fun x : ι ⊕ B → F => x (.inr (b, j, t)) := fun _ _ _ => .var _
  have lc' : ∀ j t, Lit fun x : ι ⊕ B → F => c (fun i => x (.inl i)) j t := fun j t => (lc j t).ren Sum.inl
  let m : (ι ⊕ B → F) → Bool → CrossCopyItem T η → Bits η := fun x s j t => x (.inr (some s, j, t))
  have ls : ∀ s j t, Lit fun x => G.src (m x) s j t := by
    rintro (_ | _) j t
    exacts [.const _, G.literal_mid (lb _) j t]
  have lp : ∀ (s : Bool) (j : CrossCopyItem T η) t, Lit fun x => cond s (G.nam false (m x false) j) j.2 t := by
    rintro (_ | _) j t
    exacts [.const _, G.literal_slotName (lb _) _ j t]
  have hM : 3 * (2 ^ T * 2 ^ η) ≤ 2 ^ (2 * T + 2) := by rw [pow_add]; omega
  refine isPlainNet_mono (plainNet_elim_forced (plainNet_and (plainNet_and
    (isPlainNet_forall fun s : Bool => h1 _ _ (fun x => G.src (m x) s) (fun x => m x s) lc' (ls s) (lb (some s)))
    (isPlainNet_lead (b := 10 * (card Kt + T)) (lab := fun x => G.nam true (m x true)) lc' (G.literal_slotName (lb _) _)
      (lb none) (card_crossCopyItem.le.trans (by omega)) hM (by simp; omega)))
    (isPlainNet_forall fun s : Bool => plainNet_isScatter (b := 10 * (card Kt + T)) (ν := fun x => G.slot (c fun i => x (.inl i)) (m x) s)
      (val := fun x i => rcd (cond s (G.nam false (m x false) i) i.2) fun t => x (.inr (none, i, t))) nm3
      (fun j => lc' j (.inl true)) (fun j => literal_nm3 (ls s j) (lc' j _) (G.literal_slotName (lb _) s j))
      (fun j => literal_record (lp s j) (lb none j)) (fun p t => (lo s p t).ren Sum.inl)
      ((congrArg₂ (· + ·) card_crossCopyItem card_crossCopySlot).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => p.1.elim (lead (c x) (G.nam true (G.two (col (c x)) true)) p.2.1 p.2.2)
      fun s => G.two (col (c x)) s p.2.1 p.2.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, lead_iff]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, e3⟩
      have e : m (Sum.elim x b) = G.two (col (c x)) := by
        have e0 : m (Sum.elim x b) false = col (c x) Prod.fst := e1 false
        funext s
        cases s
        · exact e0
        · exact (e1 true).trans (congrArg (fun y => col (c x) (G.mid y)) e0)
      rw [e] at e2 e3
      refine ⟨funext ?_, funext fun s => ?_, h⟩
      · rintro ⟨_ | s, j, t⟩
        exacts [congrFun₂ e2 j t, congrFun₃ e s j t]
      · simpa only [crossCopySlotControls, ← e2] using (isScatter_iff nm3_injective ((ok _ h).slot_inj s)).1 (e3 s)
    · rintro ⟨rfl, e, h⟩
      refine ⟨⟨?_, rfl, h⟩, fun s => (isScatter_iff nm3_injective ((ok _ h).slot_inj s)).2 (congrFun e s)⟩
      rintro (_ | _) <;> rfl
  · simp only [B, Fintype.card_prod (Option Bool), Fintype.card_prod (CrossCopyItem T η), card_crossCopyItem, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_option]
    have a1 : (card Kt + T + 2 * T + 1) ^ 5 ≤ (4 * (card Kt + T)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card Kt + T) ^ 3 ≤ (card Kt + T) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card Kt + T) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card Kt + T) ^ 5 = y, (card Kt + T) ^ 3 = z, (card Kt + T + 2 * T + 1) ^ 5 = w,
      2 ^ T * 2 ^ η = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]
end Geo

end
end AbcFoundations.Diagonal.ClosStages
