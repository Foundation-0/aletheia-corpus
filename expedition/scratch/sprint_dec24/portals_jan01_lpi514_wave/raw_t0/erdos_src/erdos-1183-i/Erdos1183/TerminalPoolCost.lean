import Erdos1183.TerminalPoolOffsets
import Erdos1183.TerminalMenuCost
import Erdos1183.TerminalMenu

/-! One occupancy estimate suffices for single, joint and adaptive
tests. It is uniform in the centres and all row steps. -/

namespace Erdos1183.Terminal.Run
open Finset Word Word.Layout Neighbourhood
open scoped Classical
noncomputable section

variable {γ : Type*} {K : ℤ → γ} {U : Layout}
variable {a b c f k l H M j r t : ℕ} {S : Finset ℕ} {P : Finset ℤ} {v : RunRow}

def contacts (K : ℤ → γ) (P : Finset ℤ) (M j : ℕ) :=
  blocked K P (offsetKeys K P j) M

theorem mem_contacts :
    t ∈ contacts K P M j ↔ t ≤ M ∧ ¬ Disjoint (offsetKeys K P t) (offsetKeys K P j) := by
  simp only [contacts,blocked,mem_filter,mem_range,Nat.lt_succ_iff]

theorem Occupancy.contacts (h : Occupancy K M f) (P : Finset ℤ) (j : ℕ) :
    (Run.contacts K P M j).card ≤ P.card*P.card*f :=
  (h.blocked P (offsetKeys K P j)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ card_image_le))

theorem contact_bits (h : U.RemoteSize a c b) (ha : a ≤ c) (hc : c ≤ H)
    (hm : M ≤ U.D c) (hp : Bits P.card r) (l j : ℕ) :
    Bits (contacts (U.plus H a l) P M j).card (r+r+aliasCost b c) :=
  ((hp.mul hp).mul (h.cell (s := 0) (Bits.sub (Bits.one _) (Nat.zero_le _)) 0
    (by decide : 1 ≤ 2))).sub ((plus_occupancy ha hc hm).contacts P j)

theorem ShortFibre.options_bits (F : ShortFibre U S M H a l k v)
    (h : U.RemoteSize a F.c b) (hs : Bits v.gaps b) (hk : Bits k b)
    (hq : Bits F.q b) (hp : 0 < F.q) :
    Bits F.options.card (choiceCost b F.c) :=
  (h.menu hs hk hq v.step).sub (choices_count _ M _ hp)

theorem pool_bits {I : Finset ℕ} (hs : Bits v.gaps b) (hi : Bits I.card r) :
    Bits (tripOffsets v I).card (b+r+3) := by
  have h2 : Bits 2 1 := le_rfl
  exact ((hs.succ.mul (h2.mul hi).succ).sub (tripOffsets_card v I)).mono (by omega)

theorem ShortFibre.contacts_bits (F : ShortFibre U S M H a l k v)
    (h : U.RemoteSize a F.c b) (hs : Bits v.gaps b) (hk : Bits k b)
    (hq : Bits F.q b) (hp : 0 < F.q) (j : ℕ) :
    Bits (contacts (U.plus H a l) (tripOffsets v F.options) M j).card
      (trialCost b F.c) := by
  have ht := pool_bits hs (F.options_bits h hs hk hq hp)
  have hh := contact_bits h F.ha F.hc F.width ht l j
  exact hh.mono (by unfold trialCost poolCost;omega)

end
end Erdos1183.Terminal.Run
