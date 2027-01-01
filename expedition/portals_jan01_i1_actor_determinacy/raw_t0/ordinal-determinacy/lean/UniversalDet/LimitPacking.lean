import UniversalDet.LimitPackingSquare

/-!
# Products below an initial ordinal in a transitive ZF model

Strong induction on infinite initial ordinals. At each step enumerate
all smaller rectangles, then use the canonical least-pair list to
enumerate the entire square. All size witnesses are internal.
-/
namespace UniversalDet
noncomputable section
open ZFSet Iteration
variable {M : Z} {α β γ : Ord}

namespace Limit.Packing

def Square (M : Z) (α : Ord) := Lists M α.toZFSet (prod α.toZFSet α.toZFSet)

theorem smaller (m : ModelsZF M) (hg : γ.toZFSet ∈ M) (big : Ordinal.omega0 ≤ γ)
    (ih : ∀ b < γ, CardinalIn M b → Ordinal.omega0 ≤ b → Square M b)
    (h : α < γ) : ∃ i < γ, Lists M i.toZFSet (prod α.toZFSet α.toZFSet) := by
  induction α using WellFoundedLT.induction with
  | ind α rec =>
    have ha := low m hg h
    rcases lt_or_ge α Ordinal.omega0 with lt|le
    · obtain ⟨b,hb,c⟩ := finite_square m lt
      exact ⟨b,hb.trans_le big,c⟩
    by_cases card : CardinalIn M α
    · exact ⟨α,h,ih _ h card le⟩
    obtain ⟨b,hb,c⟩ := down ha card
    obtain ⟨i,hi,d⟩ := rec b hb (hb.trans h)
    have hB := low m ha hb
    exact ⟨i,hi,d.chain (c.square m hB ha) m (low m hg hi)
      (m.product hB hB) (m.product ha ha)⟩

theorem packing (m : ModelsZF M) (card : CardinalIn M γ) (big : Ordinal.omega0 ≤ γ) :
    Packs M γ ∧ Square M γ := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    have pack : Packs M γ := by
      intro a ha b hb
      have lt := max_lt ha hb
      obtain ⟨i,hi,f,hf,u,c⟩ := smaller m card.1 big
        (fun j hj w z => (ih j hj w z).2) lt
      refine ⟨i,hi,f,hf,u,?_⟩
      intro p hp
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hp
      exact c _ (pair_mem_prod.mpr ⟨sub (le_max_left a b) hx,sub (le_max_right a b) hy⟩)
    exact ⟨pack,at_cardinal m card big pack⟩

/-- Extra indices suffice in case of a non-initial ordinal. -/
theorem square (m : ModelsZF M) (hg : γ.toZFSet ∈ M) (big : Ordinal.omega0 ≤ γ) :
    Square M γ := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    by_cases card : CardinalIn M γ
    · exact (packing m card big).2
    obtain ⟨b,hb,c⟩ := down hg card
    have hB := low m hg hb
    have d : Lists M γ.toZFSet (prod b.toZFSet b.toZFSet) := by
      rcases lt_or_ge b Ordinal.omega0 with lt|ge
      · obtain ⟨i,hi,r⟩ := finite_square m lt
        exact r.adjust (sub (hi.le.trans big)) (fun _ k => k)
      · exact Lists.adjust (ih b hb hB ge) (sub hb.le) (fun _ k => k)
    exact d.chain (c.square m hB hg) m hg (m.product hB hB) (m.product hg hg)

end Limit.Packing

theorem Iteration.packs (m : ModelsZF M) (card : CardinalIn M γ) (big : Ordinal.omega0 ≤ γ) :
    Packs M γ := (Limit.Packing.packing m card big).1

theorem CardinalIn.limit (card : CardinalIn M γ) (m : ModelsZF M) (big : Ordinal.omega0 ≤ γ) :
    Order.IsSuccLimit γ := Limit.Packing.limit m card big

end
end UniversalDet
