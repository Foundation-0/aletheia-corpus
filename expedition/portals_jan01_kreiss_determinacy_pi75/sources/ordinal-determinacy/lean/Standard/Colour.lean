import Standard.Family

/-! A two-colouring on increasing sequences. The unary relation may be chosen
externally before the structures are assembled. No definability of the chosen
representative of a tail class is required. -/
namespace UniversalDet.Standard
noncomputable section

def trail (f : ℕ → Ord) (i : ℕ) : ℕ → Ord := fun n => f (i+n)
def later (f : ℕ → Ord) : ℕ → Ord := fun n => f (n+1)
def meet (f g : ℕ → Ord) := ∃ i j, trail f i = trail g j

variable {f g : ℕ → Ord}
theorem trail_more {i j : ℕ} (h : trail f i = trail g j) (k : ℕ) :
    trail f (i+k) = trail g (j+k) := by
  funext n
  simpa only [trail, Nat.add_assoc] using congrFun h (k+n)

theorem trail_next (f : ℕ → Ord) (i : ℕ) : trail (later f) i = trail f (i+1) := by
  funext n
  unfold trail later
  rw [show i+n+1 = i+1+n by omega]

theorem meet_next : meet (later f) = meet f := by
  funext g
  apply propext
  constructor
  · rintro ⟨i,j,h⟩
    rw [trail_next] at h
    exact ⟨_,_,h⟩
  rintro ⟨i,j,h⟩
  exact ⟨i,j+1,(trail_next f i).trans (trail_more h 1)⟩

def anchor (f : ℕ → Ord) := Classical.choose (show ∃ g, meet f g from ⟨f,0,0,rfl⟩)

theorem anchor_next : anchor (later f) = anchor f := by
  unfold anchor
  congr 1
  exact meet_next

def colour (f : ℕ → Ord) :=
  ∃ i j, trail f i = trail (anchor f) j ∧ i % 2 = j % 2

theorem no_shift (h : StrictMono f) : ¬ (colour f ↔ colour (later f)) := by
  intro same
  have bad : ¬ colour f := by
    intro a
    obtain ⟨i,j,e,p⟩ := a
    obtain ⟨k,l,t,q⟩ := same.mp ⟨i,j,e,p⟩
    rw [anchor_next,trail_next] at t
    have b := congrFun e l
    have c := congrFun t j
    unfold trail at b c
    rw [Nat.add_comm l j] at c
    have z := h.injective (b.trans c.symm)
    omega
  have t : meet f (anchor f) :=
    Classical.choose_spec (show ∃ g, meet f g from ⟨f,0,0,rfl⟩)
  obtain ⟨i,j,e⟩ := t
  have ne : i % 2 ≠ j % 2 := fun k => bad ⟨i,j,e,k⟩
  apply bad
  apply same.mpr
  refine ⟨i,j+1,?_,by omega⟩
  rw [anchor_next,trail_next]
  exact trail_more e 1

end
end UniversalDet.Standard
