import UniversalDet.WeakTape
import UniversalDet.FinalModel

/-! Companion result only. All games of the **same** D, internally
weakly quasidetermined and externally determined in its restoration W.
No identification of D with the canonical model of W is used. -/
namespace UniversalDet.Construction
noncomputable section
open ZFSet Forcing Search.Code
variable {D W : Z} {Ω : Cardinal.{0}} {L : Language} {N : Z → Search.Code.Expanded}

theorem Witness.weak (w : Witness D W) : Weak.Universal D := by
  obtain ⟨U,G,P,R,cnt,u,cuts,e⟩ := w.presentation
  have games := w.games
  rw [e] at games
  exact Weak.of_games u cnt cuts games

/-- Version displaying the bound, requests, referee replies and
quantification over internal transcripts of the very same model. -/
theorem Witness.weak_by_tape (w : Witness D W) :
    ∀ X ∈ D, X.Nonempty → ∀ A, IsPayoff D X A →
    ∃ (b : Seat) (z : Weak.Program D X), z.code ∈ D ∧
      (∃ Q ∈ D, ∀ l r, z.ask l r ∈ Q ∧ (z.ask l r).Nonempty) ∧
      ∀ x : Play (Letter X), playZ x ∈ D → ∀ y : z.Tape, playZ y ∈ D →
        z.Correct b x y → Weak.Outcome b (playZ x) A := by
  intro X hx ne A h
  rcases w.weak X hx ne A h with ⟨z,win⟩|⟨z,win⟩
  · exact ⟨.first,z,z.internal w.ground,z.bounded w.ground hx,(z.wins_iff w.ground hx).mp win⟩
  · exact ⟨.second,z,z.internal w.ground,z.bounded w.ground hx,(z.wins_iff w.ground hx).mp win⟩

theorem obtain_weak_model (v : Vopenka Ω) (lit : Successor.Literature N L)
    (sol : SolovayInput) (n : NeemanAtExtendibles) :
    ∃ D W, Witness D W ∧ Weak.Universal D ∧
      (N W).carrier = Successor.next restoration L D := by
  obtain ⟨D,W,h,e⟩ := obtain_model v lit sol n
  exact ⟨D,W,h,h.weak,e⟩

theorem weak_companion (berkeley : BerkeleyInput) (solovay : SolovayInput)
    (neeman : NeemanAtExtendibles) (v : Vopenka Ω) :
    ∃ D W, Witness D W ∧ Weak.Universal D := by
  obtain ⟨_,_,lit⟩ := berkeley
  obtain ⟨D,W,h,k,_⟩ := obtain_weak_model v lit solovay neeman
  exact ⟨D,W,h,k⟩

end
end UniversalDet.Construction
