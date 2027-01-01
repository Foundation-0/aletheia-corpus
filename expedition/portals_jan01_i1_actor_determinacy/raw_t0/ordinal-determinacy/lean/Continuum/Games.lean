import UniversalDet.WeakTransfer
import UniversalDet.WeakChoice
import UniversalDet.SuccessorProbe
import UniversalDet.NoNewPlays

/-! Countable here refers only to the external presentation of the ground.
LiteralClosed quantifies over chains whose graphs belong to that ground. -/
namespace CanonicalContinuum
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion
variable {B C X A P R t G : Z} {i : Seat}

theorem lift_win (sub : B ⊆ C) (old : OldPlays B C) (hx : X ∈ B)
    (w : Wins B X A i) : Wins C X A i := by
  obtain ⟨s,hs,h⟩ := w
  exact ⟨s,sub hs,fun x px => h x (old X hx x px)⟩

theorem referee_descent (o : Base B P R) (top : IsTop P R t) (gen : Generic B P R G)
    (cnt : (B : Set Z).Countable) (cl : LiteralClosed B P R)
    (hx : X ∈ B) (ha : A ∈ B) (win : Wins (extension B G) X A i) : Weak.Can B X A i := by
  obtain ⟨s,hs,w⟩ := win
  obtain ⟨τ,hτ,eq⟩ := (eval_extension _ _ _).mp hs
  apply Weak.of_prefix o top gen cnt cl hx ha hτ (s := s) eq
  intro x hx' follows
  have h := w x hx' follows
  cases i <;> exact h

theorem closed_win_iff (m : ModelsZFC B) (cnt : (B : Set Z).Countable)
    (o : GroundOrder B P R) (top : IsTop P R t) (cl : LiteralClosed B P R)
    (gen : Generic B P R G) (hx : X ∈ B) (ha : A ∈ B) :
    Wins (extension B G) X A i ↔ Wins B X A i := by
  have b : Base B P R := ⟨m.1,o⟩
  constructor
  · intro h
    exact (referee_descent b top gen cnt cl hx ha h).wins m (fun _ k => k)
      (fun _ _ _ k => k) hx
  · exact lift_win (b.ground gen) (b.old (dc_zfc m) cl gen (eval_extension _ _)) hx

/-- No determinacy assumption, even for the statement about undetermined games. -/
theorem outcomes (m : ModelsZF B) (hx : X ∈ B)
    (h : ∀ i, Wins C X A i ↔ Wins B X A i) :
    (WinnerIn C X A ↔ WinnerIn B X A) ∧
    (¬ WinnerIn C X A ↔ ¬ WinnerIn B X A) ∧
    ¬ (Wins C X A .first ∧ Wins C X A .second) := by
  have k : WinnerIn C X A ↔ WinnerIn B X A := or_congr (h .first) (h .second)
  exact ⟨k,not_congr k,fun ⟨f,s⟩ => exclusive m hx ((h _).mp f) ((h _).mp s)⟩

end CanonicalContinuum
