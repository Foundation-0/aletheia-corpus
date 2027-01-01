import Coding.Wins

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000

open Stronger.Cone Boundary.ChoiceGame
variable {ι : Type}

/-- A winning response on either side, with the complement on the
second side. The only extra parameter in the formula is omega. -/
def Signed (D W A B : Z) := Win .first D W A B ∨ Win .second D W A B

theorem signed_code (w a b : ι) :
    Expressible (fun D v => Signed D (v w) (v a) (v b)) :=
  (win_code .first w a b).disj (win_code .second w a b)

theorem signed_compare (m : ModelsZF D) (ad : AD D) (h : A ∈ powers D (Cantor D))
    (k : B ∈ powers D (Cantor D)) : Signed D omegaZ A B ∨ Signed D omegaZ B A := by
  have ha := (mem_powers.mp h).1
  have hb := (mem_powers.mp k).1
  have c : Pred D (fun q => (side .first q ∈ A ↔ side .second q ∈ B)) := by
    have e := side_fn m .first
    have f := side_fn m .second
    generalize side Seat.first = l at e ⊢
    generalize side Seat.second = s at f ⊢
    model
  rcases determines m ad c with t|t
  · exact .inl (.inl ((win_iff m).mpr t))
  exact .inr (.inr ((win_iff m).mpr t))

theorem signed_trace (m : ModelsZF D) (k : B ∈ powers D (Cantor D))
    (h : Signed D omegaZ A B) : ∃ x ∈ Cantor D, trace D A x = B := by
  have r := (mem_powers.mp k).2
  rcases h with h|h
  · obtain ⟨σ,hs,w⟩ := (win_iff m).mp h
    have e := negative_real m hs
    obtain ⟨hx,b,d,_⟩ := links m 0 e e
    refine ⟨_,hx,?_⟩
    ext y
    simp only [trace,mem_sep,b,d,natZ_inj,responses_eq m _ hs]
    constructor
    · rintro ⟨_,⟨_,q,l,rfl,v⟩|⟨u,_⟩⟩
      · exact Iff.mp (w q l) v
      · contradiction
    intro yb
    obtain ⟨q,l,rfl⟩ := against_one m (r yb) hs
    exact ⟨r yb,.inl ⟨trivial,q,l,rfl,Iff.mpr (w q l) yb⟩⟩
  obtain ⟨σ,hs,w⟩ := (win_iff m).mp h
  have e := negative_real m hs
  obtain ⟨hx,b,d,_⟩ := links m 1 e e
  refine ⟨_,hx,?_⟩
  ext y
  simp only [trace,mem_sep,b,d,natZ_inj,responses_eq m _ hs]
  constructor
  · rintro ⟨_,⟨u,_⟩|⟨_,q,l,rfl,v⟩⟩
    · contradiction
    by_contra bad
    exact w q l (iff_of_false bad v)
  intro ya
  obtain ⟨q,l,rfl⟩ := against_two m (r ya) hs
  exact ⟨r ya,.inr ⟨trivial,q,l,rfl,fun e => w q l (iff_of_true ya e)⟩⟩

end
end VerificationMaster.Coding
