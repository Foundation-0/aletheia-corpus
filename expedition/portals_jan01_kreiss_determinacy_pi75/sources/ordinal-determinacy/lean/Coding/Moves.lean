import Literature.Pairing

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000

open Stronger.Cone

def trace (D A x : Z) :=
  (Cantor D).sep fun y =>
    (col D (natZ 0) x = natZ 0 ∧ ∃ q ∈ responses D .first (col D (natZ 1) x),
      side .second q = y ∧ side .first q ∈ A) ∨
    (col D (natZ 0) x = natZ 1 ∧ ∃ q ∈ responses D .second (col D (natZ 1) x),
      side .first q = y ∧ side .second q ∉ A)

theorem trace_fn (m : ModelsZF D) :
    Fn D (fun p => trace D (left p) (right p)) := by
  have a := side_fn m .first
  have b := side_fn m .second
  have c := col_fn m (natZ_mem m 0)
  have d := col_fn m (natZ_mem m 1)
  have e := responses_fn m .first
  have h := responses_fn m .second
  have t := natZ_mem m 0
  have u := natZ_mem m 1
  have v := cantor_mem m
  unfold trace left right
  generalize side Seat.first = g at a ⊢
  generalize side Seat.second = j at b ⊢
  generalize col D (natZ 0) = s at c ⊢
  generalize col D (natZ 1) = r at d ⊢
  generalize responses D Seat.first = k at e ⊢
  generalize responses D Seat.second = l at h ⊢
  model

theorem compare (m : ModelsZF D) (ad : AD D) (h : A ∈ powers D (Cantor D))
    (k : B ∈ powers D (Cantor D)) :
    (∃ x ∈ Cantor D, trace D A x = B) ∨ (∃ x ∈ Cantor D, trace D B x = A) := by
  obtain ⟨ha,p⟩ := mem_powers.mp h
  obtain ⟨hb,r⟩ := mem_powers.mp k
  have c : Pred D (fun q => (side .first q ∈ A ↔ side .second q ∈ B)) := by
    have e := side_fn m .first
    have f := side_fn m .second
    generalize side Seat.first = l at e ⊢
    generalize side Seat.second = s at f ⊢
    model
  rcases determines m ad c with ⟨σ,hs,w⟩|⟨σ,hs,w⟩
  · have e := negative_real m hs
    obtain ⟨hx,b,d,_⟩ := links m 0 e e
    refine .inl ⟨_,hx,?_⟩
    ext y
    simp only [trace,mem_sep,b,d,natZ_inj,responses_eq m _ hs]
    constructor
    · rintro ⟨_,⟨_,q,l,rfl,v⟩|⟨u,_⟩⟩
      · exact (w q l).mp v
      · contradiction
    intro yb
    obtain ⟨q,l,rfl⟩ := against_one m (r yb) hs
    exact ⟨r yb,.inl ⟨trivial,q,l,rfl,(w q l).mpr yb⟩⟩
  have e := negative_real m hs
  obtain ⟨hx,b,d,_⟩ := links m 1 e e
  refine .inr ⟨_,hx,?_⟩
  ext y
  simp only [trace,mem_sep,b,d,natZ_inj,responses_eq m _ hs]
  constructor
  · rintro ⟨_,⟨u,_⟩|⟨_,q,l,rfl,v⟩⟩
    · contradiction
    by_contra bad
    exact w q l (iff_of_false bad v)
  intro ya
  obtain ⟨q,l,rfl⟩ := against_two m (p ya) hs
  exact ⟨p ya,.inr ⟨trivial,q,l,rfl,fun e => w q l (iff_of_true ya e)⟩⟩


end
end VerificationMaster.Coding
