import Goldberg.Logic

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}

open CodesAD Stronger.Cone Boundary.ChoiceGame Companion

theorem eq_rep (m : ModelsZF D) : Represented D omegaZ (fun x y => x = y) := by
  have e : Explicit D (fun x y _ => x = y) := by
    unfold Explicit Pred left right
    model
  have st : Stable D omegaZ (fun x y _ => x = y) := by
    intro x y t f g h i j _ X Y _ q
    exact RealLim.eq i j X Y (q.map fun _ e => e.2.2.2)
  obtain ⟨_,r⟩ := (natural_bound m).empty
  exact represented (natural_bound m) e st fun _ _ _ _ =>
    ⟨fun z => ⟨_,r,z⟩,fun ⟨_,_,z⟩ => z⟩

theorem ContinuousAt.linked (m : ModelsZF D) (u : ContinuousAt D A₀ f)
    (v : ContinuousAt D A₀ g) (n : ℕ) :
    ContinuousAt D A₀ fun z => link D (natZ n) (f z) (g z) := by
  refine ⟨?_,fun _ j h => (links m n (u.2.1 _ j h) (v.2.1 _ j h)).1,?_⟩
  · have a := u.1
    have b := v.1
    exact (triple_fn m (natZ_mem m n)).use (g := fun t : Unit → Z => pair (f (t ())) (g (t ()))) (by model)
  intro x s i j l q
  exact RealLim.linked m n (u.2.1 _ i j) (v.2.1 _ i j) (u.2.2 i j l q) (v.2.2 i j l q)
    (q.map fun _ e => ⟨u.2.1 _ e.1 e.2,v.2.1 _ e.1 e.2⟩)

def Answers (D x y v : Z) := ∃ u ∈ responses D .second (col D (natZ 1) x),
  Game.side .first u = link D (natZ 2) (col D (natZ 1) x) v ∧ Game.side .second u = y

theorem answers (m : ModelsZF D) (dc : DC D) (ad : AD D) (d : Positive D A₀)
    (u : ContinuousAt D A₀ f) (v : ContinuousAt D A₀ g) (r : ContinuousAt D A₀ h) :
    DecideOn D A₀ fun z => Answers D (f z) (g z) (h z) := by
  have b := analytic m dc ad (fromSecond (natural_bound m) 2 (eq_rep m))
  have e := u.col_k m 1
  apply DecideOn.iff (Cross.pull m b d (e.linked m r 2) v)
  intro x i j
  obtain ⟨_,q,l,w⟩ := links m 2 (e.2.1 _ i j) (r.2.1 _ i j)
  simp only [Relates,q,l,w,true_and]
  exact ⟨by rintro ⟨_,_,rfl,z⟩; exact z,fun z => ⟨_,r.2.1 _ i j,rfl,z⟩⟩

end
end VerificationMaster.Goldberg
