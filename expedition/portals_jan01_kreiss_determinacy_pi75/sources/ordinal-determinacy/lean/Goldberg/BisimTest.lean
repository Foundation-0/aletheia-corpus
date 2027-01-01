import Goldberg.Bisimulation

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
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}

theorem bisim_test (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (p : RealCover D I P) (d : Displays D I P G)
    (a : Positive D A₀) (r : ContinuousAt D A₀ f) (s : ContinuousAt D A₀ g)
    (b : ContinuousAt D A₀ h) :
    DecideOn D A₀ fun z => Bisim I (ev G (f z)) (ev G (g z)) (ev G (h z)) := by
  apply DecideOn.and m (embeds_test m dc ad p d a r s b)
  apply forall_cover m dc ad p
  apply forall_cover m dc ad p
  have l := extend_pos m (extend_pos m a)
  have x := (param_cont (A₀ := extend D A₀) m).shift m
  have y := param_cont (A₀ := extend D (extend D A₀)) m
  apply DecideOn.imp m (d.2 l x y ((b.shift m).shift m))
  apply forall_cover m dc ad p
  have t := extend_pos m l
  have u := param_cont (A₀ := extend D (extend D (extend D A₀))) m
  apply DecideOn.imp m (d.2 t (y.shift m) u (((s.shift m).shift m).shift m))
  apply exists_cover m dc ad p
  have w := extend_pos m t
  exact (d.2 w ((x.shift m).shift m) (param_cont m)
    ((((r.shift m).shift m).shift m).shift m)).and m
    (d.2 w (param_cont m) (u.shift m) ((((b.shift m).shift m).shift m).shift m))


theorem same_set_test (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (p : RealCover D I P) (d : Displays D I P G)
    (a : Positive D A₀) (r : ContinuousAt D A₀ f) (s : ContinuousAt D A₀ g)
    (u : ContinuousAt D A₀ h) (v : ContinuousAt D A₀ k) :
    DecideOn D A₀ fun z => SameSet D I (ev G (f z)) (ev G (g z)) (ev P (h z)) (ev P (k z)) := by
  apply exists_cover m dc ad d.1
  have l := extend_pos m a
  have b := param_cont (A₀ := extend D A₀) m
  exact (bisim_test m dc ad p d l (r.shift m) (s.shift m) b).and m
    (d.2 l (u.shift m) (v.shift m) b)

def FoundIn (D I R S x y : Z) :=
  ∃ z ∈ I, pair y z ∈ S ∧ SameSet D I R S x z

theorem found_in_test (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (p : RealCover D I P) (d : Displays D I P G)
    (a : Positive D A₀) (r : ContinuousAt D A₀ f) (s : ContinuousAt D A₀ g)
    (u : ContinuousAt D A₀ h) (v : ContinuousAt D A₀ k) :
    DecideOn D A₀ fun z => FoundIn D I (ev G (f z)) (ev G (g z)) (ev P (h z)) (ev P (k z)) := by
  apply exists_cover m dc ad p
  have l := extend_pos m a
  have b := param_cont (A₀ := extend D A₀) m
  exact (d.2 l (v.shift m) b (s.shift m)).and m
    (same_set_test m dc ad p d l (r.shift m) (s.shift m) (u.shift m) b)

end
end VerificationMaster.Goldberg
