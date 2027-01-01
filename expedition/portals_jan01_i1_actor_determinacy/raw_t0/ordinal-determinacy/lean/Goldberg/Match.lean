import Goldberg.Legality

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

theorem down_sound (r : Order D I R) (s : Order D I S) (b : EmbedsDown I R S B)
    (i : x ∈ I) (j : y ∈ I) (t : pair x y ∈ B) : score D I R x ⊆ score D I S y := by
  suffices ∀ a, ∀ x ∈ I, a = score D I R x → ∀ y ∈ I, pair x y ∈ B → a ⊆ score D I S y from
    this _ _ i rfl _ j t
  intro a
  induction a using ZFSet.inductionOn with
  | _ a ih =>
    intro x' e k y' l w z q
    subst a
    obtain ⟨u,d,f,rfl⟩ := r.prior e q
    obtain ⟨v,g,h,p⟩ := b _ e _ l w _ d f
    have a' := ih _ q _ d rfl _ g p
    have o := s.ordinal.mem (s.value l)
    rcases ((r.ordinal.mem (r.value d)).subset_iff_eq_or_mem (s.ordinal.mem (s.value g))).mp a' with z|z
    · rw [z]; exact s.lower l g h
    exact o.mem_trans z (s.lower l g h)

theorem less_height (r : Order D I R) (s : Order D I S) :
    lengthOf D I R ∈ lengthOf D I S ↔ LessHeight D I R S := by
  refine ⟨down_witness r s,?_⟩
  rintro ⟨B,_,b,y,j,l⟩
  have a : lengthOf D I R ⊆ score D I S y := by
    intro z q
    obtain ⟨x,i,rfl⟩ := im_iff.mp q
    obtain ⟨v,g,h,p⟩ := l _ i
    have e := down_sound r s b i g p
    rcases ((r.ordinal.mem (r.value i)).subset_iff_eq_or_mem (s.ordinal.mem (s.value g))).mp e with z|z
    · rw [z]; exact s.lower j g h
    exact (s.ordinal.mem (s.value j)).mem_trans z (s.lower j g h)
  rcases (r.ordinal.subset_iff_eq_or_mem (s.ordinal.mem (s.value j))).mp a with t|t
  · unfold lengthOf; rw [t]; exact s.value j
  exact s.ordinal.mem_trans t (s.value j)

theorem embeds_test (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (p : RealCover D I P) (d : Displays D I P G)
    (a : Positive D A₀) (r : ContinuousAt D A₀ f) (s : ContinuousAt D A₀ g)
    (b : ContinuousAt D A₀ h) :
    DecideOn D A₀ fun z => EmbedsDown I (ev G (f z)) (ev G (g z)) (ev G (h z)) := by
  apply forall_cover m dc ad p
  apply forall_cover m dc ad p
  have l := extend_pos m (extend_pos m a)
  have x := (param_cont (A₀ := extend D A₀) m).shift m
  have y := param_cont (A₀ := extend D (extend D A₀)) m
  apply DecideOn.imp m (d.2 l x y ((b.shift m).shift m))
  apply forall_cover m dc ad p
  have t := extend_pos m l
  have u := param_cont (A₀ := extend D (extend D (extend D A₀))) m
  apply DecideOn.imp m (d.2 t (x.shift m) u (((r.shift m).shift m).shift m))
  apply exists_cover m dc ad p
  have w := extend_pos m t
  exact (d.2 w ((y.shift m).shift m) (param_cont m)
    ((((s.shift m).shift m).shift m).shift m)).and m
    (d.2 w (u.shift m) (param_cont m) ((((b.shift m).shift m).shift m).shift m))

theorem height_test (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (p : RealCover D I P) (d : Displays D I P G)
    (a : Positive D A₀) (r : ContinuousAt D A₀ f) (s : ContinuousAt D A₀ g) :
    DecideOn D A₀ fun z => LessHeight D I (ev G (f z)) (ev G (g z)) := by
  apply exists_cover m dc ad d.1
  have l := extend_pos m a
  have b := param_cont (A₀ := extend D A₀) m
  apply DecideOn.and m (embeds_test m dc ad p d l (r.shift m) (s.shift m) b)
  apply exists_cover m dc ad p
  apply forall_cover m dc ad p
  apply exists_cover m dc ad p
  have v := extend_pos m (extend_pos m (extend_pos m l))
  have y := ((param_cont (A₀ := extend D (extend D A₀)) m).shift m).shift m
  have x := (param_cont (A₀ := extend D (extend D (extend D A₀))) m).shift m
  exact (d.2 v y (param_cont m) ((((s.shift m).shift m).shift m).shift m)).and m
    (d.2 v x (param_cont m) (((b.shift m).shift m).shift m))

end
end VerificationMaster.Goldberg
