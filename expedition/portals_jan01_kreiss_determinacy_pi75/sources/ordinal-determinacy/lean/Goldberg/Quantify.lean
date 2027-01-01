import Goldberg.Grid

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

theorem forall_cover (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (p : RealCover D I P)
    (a : DecideOn D (extend D A₀) (fun x => p₂ (arg D x) (ev P (param D x)))) :
    DecideOn D A₀ fun x => ∀ i ∈ I, p₂ x i := by
  apply DecideOn.iff (decide_all m dc ad (p₂ := fun x y => p₂ x (ev P y)) a)
  intro x _ _
  constructor
  · intro h i j
    obtain ⟨y,k,rfl⟩ := im_iff.mp (p.2.2 j)
    exact h _ k
  exact fun h _ j => h _ (value p.2.1 j)

theorem exists_cover (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (p : RealCover D I P)
    (a : DecideOn D (extend D A₀) (fun x => p₂ (arg D x) (ev P (param D x)))) :
    DecideOn D A₀ fun x => ∃ i ∈ I, p₂ x i := by
  apply DecideOn.iff (decide_some m dc ad (p₂ := fun x y => p₂ x (ev P y)) a)
  intro x _ _
  constructor
  · exact fun ⟨_,j,t⟩ => ⟨_,value p.2.1 j,t⟩
  rintro ⟨i,j,t⟩
  obtain ⟨y,k,rfl⟩ := im_iff.mp (p.2.2 j)
  exact ⟨_,k,t⟩

def TripleLaw (I R : Z) := ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I,
    (pair x y ∈ R ∧ pair y z ∈ R → pair x z ∈ R) ∧
    (pair x y ∉ R ∧ pair y z ∉ R → pair x z ∉ R)

theorem triple_law (I R : Z) : TripleLaw I R ↔ Desc I R ∧ Weak I R := by
  refine ⟨fun h => ⟨fun x i y j z k a b => (h x i y j z k).1 ⟨a,b⟩,
    fun x i y j z k a b => (h x i y j z k).2 ⟨a,b⟩⟩,?_⟩
  exact fun h x i y j z k => ⟨fun e => h.1 x i y j z k e.1 e.2,fun e => h.2 x i y j z k e.1 e.2⟩

theorem law_test (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (p : RealCover D I P) (d : Displays D I P G)
    (a : Positive D A₀) (r : ContinuousAt D A₀ f) :
    DecideOn D A₀ fun z => TripleLaw I (ev G (f z)) := by
  apply forall_cover m dc ad p
  apply forall_cover m dc ad p
  apply forall_cover m dc ad p
  have l := extend_pos m (extend_pos m (extend_pos m a))
  have u := ((r.shift m).shift m).shift m
  have x := ((param_cont (A₀ := extend D A₀) m).shift m).shift m
  have y := (param_cont (A₀ := extend D (extend D A₀)) m).shift m
  have xy := d.2 l x y u
  have xz := d.2 l x (param_cont m) u
  have yz := d.2 l y (param_cont m) u
  exact ((xy.and m yz).imp m xz).and m ((xy.neg.and m yz.neg).imp m xz.neg)

end
end VerificationMaster.Goldberg
