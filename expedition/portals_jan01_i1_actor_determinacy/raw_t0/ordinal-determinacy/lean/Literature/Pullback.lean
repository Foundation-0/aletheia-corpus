import Literature.FactorMap
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback


def pos (D U P : Z) := (powers D (Cantor D)).sep fun A => im A (ev P) ∈ U

def Generic (D U P G : Z) :=
  MeetsGround D (fun p => p ∈ pos D U P) (fun p q => p ⊆ q) G

theorem pos_old (m : ModelsZF D) (u : U ∈ D) (p : P ∈ D) : pos D U P ∈ D := by
  apply Rel.sep m (m.power _ (cantor_mem m))
  uniform

theorem refine (m : ModelsZF D) (u : IsMeasure D I U) (hp : P ∈ D) (a : A ∈ pos D U P)
    (b : X ∈ U) : ∃ Y ∈ pos D U P, Y ⊆ A ∧ ∀ x ∈ Y, ev P x ∈ X := by
  obtain ⟨q,t⟩ := mem_sep.mp a
  obtain ⟨d,s⟩ := mem_powers.mp q
  have r := (u.parts b).1
  let Y := A.sep fun y => ev P y ∈ X
  have y : Y ∈ powers D (Cantor D) :=
    mem_powers.mpr ⟨Rel.sep m d (by model),fun _ l => s (mem_sep.mp l).1⟩
  have e : im Y (ev P) = im A (ev P) ∩ X := by
    ext i
    rw [im_iff,mem_inter,im_iff]
    constructor
    · rintro ⟨z,l,rfl⟩
      exact ⟨⟨_,(mem_sep.mp l).1,rfl⟩,(mem_sep.mp l).2⟩
    rintro ⟨⟨z,l,rfl⟩,k⟩
    exact ⟨_,mem_sep.mpr ⟨l,k⟩,rfl⟩
  exact ⟨_,mem_sep.mpr ⟨y,e.symm ▸ u.inter _ t _ b⟩,sep_subset,fun _ l => (mem_sep.mp l).2⟩

theorem reflects (m : ModelsZF D) (u : IsMeasure D I U) (p : P ∈ D)
    (g : Generic D U P G) (q : Z → Prop) :
    AE U q ↔ AE G fun x => q (ev P x) := by
  constructor
  · rintro ⟨X,t,w⟩
    have b := (u.parts t).1
    let E := (pos D U P).sep fun A => ∀ x ∈ A, ev P x ∈ X
    have e : E ∈ D := Rel.sep m (pos_old m u.internal p) (by model)
    have d : Search.Code.Dense (fun x => x ∈ pos D U P) (fun a b => a ⊆ b) E := by
      refine ⟨fun _ a => (mem_sep.mp a).1,?_,?_⟩
      · intro A a
        obtain ⟨Y,y,s,h⟩ := refine m u p a t
        exact ⟨_,mem_sep.mpr ⟨y,h⟩,s⟩
      exact fun _ l _ k s => mem_sep.mpr ⟨k,fun _ a => (mem_sep.mp l).2 _ (s a)⟩
    obtain ⟨A,a,h⟩ := g.meet E e d
    exact ⟨_,a,fun _ r => w _ ((mem_sep.mp h).2 _ r)⟩
  rintro ⟨X,t,w⟩
  refine ⟨_,(mem_sep.mp (g.cond _ t)).2,?_⟩
  intro x a
  obtain ⟨i,k,rfl⟩ := im_iff.mp a
  exact w i k

theorem commute (m : ModelsZF D) (u : IsMeasure D I U) (p : P ∈ D)
    (g : Generic D U P G) :
    ∃ hp : Fn D (ev P),
      (∀ x y : Unary D, (Same U x y ↔ Same G (pre x hp) (pre y hp)) ∧
        (Boundary.Belongs U x y ↔ Boundary.Belongs G (pre x hp) (pre y hp))) ∧
      ∀ x (hx : x ∈ D), Same G (pre (Unary.ground hx) hp) (Unary.ground hx) := by
  refine ⟨by model,fun x y => ⟨reflects m u p g _,reflects m u p g _⟩,?_⟩
  intro x hx
  obtain ⟨A,t⟩ := g.nonempty
  exact ⟨_,t,fun _ _ => rfl⟩

end Pullback

end
end UniversalDet.Literature
