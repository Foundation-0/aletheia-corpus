import Literature.Bounds
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback

/-- Uniformization of set relations on a positive subdomain. -/
def Uniform (D U P : Z) :=
  ∀ A ∈ pos D U P, ∀ R ∈ D, R ⊆ prod A (Cantor D) →
    (∀ x ∈ A, ∃ y ∈ Cantor D, pair x y ∈ R) →
    ∃ B ∈ pos D U P, B ⊆ A ∧ ∃ F ∈ D, IsFunc B (Cantor D) F ∧ ∀ x ∈ B, pair x (ev F x) ∈ R

/-- Collection for set relations, in the range-bounding form. -/
def Collect (D U P : Z) :=
  ∀ A ∈ pos D U P, ∀ X ∈ D, ∀ R ∈ D, R ⊆ prod A X →
    (∀ x ∈ A, ∃ y ∈ X, pair x y ∈ R) →
    ∃ B ∈ pos D U P, B ⊆ A ∧ ∃ Y ∈ D, ImageOf D (Cantor D) Y ∧
       ∀ x ∈ B, ∃ y ∈ Y, pair x y ∈ R

variable {p : Z → Z → Prop}

theorem coded (m : ModelsZF D) (a : A ∈ D) (b : X ∈ D) (hp : Pred₂ D p) :
    ∃ R ∈ D, R ⊆ prod A X ∧
      ∀ x y, pair x y ∈ R ↔ x ∈ A ∧ y ∈ X ∧ p x y := by
  refine ⟨(prod A X).sep fun z => p (left z) (right z),?_,sep_subset,?_⟩
  · apply Rel.sep m (m.product a b)
    apply applyRel hp
    · unfold left; model
    unfold right; model
  intro x y
  simp only [mem_sep,pair_mem_prod,left_pair,right_pair,and_assoc]

theorem select_partial (m : ModelsZF D) (u : Uniform D U P) (c : Collect D U P)
    (a : A ∈ pos D U P) (hp : Pred₂ D p) (q : ∀ x ∈ A, ∃ y ∈ D, p x y) :
    ∃ B ∈ pos D U P, B ⊆ A ∧ ∃ F ∈ D, ∀ x ∈ B, p x (ev F x) := by
  have d := (mem_powers.mp (mem_sep.mp a).1).1
  obtain ⟨X,k,w⟩ := bound m d hp
  obtain ⟨R,r,s,e⟩ := coded m d k hp
  have o (x) (i : x ∈ A) : ∃ y ∈ X, pair x y ∈ R := by
    obtain ⟨y,t,h⟩ := w _ i (q _ i)
    exact ⟨_,t,(e x y).mpr ⟨i,t,h⟩⟩
  obtain ⟨B,b,l,Y,_,⟨f,v,_,onto⟩,t⟩ := c _ a _ k _ r s o
  have bd := (mem_powers.mp (mem_sep.mp b).1).1
  have hp' : Pred₂ D (fun x z => p x (ev f z)) := by
    unfold Pred₂
    exact applyRel hp (Tm.var _) (by model)
  obtain ⟨T,old,sub,eq⟩ := coded m bd (cantor_mem m) hp'
  have o' (x) (i : x ∈ B) : ∃ z ∈ Cantor D, pair x z ∈ T := by
    obtain ⟨y,y',h⟩ := t _ i
    obtain ⟨z,j,rfl⟩ := onto _ y'
    exact ⟨_,j,(eq x z).mpr ⟨i,j,((e _ _).mp h).2.2⟩⟩
  obtain ⟨C,hc,lt,g,hg,_,w'⟩ := u _ b _ old sub o'
  have j := (mem_powers.mp (mem_sep.mp hc).1).1
  refine ⟨_,hc,fun _ i => l (lt i),graphOn C (fun x => ev f (ev g x)),graph_mem m j (by model),?_⟩
  intro x hx
  rw [ev_graph hx]
  exact ((eq _ _).mp (w' _ hx)).2.2

end Pullback

end
end UniversalDet.Literature
