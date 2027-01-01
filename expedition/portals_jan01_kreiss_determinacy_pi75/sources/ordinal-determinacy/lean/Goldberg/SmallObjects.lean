import Goldberg.WellGraphs

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

def wellpart (D I : Z) := (powers D (prod I I)).sep (Bottom D I)
def objects (D I : Z) := ⋃₀ (im (wellpart D I) (lengthOf D I))

theorem wellpart_old (m : ModelsZF D) (a : I ∈ D) : wellpart D I ∈ D := by
  have p := m.power _ a
  apply Rel.sep m (m.power _ (m.product a a))
  unfold Bottom
  model

theorem objects_old (m : ModelsZF D) (a : I ∈ D) : objects D I ∈ D := by
  have y : Fn D (lengthOf D I) := by
    unfold lengthOf
    apply Tm.image m (Tm.const a)
    apply score_term m a (Tm.var (some ())) (Tm.var none)
  have k := im_mem m (wellpart_old m a) y
  exact (show Fn D (fun z => ⋃₀ z) by model).val k

theorem object_iff :
    x ∈ objects D I ↔ ∃ R ∈ powers D (prod I I), Bottom D I R ∧ ∃ y ∈ I, score D I R y = x := by
  constructor
  · intro t
    obtain ⟨_,l,b⟩ := mem_sUnion.mp t
    obtain ⟨_,e,rfl⟩ := im_iff.mp l
    exact ⟨_,(mem_sep.mp e).1,(mem_sep.mp e).2,im_iff.mp b⟩
  rintro ⟨_,r,g,w⟩
  exact mem_sUnion_of_mem (im_iff.mpr w) (im_iff.mpr ⟨_,mem_sep.mpr ⟨r,g⟩,rfl⟩)

theorem objects_trans (m : ModelsZF D) (a : I ∈ D) : (objects D I).IsTransitive := by
  intro x t y e
  obtain ⟨R,r,g,b,u,rfl⟩ := object_iff.mp t
  have c := collapse_of_bottom m a (mem_powers.mp r).1 g
  obtain ⟨_,v,_,h⟩ := (c.members _ u _).mp e
  exact object_iff.mpr ⟨_,r,g,_,v,h⟩

theorem object_image (m : ModelsZF D) (a : I ∈ D) :
    x ∈ objects D I ↔ ∃ B ∈ D, B.IsTransitive ∧ ImageOf D I B ∧ x ∈ B := by
  constructor
  · intro t
    obtain ⟨R,r,g,b,u,rfl⟩ := object_iff.mp t
    have c := collapse_of_bottom m a (mem_powers.mp r).1 g
    refine ⟨_,c.target,c.trans,?_,(c.range _).mpr ⟨_,u,rfl⟩⟩
    exact image_fn m a (score_fn m a (mem_powers.mp r).1)
      (fun _ j => (c.range _).mpr ⟨_,j,rfl⟩) (fun _ j => (c.range _).mp j)
  rintro ⟨B,_,s,⟨F,f,h,p⟩,t⟩
  obtain ⟨R,r,q,w⟩ := Pullback.coded m a a (p := fun i j => ev F j ∈ ev F i) (by model)
  have v (x) (i : x ∈ I) (y) (j : y ∈ I) (e : pair x y ∈ R) := ((w _ _).mp e).2.2
  have g (x) (b : x ∈ I) (z) :
      z ∈ ev F x ↔ ∃ y ∈ I, pair x y ∈ R ∧ ev F y = z := by
    constructor
    · intro k
      obtain ⟨_,u,e⟩ := p _ (s _ (value h b) k)
      exact ⟨_,u,(w _ _).mpr ⟨b,u,by rwa [e]⟩,e⟩
    rintro ⟨_,l,y,rfl⟩
    exact v _ b _ l y
  obtain ⟨_,e,l⟩ := p _ t
  exact object_iff.mpr ⟨_,mem_powers.mpr ⟨r,q⟩,bottom_of_rank v,_,e,(collapse_unique m a r g e).trans l⟩

end
end VerificationMaster.Goldberg
