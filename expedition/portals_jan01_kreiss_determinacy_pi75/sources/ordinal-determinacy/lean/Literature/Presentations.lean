import Literature.Reflect
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace ComparisonStep
open Propagation
variable {S T E R' U' V' : Z}


def PresentsAll (D C : Z) :=
  ∀ X ∈ D, ∃ K ∈ D, Listing.OrdinalTest K ∧ ∃ F ∈ D, ∀ y ∈ X,
    ∃ k ∈ K, ∃ r ∈ C, ∃ V ∈ D, Applies D F k V ∧ Applies D V r y

theorem presentations (m : ModelsZF D) :
    PresentsAll D (Cantor D) ↔ Pullback.Indexed D := by
  constructor
  · intro h X t
    obtain ⟨K,k,o,F,f,e⟩ := h _ t
    refine ⟨_,k,Listing.ordinal_iff.mp o,_,f,?_⟩
    intro y a
    obtain ⟨i,b,r,s,V,v,w,z⟩ := e _ a
    exact ⟨_,b,_,s,by rw [(applies m f).mp w,(applies m v).mp z]⟩
  intro h X t
  obtain ⟨K,k,o,F,f,e⟩ := h _ t
  refine ⟨_,k,Listing.ordinal_iff.mpr o,_,f,?_⟩
  intro y a
  obtain ⟨i,b,r,s,w⟩ := e _ a
  have v := (show Fn D (ev F) by model).val (m.trans _ k b)
  exact ⟨_,b,_,s,_,v,(applies m f).mpr rfl,(applies m v).mpr w⟩

theorem reflected {j' : Z → Z} (h : Pullback.Hit D N I U P G j' x)
    (a : Pullback.Indexed N) : Pullback.Indexed D := by
  have p : Expressible (fun W (v : Fin 1 → Z) => PresentsAll W (v 0)) := by
    unfold PresentsAll Listing.OrdinalTest Applies
    firstOrder
  have t : j' (Cantor D) = Cantor N := by
    unfold Cantor
    rw [h.power h.zf.omega_mem,h.omega]
  have y : PresentsAll N (j' (Cantor D)) := t.symm ▸ (presentations h.target).mpr a
  exact (presentations h.zf).mp ((p.transfer h.elem h.zf.trans h.trans (fun _ => Cantor D)
    (fun _ => cantor_mem h.zf)).mpr y)

def GenericPoints (D N I : Z) (j : Z → Z) :=
  ∀ U, IsMeasure D I U → ∃ P G x, Pullback.Hit D N I U P G j x ∧ Pullback.Uniform D U P

theorem linear {j' : Z → Z} (w : ModelsZFC W) (lr : IsLR W N) (ad : AD N)
    (t : Theta N K) (b : j' I ∈ K) (p : Pullback.Indexed N)
    (games : ∀ i ∈ j' I, Pullback.CutTree.Available N i)
    (g : GenericPoints D N I j') : Total D I := by
  intro U V u v
  obtain ⟨_,_,_,h,x⟩ := g _ u
  obtain ⟨_,_,_,r,y⟩ := g _ v
  have d := reflected h p
  exact h.compare r w lr ad t b x (Pullback.collection_of_indexed h.zf d)
    y (Pullback.collection_of_indexed h.zf d) games

end ComparisonStep

end
end UniversalDet.Literature
