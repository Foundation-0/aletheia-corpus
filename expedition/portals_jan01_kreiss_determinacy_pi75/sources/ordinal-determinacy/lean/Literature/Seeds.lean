import Literature.Capture
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback

variable {j' : Z → Z}
namespace Hit

variable (h : Hit D N I U P G j' x) (l : Hit D N I V Q H j' y)
include h

theorem reflects_measure (T : Unary D) (b : IsMeasure N (j' I) (image j' x T)) :
    AE G fun z => IsMeasure D I (T z) := by
  have d := dom h.base
  have e := measures_internal h.zf d
  have r := measures_iff.mpr b
  rw [← h.measure_image d,← h.ground _ e,← h.belongs] at r
  obtain ⟨_,k,w⟩ := r
  exact ⟨_,k,fun _ z => measures_iff.mp (w _ z)⟩

include l

theorem lower (w : ModelsZFC W) (lr : IsLR W N) (ad : AD N)
    (t : Theta N K) (b : j' I ∈ K) (u : Uniform D U P) (c : Collect D U P)
    (game : CutTree.Available N (image j' x (seed h.old h.zf)))
    (lt : image j' y (seed l.old l.zf) ∈ image j' x (seed h.old h.zf)) :
    Ketonen D I V U := by
  obtain ⟨_,k,_,d,index⟩ := h.index w lr ad t b
  have ord := t.2.1.mem b
  obtain ⟨Y,g,p,q⟩ := h.capture w lr u c ord game lt
  obtain ⟨T,rfl⟩ := (mem_sep.mp g).2
  apply strict h.toSource l.base k d index T
  · apply (conj h.toSource).mp
    exact ⟨h.reflects_measure T p,(h.belongs _ T).mpr
      ((q.2 _ (h.in_range _) (ord.subset_of_mem h.in_base)).mp lt)⟩
  intro A a
  have e := (l.base.parts a).1
  have ht := l.base.onAlgebra a
  have sub : j' A ⊆ j' I := by
    have p := (h.elem.mem e (h.zf.power _ (dom h.base))).mp ht
    change j' A ∈ j' (powers D I) at p
    rw [h.power (dom h.base)] at p
    exact (mem_powers.mp p).2
  have inc := (q.2 _ (h.copy _ e) sub).mp ((l.realization ht).mp a)
  rw [← h.ground _ e,← h.belongs] at inc
  exact inc

theorem same (eq : image j' x (seed h.old h.zf) = image j' y (seed l.old l.zf)) : U = V := by
  ext A
  have w (a : A ∈ powers D I) : A ∈ U ↔ A ∈ V := by
    rw [h.realization a,l.realization a,eq]
  exact ⟨fun a => (w (h.base.onAlgebra a)).mp a,fun a => (w (l.base.onAlgebra a)).mpr a⟩

theorem compare (w : ModelsZFC W) (lr : IsLR W N) (ad : AD N) (t : Theta N K) (b : j' I ∈ K)
    (u : Uniform D U P) (c : Collect D U P) (v : Uniform D V Q) (d : Collect D V Q)
    (games : ∀ i ∈ j' I, CutTree.Available N i) :
    U = V ∨ Ketonen D I U V ∨ Ketonen D I V U := by
  have o := t.2.1.mem b
  rcases (o.mem h.in_base).mem_trichotomous (o.mem l.in_base) with z|z|z
  · exact .inr (.inl (l.lower h w lr ad t b v d (games _ l.in_base) z))
  · exact .inl (h.same l z)
  exact .inr (.inr (h.lower l w lr ad t b u c (games _ h.in_base) z))

end Hit

end Pullback

end
end UniversalDet.Literature
