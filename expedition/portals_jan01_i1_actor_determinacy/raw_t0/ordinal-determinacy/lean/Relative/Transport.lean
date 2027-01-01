import Relative.Collection

namespace VerificationMaster.Relative
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Pullback
variable {W D N I K U V P Q G H x y : Z} {j : Z → Z}
set_option maxHeartbeats 1300000

theorem image_measure (h : Hit D N I U P G j x) (v : IsMeasure D I V) :
    IsMeasure N (j I) (j V) := by
  apply measures_iff.mp
  rw [← h.measure_image (dom h.base)]
  exact (h.elem.mem v.internal (measures_internal h.zf (dom h.base))).mp (measures_iff.mpr v)

theorem lift_strict (h : Hit D N I U P G j x) (v : IsMeasure D I V)
    (k : Ketonen D I U V) :
    Ketonen N (j I) (j U) (j V) := by
  have m := h.zf
  have i := dom h.base
  have p := m.power _ i
  have l := measures_internal m i
  obtain ⟨F,f,g,t⟩ := k
  refine ⟨_,h.elem.maps f,?_,?_⟩
  · rw [← h.measure_image i]
    exact ((Expressible.mapping (0 : Fin 3) 1 2).transfer h.elem m.trans h.trans
      ![I,measures D I,F] (by intro a; fin_cases a; exact i; exact l; exact f)).mp g
  have c : Expressible (fun _ (z : Fin 6 → Z) => ∀ A ∈ z 0, A ∈ z 1 ↔ ∃ B ∈ z 2,
      TestSpec (z 3) (z 4) (z 5) A B) := by
    unfold TestSpec TA.At Slice
    firstOrder
  have r : ∀ A ∈ j (powers D I), A ∈ j U ↔ ∃ B ∈ j V,
      TestSpec (j I) (j (measures D I)) (j F) A B :=
    (c.transfer h.elem m.trans h.trans ![powers D I,U,V,I,measures D I,F]
      (by intro a; fin_cases a; exact p; exact h.base.internal; exact v.internal; exact i; exact l; exact f)).mp
      (fun A a => (t A a).trans (tested v).symm)
  rw [h.power i,h.measure_image i] at r
  exact fun A a => (r A a).trans (tested (image_measure h v))

theorem transfer (w : ModelsZFC W) (lr : IsLR W N) (ad : AD N) (t : Theta N K)
    (h : Hit D N I U P G j x) (l : Hit D N I V Q H j y) (b : j I ∈ K)
    (u : Uniform D U P) (v : Uniform D V Q) (games : ∀ i ∈ j I, CutTree.Available N i) :
    j U = j V ∨ Ketonen N (j I) (j U) (j V) ∨ Ketonen N (j I) (j V) (j U) := by
  rcases compare w lr ad t h l b u v games with e|e|e
  · exact .inl (congrArg j e)
  · exact .inr (.inl (lift_strict h l.base e))
  · exact .inr (.inr (lift_strict l h.base e))

end
end VerificationMaster.Relative
