import Literature.Seeds
import SupportBase.Comparison
import Foundations.CopyTransport

namespace VerificationMaster.Relative
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open SmallRange Foundations Foundations.Construct Literature Literature.Pullback
variable {W D N I K U V P Q G H x y : Z} {j : Z → Z}
set_option maxHeartbeats 1300000

theorem indexed (lr : IsLR W D) : Indexed D := Support.covers lr

theorem collected (lr : IsLR W D) : Collect D U P :=
  collection_of_indexed lr.1.1 (indexed lr)

theorem below (lr : IsLR W N) (h : Hit D N I U P G j x) : Indexed D := by
  have m := h.zf
  have hc : j (Cantor D) = Cantor N := by
    change j (powers D omegaZ) = powers N omegaZ
    rw [h.power m.omega_mem,Copy.omega h.elem m h.trans]
  have he : j ∅ = ∅ := by simpa [natZ] using Copy.number h.elem m h.trans 0
  have r : Built D (Cantor D) ∅ ↔ Built N (j (Cantor D)) (j ∅) :=
    (built_code (0 : Fin 2) 1).transfer h.elem m.trans h.trans ![Cantor D,∅]
      (by intro i; fin_cases i; exact cantor_mem m; exact m.empty)
  rw [he,hc] at r
  have c := Support.internal_section lr
  have b := r.mpr (fun z i => (mem_sep.mp
    (show z ∈ sectionL N (Cantor N) ∅ from c ▸ i)).2)
  have d : D = sectionL D (Cantor D) ∅ :=
    ZFSet.ext fun z => ⟨fun a => mem_sep.mpr ⟨a,b _ a⟩,fun a => (mem_sep.mp a).1⟩
  intro X a
  obtain ⟨J,e,o,F,f,q⟩ := Support.enumerate m (cantor_mem m) m.empty
    (Support.cantor_trans m) (fixed := false) (.inr ⟨rfl,rfl⟩) d a
  refine ⟨_,e,o,_,f,?_⟩
  intro z i
  obtain ⟨k,p,s,t,_,r⟩ := q _ i
  exact ⟨_,p,_,t,r⟩

theorem los {α : Type} (lr : IsLR W N) (h : Hit D N I U P G j x)
    (u : Uniform D U P) (φ : Form α) (v : α → Unary D) :
    Truth D G φ v ↔ AE G fun z => Holds D φ (fun i => v i z) :=
  Pullback.los h.toSource u (collection_of_indexed h.zf (below lr h)) φ v

theorem compare (w : ModelsZFC W) (lr : IsLR W N) (ad : AD N) (t : Theta N K)
    (h : Hit D N I U P G j x) (l : Hit D N I V Q H j y) (b : j I ∈ K)
    (u : Uniform D U P) (v : Uniform D V Q) (games : ∀ i ∈ j I, CutTree.Available N i) :
    U = V ∨ Ketonen D I U V ∨ Ketonen D I V U :=
  h.compare l w lr ad t b u (collection_of_indexed h.zf (below lr h))
    v (collection_of_indexed h.zf (below lr h)) games

end
end VerificationMaster.Relative
