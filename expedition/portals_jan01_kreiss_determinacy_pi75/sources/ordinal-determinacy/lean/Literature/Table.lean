import Literature.Changes
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback

variable {j' : Z → Z}

theorem measure_table (m : ModelsZF D) (s : I ∈ D) (v : V ∈ D) :
    V ∈ measures D I ↔ (∀ B ∈ V, B ∈ powers D I) ∧
      Decides I (powers D I) V ∧ Meets I (traces D I) V := by
  rw [measures_iff,decides_iff]
  refine ⟨fun u => ⟨fun _ t => u.onAlgebra t,u.decides,?_⟩,
    fun t => from_tests m s v (fun _ => t.1 _) t.2.1 t.2.2⟩
  intro A a
  obtain ⟨B,b,k⟩ := u.common m a
  obtain ⟨_,r⟩ := u.nonempty b
  exact ⟨_,(u.parts b).2 r,fun _ e l => k _ e l r⟩

namespace Hit
variable (h : Hit D N I U P G j' x)
include h

theorem count_image (a : A ∈ D) : j' (traces D A) = traces N (j' A) := by
  unfold traces
  rw [h.count (A := powers D A) (h.zf.power _ a),h.power a]

theorem measure_image (a : A ∈ D) : j' (measures D A) = measures N (j' A) := by
  have p : Expressible (fun W (v : Fin 4 → Z) =>
      ∀ Y ∈ W, Y ∈ v 0 ↔ (∀ B ∈ Y, B ∈ v 2) ∧
        Decides (v 1) (v 2) Y ∧ Meets (v 1) (v 3) Y) := by
    unfold Decides Meets Opposite Hits
    firstOrder
  have o := h.zf.power _ a
  have y := measures_internal h.zf a
  have b := countable_in h.zf o
  have e : ∀ Y ∈ N, Y ∈ j' (measures D A) ↔ (∀ B ∈ Y, B ∈ j' (powers D A)) ∧
      Decides (j' A) (j' (powers D A)) Y ∧ Meets (j' A) (j' (traces D A)) Y :=
    (p.transfer h.elem h.zf.trans h.trans ![measures D A,A,powers D A,traces D A]
       (by intro i; fin_cases i; exact y; exact a; exact o; exact b)).mp
       fun _ t => measure_table h.zf a t
  rw [h.power a,h.count_image a] at e
  have r (Y) (t : Y ∈ N) := (e _ t).trans (measure_table h.target (h.elem.maps a) t).symm
  ext Y
  exact ⟨fun q => (r _ (h.trans _ (h.elem.maps y) q)).mp q,
    fun q => (r _ (measures_iff.mp q).internal).mpr q⟩

theorem space (u : Uniform D U P) (c : Collect D U P) (a : A ∈ D) :
    CaptureSpace N (j' A) N (range D N j' x) := by
  have o := h.zf.power _ a
  have p := h.target.power _ (h.elem.maps a)
  refine ⟨h.target,fun _ t => t,h.hull u c,h.copy _ a,?_,?_,?_,
    h.target.power _ (h.target.product h.target.omega_mem p)⟩
  · exact h.omega ▸ h.copy _ h.zf.omega_mem
  · exact h.power a ▸ h.copy _ o
  exact h.count_image a ▸ h.copy _ (countable_in h.zf o)

end Hit

end Pullback

end
end UniversalDet.Literature
