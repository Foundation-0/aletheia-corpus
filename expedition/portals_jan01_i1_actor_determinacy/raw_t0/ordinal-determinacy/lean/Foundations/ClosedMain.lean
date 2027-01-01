import Foundations.ClosedWitness

/-! The original semantic theorem. Its only mathematical hypothesis
is the one already inside UniversalDet.MainStatement. -/
namespace UniversalDet.Foundations.Closed
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Limit Construction
variable {M D W E X A P R : Z} {δ K : Ord} {Ω : Cardinal.{0}}
  {g : Ord → Ord} {L : Language}
open Berkeley

theorem obtain_model (v : Vopenka Ω) :
    ∃ D W, Witness D W ∧ (N W).carrier = Successor.next restoration language D := by
  have lit := One.interpretation
  have all := Construction.ready v lit
  obtain ⟨i,f⟩ := diagonal_frame v all
  obtain ⟨P,R,c,B,u,sp⟩ := restore_at v (all i f.bound) f.bound (build i) start f rfl
  have cnt := extension_countable (c.collapse.stage_count c.frame.bound) c.G
  have src := Successor.source_universal c.presented c.collapse.count u.basis.dc u.common sp lit
    (solovay _ u.model cnt u.extendibles)
  exact ⟨_,_,Closed.witness c u src,
    Successor.identify_universal c.presented c.collapse.count u.basis.dc u.common sp lit⟩

theorem main : UniversalDet.MainStatement := by
  intro Ω v
  obtain ⟨_,W,w,_⟩ := Closed.obtain_model v
  exact ⟨W,w.world⟩

end
end UniversalDet.Foundations.Closed
