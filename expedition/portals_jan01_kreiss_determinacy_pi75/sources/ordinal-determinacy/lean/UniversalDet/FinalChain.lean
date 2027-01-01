import UniversalDet.IterationLegal
import UniversalDet.SuccessorTransfer
import UniversalDet.SourceResult

/-! The descending recursion uses one parameter-free successor
formula throughout. Its value at the diagonal commutes with the
particular elementary collapse used to obtain the winning strategies. -/
namespace UniversalDet.Construction
noncomputable section
open ZFSet Forcing Search.Code Limit
variable {Ω : Cardinal.{0}} {L : Language} {E : Ord → Z} {g : Ord → Ord} {Θ K : Ord}
    {P R : Z} {s : Presentation}

def restoration : Presentation := Family.presentation Stages.rule_code
def chain (Ω : Cardinal.{0}) (L : Language) :=
  series (vonNeumann Ω.ord) (Successor.rule restoration L)

theorem start : chain Ω L 0 = vonNeumann Ω.ord := series_zero

theorem build (i : Ord) : Build (chain Ω L) (Successor.rule restoration L) i :=
  series_build _ _ i

theorem following (i : Ord) : chain Ω L (i+1) = Successor.next restoration L (chain Ω L i) := by
  ext x
  unfold chain Successor.next
  rw [series_step,mem_sep]

theorem step (v : Vopenka Ω)
    (h : ∀ i < Ω.ord, Ready Ω (chain Ω L) i →
      Successor.Step (chain Ω L i) (Successor.next restoration L (chain Ω L i))) :
    ∀ i < Ω.ord, Ready Ω (chain Ω L) i := by
  apply series_ready v.1
  intro i hi r
  have z := h i hi r
  rw [← following] at z
  exact z.success (r.stage _ le_rfl)

theorem diagonal_frame (v : Vopenka Ω) (r : ∀ i < Ω.ord, Ready Ω (chain Ω L) i) :
    ∃ K, Limit.Frame Ω.ord (chain Ω L) (bound Ω (chain Ω L)) K :=
  external_frame v (tower_of_ready v.1 (fun i _ => build i) r) start

theorem next_hull (c : PresentedFrame s E g Θ K P R)
    (h : E (K+1) = Successor.next s L (E K)) :
    c.D (c.κ+1) = Successor.next s L (c.D c.κ) := by
  have m := c.collapse
  have hp := c.presented
  have e : c.κ + 1 < c.θ := m.limit.succ_lt c.frame.bound
  apply m.inj (m.inside _ e) (Successor.next_in m.left hp.sep hp.ground s L)
  rw [Successor.next_eq m.toMap hp.sep hp.ground,m.toTables.stage _ e,
    m.toTables.stage _ c.frame.bound,m.succ (m.mem e),c.point,h]

theorem uncollapse (c : PresentedFrame s E g Θ K P R)
    (h : Successor.Step (c.D c.κ) (Successor.next s L (c.D c.κ))) :
    Successor.Step (E K) (Successor.next s L (E K)) := by
  have x := h.uncollapse c.collapse.toMap c.presented.sep c.presented.ground
  rwa [c.collapse.toTables.stage _ c.frame.bound,c.point] at x

theorem final (n : NeemanAtExtendibles)
    (c : PresentedFrame restoration (chain Ω L) g Ω.ord K P R)
    {B : Ord → Prop} (u : c.Supported B)
    (h : Source (extension (c.D c.κ) c.G) (Successor.next restoration L (c.D c.κ))) :
    FinalWorld (extension (c.D c.κ) c.G) := by
  rw [← next_hull c (following K)] at h
  have cnt := c.collapse.stage_count c.frame.bound
  exact restored n c.frame cnt c.presented u.basis.dc u.cuts u.extendibles
    (h.pairs u.model (extension_countable cnt _) u.extendibles)

end
end UniversalDet.Construction
