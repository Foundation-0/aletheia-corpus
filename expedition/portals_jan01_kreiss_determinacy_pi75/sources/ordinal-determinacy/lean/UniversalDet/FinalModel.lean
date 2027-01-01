import UniversalDet.FinalWitness
import UniversalDet.LimitRestoration
import UniversalDet.SuccessorConclusion

/-! The successor is proved using only the available segment, then
the diagonal is selected from the whole sequence. The same restoration
rule works in both applications. There is no additional preservation,
tree, iteration, or generic-existence premise. -/
namespace UniversalDet.Construction
noncomputable section
open ZFSet Forcing Search.Code Limit
variable {Ω : Cardinal.{0}} {L : Language} {N : Z → Search.Code.Expanded}
    {E X : Ord → Z} {g : Ord → Ord} {K J : Ord} {φ : Limit.Rule}

theorem restore_at (v : Vopenka Ω) (r : Ready Ω E K) (hk : K < Ω.ord)
    (b : Build E φ K) (first : E 0 = vonNeumann Ω.ord)
    (f : Limit.Frame Ω.ord X g J) (same : X J = E K) :
    ∃ (P R : Z) (c : PresentedFrame restoration X g Ω.ord J P R) (B : Ord → Prop),
      c.Supported B ∧ Successor.Splices restoration (c.D c.κ) c.carrier c.relation := by
  obtain ⟨S,w⟩ := Stages.system (r.basis v hk b first)
  obtain ⟨c,B,_,h,_,_⟩ := Stages.complete.present w v r hk b first f same w.zero
    Set.countable_empty (fun _ _ => False)
  have sp := Stages.complete.structural Stages.rule_code h.basis c.presented.union
    (laws c.presented.order)
  exact ⟨_,_,c,B,h,sp.2⟩

theorem ready (v : Vopenka Ω) (lit : Successor.Literature N L) :
    ∀ i < Ω.ord, Ready Ω (chain Ω L) i := by
  apply step v
  intro i hi r
  obtain ⟨J,_,f,same⟩ := r.padding (build i) start v hi
  obtain ⟨P,R,c,B,u,sp⟩ := restore_at v r hi (build i) start f same
  have a := Successor.step_universal c.presented c.collapse.count u.basis.dc u.common sp lit
  have z := uncollapse c a
  rwa [same] at z

/-- Fact 5 for the small filter parameter is used only inside the
final countable ZFC model, at an extendible height of that model. -/
def SolovayInput : Prop :=
  ∀ W : Z, ModelsZFC W → (W : Set Z).Countable → UnboundedExtendibles W → Solovay W

theorem obtain_model (v : Vopenka Ω) (lit : Successor.Literature N L)
    (sol : SolovayInput) (n : NeemanAtExtendibles) :
    ∃ D W, Witness D W ∧ (N W).carrier = Successor.next restoration L D := by
  have all := ready v lit
  obtain ⟨K,f⟩ := diagonal_frame v all
  obtain ⟨P,R,c,B,u,sp⟩ := restore_at v (all K f.bound) f.bound (build K) start f rfl
  have cnt := extension_countable (c.collapse.stage_count c.frame.bound) c.G
  have src := Successor.source_universal c.presented c.collapse.count u.basis.dc u.common sp lit
    (sol _ u.model cnt u.extendibles)
  exact ⟨_,_,witness n c u src,
    Successor.identify_universal c.presented c.collapse.count u.basis.dc u.common sp lit⟩

/-- External manuscript premises. The exact specializations and
ordinary stationary tower facts are in SearchLedger, SuccessorStep
and SuccessorLedger, for the 28 December 2026 Berkeley edition. -/
def BerkeleyInput : Prop := ∃ N L, Successor.Literature N L

/-- The three external theorem inputs are visible in this declaration.
The model construction and all its parameters are discharged above. -/
theorem main (berkeley : BerkeleyInput) (solovay : SolovayInput)
    (neeman : NeemanAtExtendibles) : MainStatement := by
  obtain ⟨N,L,lit⟩ := berkeley
  intro Ω v
  obtain ⟨_,W,w,_⟩ := obtain_model v lit solovay neeman
  exact ⟨W,w.world⟩

end
end UniversalDet.Construction
