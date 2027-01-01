import UniversalDet.SuccessorRule
import UniversalDet.LimitSeries

/-!
# Applying the rule over a countable presentation

Good cuts are chosen in the ground. Their model and name estimates
are asserted separately for every exterior generic. The same cuts are
therefore available on both sides of the checked truth calculation.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Forcing Iteration
variable {D U G H P R : Z} {N : Z → Expanded} {L : Language} {s : Presentation}

def UniformCuts (s : Presentation) (U D P R : Z) :=
  ∀ a : Ord, a.toZFSet ∈ D → ∃ b > a, ∃ A S t, CutOrder s D P R b A S t ∧
    ∀ H, Generic U P R H → Estimates D H A b

theorem UniformCuts.joint (h : UniformCuts s U D P R) (g : Generic U P R G)
    (k : Generic U P R H) : JointCuts s D G H P R := by
  intro a ha
  obtain ⟨b,lt,A,S,t,o,e⟩ := h a ha
  exact ⟨b,lt,A,S,t,o,e G g,e H k⟩

theorem UniformCuts.one (h : UniformCuts s U D P R) (g : Generic U P R G) :
    CofinalCuts s D G P R := by
  intro a ha
  obtain ⟨b,lt,A,S,t,o,e⟩ := h a ha
  exact ⟨b,lt,A,S,t,o,e G g⟩

/-- Formula correctness for *checked* objects. -/
theorem checked (u : Presented s U D G P R) (count : (U : Set Z).Countable)
    (h : UniformCuts s U D P R) (b : Small.Inner (extension D G) N L) (x : Z) :
    x ∈ next s L D ↔ x ∈ D ∧ x ∈ (N (extension D G)).carrier := by
  rw [mem_next L u.union.model]
  apply and_congr_right
  intro hx
  exact (show Asserts s L.inside D x ↔ Holds (extension D G) L.inside (fun _ => x) from
    ⟨holds_of_asserts u count (fun _ => h.joint u.generic) _ hx,
      asserts_of_holds u _ hx⟩).trans (b.describes.inside x (u.sub hx))

/-- The separate ordinal-set argument suffices for **all** members. -/
theorem identify (u : Presented s U D G P R) (count : (U : Set Z).Countable)
    (h : UniformCuts s U D P R) (b : Small.Canonical (extension D G) N L)
    (sets : ∀ S, Small.OrdSet (N (extension D G)).carrier S → S ∈ D) :
    (N (extension D G)).carrier = next s L D := by
  ext x
  rw [checked u count h b.toInner]
  exact (and_iff_right_of_imp (fun k => subset u (h.one u.generic) b sets k)).symm

theorem source (u : Presented s U D G P R) (count : (U : Set Z).Countable)
    (h : UniformCuts s U D P R) (b : Berkeley (extension D G) N L)
    (sol : Solovay (extension D G))
    (sets : ∀ S, Small.OrdSet (N (extension D G)).carrier S → S ∈ D) :
    Source (extension D G) (next s L D) :=
  b.source sol (identify u count h b.canonical sets)

/-- The separate external approximation input is Berkeley 3.4, 3.6
and 3.7 (28 December 2026, pp. 16–17). We only use an extendible above
a smaller extendible, hence above a supercompact as used in the proof. -/
def ApproxInput (W : Z) (N : Z → Expanded) :=
  ∀ d, ExtendibleIn W d → (∃ c < d, ExtendibleIn W c) → Approx.Property W (N W).carrier d

/-- The part of successor-stage readiness used in a countable hull.
Closure only concerns sequences already in the old ground. -/
structure Step (D J : Z) : Prop where
  below : J ⊆ D
  zf : ModelsZF J
  ords : ∀ α : Ord, α.toZFSet ∈ D → α.toZFSet ∈ J
  lists : ∀ x : Play Z, seqZ x ∈ D → (∀ n, x n ∈ J) → seqZ x ∈ J
  approx : ∃ d : Ord, d.toZFSet ∈ D ∧ Approx.Property D J d

theorem step_of_identity (u : Presented s U D G P R)
    (b : Small.Inner (extension D G) N L) (large : UnboundedExtendibles (extension D G))
    (approx : ApproxInput (extension D G) N)
    (eq : (N (extension D G)).carrier = next s L D) :
    Step D (next s L D) := by
  have sub : next s L D ⊆ D := sep_subset
  rw [← eq] at sub ⊢
  obtain ⟨c,_,hc⟩ := large _ (u.sub u.union.model.omega_mem)
  obtain ⟨d,lt,hd⟩ := large _ hc.2.1.1
  exact ⟨sub,b.zf,fun a h => b.ordinals _ (u.sub h) (isOrdinal_toZFSet a),
    fun x h => b.closed x (u.sub h),
    d,u.ordinals hd.2.1.1,fun _ ha => approx d hd ⟨c,lt,hc⟩ _ (u.sub ha)⟩

theorem Step.stage {J : Z} {Ω : Cardinal.{0}} (h : Step D J) (d : Limit.Stage Ω D) :
    Limit.Stage Ω J :=
  ⟨h.zf,fun _ k => d.small (h.below k),fun i hi => h.ords i (d.ords _ hi),
    fun x hx => h.lists x (d.closed x (fun n => h.below (hx n))) hx⟩

theorem Step.success {E : Ord → Z} {Ω : Cardinal.{0}} {a : Ord}
    (h : Step (E a) (E (a+1))) (d : Limit.Stage Ω (E a)) : Limit.Success Ω E a := by
  obtain ⟨k,hk,p⟩ := h.approx
  exact ⟨h.stage d,k,(d.same _).mpr hk,p⟩

end
end UniversalDet.Successor
