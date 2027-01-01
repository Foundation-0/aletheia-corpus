import UniversalDet.SuccessorStep
import UniversalDet.LimitHeight

/-! Transfer the successor calculation from the countable exterior
to the original high rank. The map need not be continuous at ordinals. -/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Forcing
variable {D J M V : Z} {π : Z → Z} {L : Language} {s : Presentation}

theorem next_in (m : M.IsTransitive) (sep : Separates M) (hd : D ∈ M)
    (s : Presentation) (L : Language) : next s L D ∈ M := by
  let v := fun _ : Fin 1 => D
  let f := fun _ : Fin 1 => (none : Option (Fin 1))
  let φ := Limit.relativize (some 0) f (rule s L)
  have eq : next s L D = D.sep (fun x => Holds M φ (bindVar x v)) := by
    ext x
    rw [next,mem_sep,mem_sep]
    exact and_congr Iff.rfl (Limit.sat_relativize (m _ hd) _ (some 0) f (bindVar x v) rfl).symm
  rw [eq]
  exact sep _ _ _ (fun _ => hd) _ hd

theorem next_eq (c : Limit.Map M V π) (sep : Separates M) (hd : D ∈ M)
    (s : Presentation) (L : Language) : π (next s L D) = next s L (π D) := by
  have hj := next_in c.left sep hd s L
  have code : Expressible (fun _ (v : Fin 2 → Z) =>
      ∀ x ∈ v 0, x ∈ v 1 ↔ Holds (v 0) (rule s L) (fun _ => x)) := by
    apply Expressible.boundedAll
    apply Expressible.iff
    · apply Expressible.member
    · apply Limit.expresses_rule
  have hv : InModel M ![D,next s L D] :=
    by intro i; fin_cases i; exact hd; exact hj
  have left : ∀ x ∈ D, x ∈ next s L D ↔ Holds D (rule s L) (fun _ => x) := by
    intro x hx
    rw [next,mem_sep,and_iff_right hx]
  have k : ∀ x ∈ π D, x ∈ π (next s L D) ↔ Holds (π D) (rule s L) (fun _ => x) :=
    (code.transfer c.elem c.left c.right _ hv).mp left
  ext x
  conv_rhs => unfold next
  rw [mem_sep]
  have sub := (c.subset hj hd).mp sep_subset
  exact ⟨fun h => ⟨sub h,(k _ (sub h)).mp h⟩,fun h => (k _ h.1).mpr h.2⟩

theorem internal_lists :
    (∀ x : Play Z, seqZ x ∈ D → (∀ n, x n ∈ J) → seqZ x ∈ J) ↔
    (∀ p ∈ D, IsFunc omegaZ J p → p ∈ J) := by
  constructor
  · intro f p hp h
    obtain ⟨x,rfl⟩ := isFunc_iff_play.mp h
    exact f (fun n => (x n).val) hp (fun n => (x n).property)
  exact fun f x hx h => f _ hx (play_isFunc (fun n => (⟨x n,h n⟩ : Letter J)))

theorem Step.transfer (h : Step D J) (c : Limit.Map M V π) (hd : D ∈ M)
    (hj : J ∈ M) : Step (π D) (π J) := by
  have below := (c.subset hj hd).mp h.below
  have trans : (π J).IsTransitive := by
    have code : Expressible (fun _ (v : Fin 1 → Z) =>
        ∀ x ∈ v 0, ∀ y ∈ x, y ∈ v 0) := by firstOrder
    exact (code.transfer c.elem c.left c.right (fun _ => J) (fun _ => hj)).mp
      (fun _ hx _ hy => h.zf.trans _ hx hy)
  have ω : omegaZ ∈ π J := c.fix ▸ (c.elem.mem c.omega hj).mp h.zf.omega_mem
  have zf := (Iteration.restriction c.elem c.left c.right hj).zf_up h.zf trans ω
  refine ⟨below,zf,?_,?_,?_⟩
  · have code : Expressible (fun _ (v : Fin 2 → Z) =>
        ∀ x ∈ v 0, Listing.OrdinalTest x → x ∈ v 1) := by
      unfold Listing.OrdinalTest; firstOrder
    have hv : InModel M ![D,J] := by intro i; fin_cases i; exact hd; exact hj
    have old : ∀ x ∈ D, Listing.OrdinalTest x → x ∈ J := by
      intro x hx ox
      have eq := (Listing.ordinal_iff.mp ox).toZFSet_rank_eq
      exact eq ▸ h.ords x.rank (eq.symm ▸ hx)
    intro α hα
    exact (code.transfer c.elem c.left c.right _ hv).mp old _ hα
      (Listing.ordinal_iff.mpr (isOrdinal_toZFSet _))
  · have code : Expressible (fun _ (v : Fin 3 → Z) =>
        ∀ p ∈ v 0, IsFunc (v 2) (v 1) p → p ∈ v 1) := by firstOrder
    have hv : InModel M ![D,J,omegaZ] :=
      by intro i; fin_cases i; exact hd; exact hj; exact c.omega
    have lists : ∀ p ∈ π D, IsFunc (π omegaZ) (π J) p → p ∈ π J :=
      (code.transfer c.elem c.left c.right _ hv).mp (internal_lists.mp h.lists)
    rw [c.fix] at lists
    exact internal_lists.mpr lists
  obtain ⟨d,k,p⟩ := h.approx
  have inM := c.left _ hd k
  exact ⟨Limit.up π d,c.ord inM ▸ (c.elem.mem inM hd).mp k,
    (Limit.Test.transfer c.elem c.left c.right hd hj inM (c.ord inM)
      h.zf zf (h.ords d k)).mp p⟩

theorem Step.uncollapse (h : Step D (next s L D)) (c : Limit.Map M V π)
    (sep : Separates M) (hd : D ∈ M) : Step (π D) (next s L (π D)) := by
  rw [← next_eq c sep hd]
  exact h.transfer c hd (next_in c.left sep hd s L)

end
end UniversalDet.Successor
