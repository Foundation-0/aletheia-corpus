import VerificationMaster.Operations

namespace VerificationMaster.SC
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Measure TA Boundary
variable {M I U J W F A B X Y R x y H T D S : Z} {δ κ η α β : Ord} {p : Z → Z → Prop}

def Trace (M X x H : Z) :=
  ∀ B ∈ powers M x, ∃ A ∈ H, A ∈ X ∧ ∀ z ∈ H, z ∈ B ↔ z ∈ A

theorem selection (s : Selection M X) (a : A ∈ M) (i : A ⊆ X) (b : A.Nonempty) :
    ev s.graph A ∈ A := by
  obtain ⟨y,k,t,u⟩ := s.picks A a i b
  have e : ev s.graph A = y := by
    have h : y ∈ ⋃₀ (⋃₀ s.graph) :=
      mem_sUnion.mpr ⟨({A,y} : Z),mem_sUnion.mpr ⟨_,t,by simp [pair]⟩,by simp⟩
    ext z
    rw [ev,mem_sUnion]
    exact ⟨fun ⟨_,p,q⟩ => u _ (mem_sep.mp p).2 ▸ q,fun q => ⟨y,mem_sep.mpr ⟨h,t⟩,q⟩⟩
  rwa [e]

theorem Samples.trace (m : ModelsZFC M) (v : Samples M W U δ)
    (t : x ∈ M) (hx : X ∈ M) (s : powers M x ⊆ X) (w : X ⊆ W) :
    AE U (Trace M X x) := by
  have a := m.1
  have k := v.law
  have b := k.internal
  have y := a.power _ t
  obtain ⟨c⟩ := selection_exists a m.2 y
  have d := c.member
  let bad (H : Z) := (powers M x).sep fun B =>
    ¬ ∃ A ∈ H, A ∈ X ∧ ∀ z ∈ H, z ∈ B ↔ z ∈ A
  have f : Fn M bad := by unfold bad; model
  let g (H : Z) := ev c.graph (bad H)
  have u : Fn M g := Tm.app a (Tm.const d) f
  let Y := x.sep (fun z => AE U fun H => z ∈ g H)
  have l : Y ∈ M := by unfold Y; apply Rel.sep a t; model
  have e : Y ∈ X := s (mem_powers.mpr ⟨l,sep_subset⟩)
  have r : Rule M (fun z H => z ∈ x → (z ∈ g H ↔ z ∈ Y)) := by unfold Rule; model
  have p : AE U (fun H => ∀ z ∈ H, z ∈ x → (z ∈ g H ↔ z ∈ Y)) := by
    apply v.normal _ r
    intro z hz
    have j := a.trans _ v.ground hz
    by_cases q : AE U (fun H => z ∈ g H)
    · exact q.mono k fun _ _ inG i => iff_of_true inG (mem_sep.mpr ⟨i,q⟩)
    exact (AE.other q a k (by model)).mono k fun _ _ n _ =>
      iff_of_false n (fun h => q (mem_sep.mp h).2)
  refine (p.and k (v.fine _ (w e))).mono k ?_
  intro H h ok B inB
  by_contra no
  have hit : g H ∈ bad H := selection c (f.val (mem_powers.mp h).1)
    sep_subset ⟨B,mem_sep.mpr ⟨inB,no⟩⟩
  obtain ⟨old,fail⟩ := mem_sep.mp hit
  refine fail ⟨_,ok.2,e,fun z i => ?_⟩
  exact ⟨fun j => (ok.1 z i ((mem_powers.mp old).2 j)).mp j,
    fun j => (ok.1 z i (mem_sep.mp j).1).mpr j⟩

theorem Samples.traces (m : ModelsZFC M) (v : Samples M W U δ)
    (a : X ∈ M) (s : ∀ x ∈ X, powers M x ⊆ X) (w : X ⊆ W) :
    AE U fun H => ∀ x ∈ H, x ∈ X → Trace M X x H := by
  have k := m.1
  refine v.normal (fun x H => x ∈ X → Trace M X x H) ?_ ?_
  · unfold Rule Trace
    apply Rel.imp
    · model
    apply Rel.ball k (Tm.power k (Tm.var (some ())))
    model
  intro x _
  by_cases h : x ∈ X
  · exact (v.trace m (k.trans _ a h) a (s _ h) w).mono v.law fun _ _ h _ => h
  exact .of_all v.law fun _ _ p => (h p).elim

end
end VerificationMaster.SC
