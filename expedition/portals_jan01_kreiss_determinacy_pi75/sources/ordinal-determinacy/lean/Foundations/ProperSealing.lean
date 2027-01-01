import Foundations.TotalLists

/-! Invariance of the expanded model under orders with a club of
total masters. This is the use of 2.25 in the collapse comparison. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}
open Persist

theorem Proper.total (a : Proper D P R) (d : ModelsZFC D) (b : Forcing.Base D P R)
    (cnt : (D : Set Z).Countable) (lim : IsSuccLimit δ) (small : P.rank < δ)
    (s : OrdinaryTower D δ) : Total D P R := by
  refine ⟨?_,fun _ l h u k _ => a.master d b l h u k⟩
  intro g gen L hl dense
  obtain ⟨k⟩ := s.system.some_index cnt
  have v : InModel D ![omegaZ,P,R,L] := by
    intro i; fin_cases i; exact d.1.omega_mem; exact b.order.conditions; exact b.order.order; exact hl
  have c : Expressible (fun _ (w : Option (Fin 4) → Z) =>
    ∀ n ∈ w (some 0), ∃ q ∈ w (some 1), pair (w none) q ∈ w (some 2) ∧
      pair n q ∈ w (some 3)) := by firstOrder
  have h : P.sep (MeetsList P R L) ∈ D := c.sep d.1 b.order.conditions _ v
  have p : Dense (fun x => x ∈ P) (relates R) (P.sep (MeetsList P R L)) := by
    refine ⟨fun _ t => (mem_sep.mp t).1,?_,?_⟩
    · intro x hx
      obtain ⟨q,hq,l,w⟩ := a.distributes d b lim small s k hl dense hx
      exact ⟨q,mem_sep.mpr ⟨hq,w⟩,l⟩
    · intro x hx y hy r
      refine mem_sep.mpr ⟨hy,?_⟩
      intro n hn
      obtain ⟨q,hq,l,w⟩ := (mem_sep.mp hx).2 n hn
      exact ⟨q,hq,b.chain r l,w⟩
  obtain ⟨q,hq,w⟩ := gen.meet _ h p
  exact ⟨_,hq,(mem_sep.mp w).2⟩

theorem invariant (h : CoreSupply) (d : ModelsZFC D) (cnt : (D : Set Z).Countable)
    (unb : UnboundedSupercompacts D) (b : Forcing.Base D P R) (ht : IsTop P R t)
    (gen : Generic D P R g) (cl : Total D P R) :
    N D = N (extension D g) := by
  let V := extension D g
  have v := b.zfc gen d.2
  have cv := extension_countable cnt g
  have vs := unbounded_preserved b gen unb
  have high (α : Ord) (ha : α.toZFSet ∈ D) :
      ∃ δ > α, max P.rank R.rank < δ ∧ SupercompactIn D δ := by
    have l (ξ γ : Ord) (x : ξ.toZFSet ∈ D) (y : γ.toZFSet ∈ D) :
        (max ξ γ).toZFSet ∈ D := by
      rcases le_total ξ γ with z|z
      · rwa [max_eq_right z]
      · rwa [max_eq_left z]
    obtain ⟨δ,u,sc⟩ := unb _ (l _ _ ha
      (l _ _ (d.1.rankOrdinal b.order.conditions) (d.1.rankOrdinal b.order.order)))
    exact ⟨_,(max_lt_iff.mp u).1,(max_lt_iff.mp u).2,sc⟩
  have old := cl.old b gen
  apply Agreement.expanded
  refine ⟨d.1,v.1,b.ground gen,fun _ => old_ordinal b,old,?_,?_⟩
  · intro X hx
    obtain ⟨δ,u,sm,sc⟩ := high _ (d.1.rankOrdinal hx)
    obtain ⟨s,_⟩ := h _ d cnt unb δ sc
    exact total_correct d cnt (sc.2.1.limit d.1 sc.1.le) s b ht cl
      (max_lt_iff.mp sm).1 gen X hx u
  intro η he
  obtain ⟨δ,u,sm,sc⟩ := high _ he
  have sv := supercompact_preserved b gen unb sc sm
  obtain ⟨s,r⟩ := h _ d cnt unb δ sc
  obtain ⟨w,z⟩ := h _ v cv vs δ sv
  have l := (max_lt_iff.mp sm).1
  have cor := total_correct d cnt (sc.2.1.limit d.1 sc.1.le) s b ht cl l gen
  have p := total_bridge d cnt sc r.1.reps r.2 b ht cl l gen w z.1.reps
  have loc : Local s V :=
    fun _ k _ => ⟨_,fun _ y => y,fun _ _ _ y => y,fun _ _ _ _ _ _ y => y,k,w,p⟩
  exact alphabet d v cv (b.ground gen) old cor unb vs (h.functions _ d cnt unb)
    (h.functions _ v cv vs) sc sv r.1.reps z.1.reps r.2 loc u

end
end UniversalDet.Foundations.Sealing
