import UniversalDet.IterationConcrete
import UniversalDet.StageFrame
import UniversalDet.LimitLegal

/-! The uniform rule proposed to the totalized first-order recursion.
It uses exactly the parameter ∅, both for the top and for the input
of the stage tests. -/
namespace UniversalDet.Stages
noncomputable section
open ZFSet Iteration Forcing Order
variable {M H I P R t K Y X : Z} {α : Type} {S : Series} {i j σ κ : Ord}

def ModelsLayer (M : Z) : Prop :=
  ∀ {S : Series} {i : Ord} {H P R : Z}, ∀ d : Layer M S i H P R,
    (∀ j < i, Success M S j ∅ (S j)) →
    ∃ (C : Frame.Coding M d.frame) (a : Frame.Alphabet C),
      Frame.Staged a S H ∧ C.poset = P ∧ a.relation = R ∧
      (∀ h, h ∈ C.cuts ↔ h ≤ i ∧ Stages.Cut M S h) ∧
      (∀ p, C.code p = p.code)

def rule : Recurrence.Rule := fun M t I H Y =>
  ∃ P ∈ M, ∃ R ∈ M, CarrierTest M H I P ∧ OrderTest M H I P R ∧ StepValue M H I P R t Y

theorem rule_code : Recurrence.Code rule := by
  intro α z i f y
  unfold rule
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · apply carrier_code
  apply Expressible.conj
  · apply order_code
  apply stepValue_code

theorem Layer.rule_iff (d : Layer M S i H P R) :
    rule M t i.toZFSet H Y ↔ StepValue M H i.toZFSet P R t Y := by
  have hc (p : Z) (hp : p ∈ M) := carrier_iff d.toBackground d.tab hp
  have eq : R = Stages.relation M H i.toZFSet P := by
    have c : P = Stages.carrier M H i.toZFSet := ZFSet.ext fun p =>
      (d.ident.carrier p).trans (in_carrier d.toBackground d.tab).symm
    have k := actual d.toPrior d.tab
    rw [← c] at k
    ext z
    constructor
    · intro h
      obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp (d.ident.typed h)
      exact (k.rel x y).mpr ((d.ident.rel x y).mp h)
    · intro h
      obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp (k.typed h)
      exact (d.ident.rel x y).mpr ((k.rel x y).mp h)
  constructor
  · rintro ⟨p,hp,r,_,c,o,v⟩
    have e : p = P := ZFSet.ext fun x => ((hc _ hp).mp c x).trans (d.ident.carrier x).symm
    subst p
    rwa [(order_iff.mp o).trans eq.symm] at v
  · exact fun v => ⟨P,d.carrier,R,d.relation,(hc _ d.carrier).mpr d.ident.carrier,
      order_iff.mpr eq,v⟩

theorem Layer.top_empty (d : Layer M S i H P R) :
    ∀ j < d.frame.endPt, d.frame.read d.top j = ∅ := by
  intro j _
  ext ⟨a,x,y⟩
  change Row.triple a.code x y ∈ line j.toZFSet ∅ ↔ False
  rw [in_line]
  exact iff_of_false (notMem_empty _) id

theorem Layer.literal (d : Layer M S i H P R) {C : Frame.Coding M d.frame}
    (code : ∀ p, C.code p = p.code) :
    ∀ b ≤ d.frame.endPt, ∀ p, C.code (d.frame.proj b p) = takeBelow b.toZFSet (C.code p) := by
  intro b hb p
  rw [code,code]
  exact p.project hb

end
end UniversalDet.Stages
