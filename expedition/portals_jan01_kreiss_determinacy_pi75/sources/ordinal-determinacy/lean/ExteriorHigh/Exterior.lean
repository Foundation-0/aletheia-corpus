import ExteriorHigh.Lift
import ExteriorHigh.Winner
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}


theorem pairs (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (hx : X ∈ (Berkeley.N M).carrier) (ne : X.Nonempty)
    (ha : IsPayoff (Berkeley.N M).carrier X A) : Absolute M X A := by
  intro μ hμ
  obtain ⟨W,π,e,w,t,x,a,b,rfl,y,c,rfl,z,hz,eq⟩ := hull m u hx ne ha hμ
  have o := (e.ordinal hz).mpr (eq.symm ▸ isOrdinal_toZFSet μ)
  have l : z.rank.toZFSet ∈ W := o.toZFSet_rank_eq.symm ▸ hz
  have h := (Closed.games w e.count t).1 _ l _ a b _ c
  exact lift w.1 m.1 e (Berkeley.sub W a) (Berkeley.sub W c.1) l
    ((congrArg π o.toZFSet_rank_eq).trans eq)
    (of_countable w.1 e.count (Berkeley.sub W a) h)

/-- One pair per ordinal, shared by all small orders and all their generics.
The same trees also pass the forcing test when generics are unavailable. -/
theorem simultaneous (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (hx : X ∈ (Berkeley.N M).carrier) (ne : X.Nonempty)
    (ha : IsPayoff (Berkeley.N M).carrier X A) {μ : Ord} (hμ : μ.toZFSet ∈ M) :
    ∃ γ ν : Ord, γ.toZFSet ∈ M ∧ ν.toZFSet ∈ M ∧
      ∃ t : PairTrees (Letter X) (Letter γ.toZFSet) (Letter ν.toZFSet),
        TreePairIn M t ∧
        t.Represents (Tracks M X) (Tracks M _) (Tracks M _) (fun x => playZ x ∈ A) ∧
        Forced M μ.toZFSet X γ.toZFSet ν.toZFSet (treeZ t.positive) (treeZ t.negative) ∧
        ∀ E, Bound.SmallExtension M μ E → t.Covers (Tracks E X) (Tracks E _) (Tracks E _) := by
  obtain ⟨γ,ν,a,b,t,i,r,f⟩ := pairs m u hx ne ha μ hμ
  exact ⟨γ,ν,a,b,t,i,r,f,forced_sound m.1 (Berkeley.sub M hx) a b i f⟩

theorem uniform (m : ModelsZFC M) (u : UnboundedSupercompacts M) :
    Bound.Uniform (Berkeley.N M).carrier M :=
  fun _ hμ _ hx ne _ ha => absolute_pair m.1 (Berkeley.sub _ hx) (pairs m u hx ne ha _ hμ)

theorem external_i_ii (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (hx : X ∈ (Berkeley.N M).carrier) (ne : X.Nonempty)
    (ha : IsPayoff (Berkeley.N M).carrier X A) :
    Absolute M X A ∧ WinnerIn M X A :=
  ⟨pairs m u hx ne ha,games m u X hx ne A ha⟩

end
end UniversalDet.ExteriorHigh
