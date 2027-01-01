import Goldberg.CommonReal

/-! Unrestricted comparison and the common support, with quantifiers in the two
model statements kept separate. The letters H and M here do not refer to the
witnesses supplied by the large cardinal theorem. -/
namespace GoldIntegration
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation VerificationMaster
variable {H M I J U V : Z}

/-- The negative assertion with no ambient model or DC premise.
In particular, the surjection is a graph in H. -/
theorem negative (m : ModelsZF H) (ad : AD H) :
    ∃ K, OmegaOne H K ∧
      let X := K ∪ degrees H
      let A := enlargeTo H X (clubFilter H K)
      let B := enlargeTo H X (Boundary.martin H)
      X ∈ H ∧ (∃ f ∈ H, IsFunc (Cantor H) X f ∧ ∀ y ∈ X, ∃ x ∈ Cantor H, ev f x = y) ∧
      IsMeasure H X A ∧ IsMeasure H X B ∧
      ¬ ProductTest H X X A B ∧ ¬ Boundary.Square H X X A B ∧
      ¬ Boundary.Internal H X X A B := by
  obtain ⟨K,k⟩ := first_uncountable m
  exact ⟨K,k,Goldberg.single_image m ad k⟩

/-- No identification of the two supports is needed. Both indexed families
and every test set occur in H. The final clause uses the uncollapsed steps. -/
theorem mixed (w : ModelsZFC M) (lr : IsLR M H) (ad : AD H)
    (i : I.IsOrdinal) (j : J.IsOrdinal) (u : IsMeasure H I U) (v : IsMeasure H J V) :
    (∃ Q ∈ H, ∃ P ∈ H, IsFunc I (measures H J) Q ∧ IsFunc J (measures H I) P ∧
      ∀ E ∈ powers H (ZFSet.prod I J),
        (AE U fun a => AE (ev Q a) fun b => pair a b ∈ E) ↔
        (AE V fun b => AE (ev P b) fun a => pair a b ∈ E)) ∧
    Boundary.Square H I J U V ∧
    ∃ (S : Step H I U) (T : Step H J V), Nonempty (Over S T) := by
  obtain ⟨⟨Q,P,h⟩,s,t⟩ := Goldberg.ordinal_pair w lr ad i j u v
  exact ⟨⟨Q,h.row.1,P,h.col.1,h.row.2,h.col.2,h.tests⟩,s,t⟩

/-- A single internal base supplies both the order estimates and the
approximation used by the ascent. No external ordinal or list is an input. -/
theorem base (w : ModelsZFC M) (lr : IsLR M H) (ad : AD H) :
    ∃ T, Theta H T ∧
      let κ := Goldberg.firstSup H T
      κ ∈ T ∧ Initial H κ ∧
      (∀ i ∈ κ, Pullback.CutTree.Available H i) ∧
      CommonBase.Presentation H κ ∧ ComparisonStep.Total H κ ∧
      Exclusion.SmallOrders H κ ∧ CutRanks.Thin H κ ∧ TA.Square.UAAt H κ ∧
      Sample.Fits H T κ ∧
      (∀ X ∈ H, X.IsOrdinal → ∀ A B, IsMeasure H X A → IsMeasure H X B →
        ProductTest H X X A B) := by
  obtain ⟨T,t,_⟩ := theta_exists lr.1.1
  obtain ⟨r,i,c,p,a,s,b,z⟩ := Goldberg.first_base w lr ad t
  have f := Goldberg.first_fits w lr ad t
  exact ⟨T,t,r,i,c,p,a,s,b,z,f,(Sample.from_base w lr ad t r i s a f).1⟩

/-- Discharge the previously outstanding interval, including the endpoint
of the countable-index supplement's residual reduction. -/
theorem intervals (w : ModelsZFC M) (lr : IsLR M H) (ad : AD H) :
    ∃ T K L, Theta H T ∧ OmegaOne H K ∧ Goldberg.LimitBase H L ∧
      (∀ X ∈ T, K ∈ X → Initial H X → TA.Square.UAAt H X) ∧
      (∀ X ∈ T, L ⊆ X → Initial H X → TA.Square.UAAt H X) ∧
      TA.Square.UAAt H L ∧
      ∀ X ∈ H, X.IsOrdinal → TA.Square.UAAt H X := by
  obtain ⟨T,t,_⟩ := theta_exists lr.1.1
  obtain ⟨K,k⟩ := first_uncountable lr.1.1
  obtain ⟨L,l,b,_,_,_,r,_⟩ := Goldberg.residual w lr ad
  have a := Goldberg.ordinal_ua w lr ad
  have all := (ordinal_iff lr.1.1).mpr a
  exact ⟨T,K,L,t,k,b,(CommonBase.remaining w lr ad k t).mp a,
    (r T t).mp a,all L l b.2.1,all⟩

/-- Both clauses of Corollary 5.4. The second clause quantifies over arbitrary
eligible relative models, with the same H in its positive and negative parts. -/
theorem corollary :
    (∀ H : Z, ModelsZF H → AD H →
      ∃ X ∈ H, ImageOf H (Cantor H) X ∧ ∃ U V, IsMeasure H X U ∧ IsMeasure H X V ∧
        ¬ Boundary.Internal H X X U V) ∧
    ∀ M H : Z, ModelsZFC M → IsLR M H → AD H →
      OrdinalUA H ∧
      (∀ I J U V, I.IsOrdinal → J.IsOrdinal → IsMeasure H I U → IsMeasure H J V →
        ProductTest H I J U V ∧ Boundary.Square H I J U V ∧ Boundary.Internal H I J U V) ∧
      ¬ RealUA H ∧ ¬ ArbitraryUA H ∧
      ∃ K, OmegaOne H K ∧
        Boundary.push H K (Boundary.martin H) (ck H K) = clubFilter H K ∧
        Literature.Obstruction H K (clubFilter H K) ∧
        let X := K ∪ degrees H
        let A := enlargeTo H X (clubFilter H K)
        let B := enlargeTo H X (Boundary.martin H)
        X ∈ H ∧ ImageOf H (Cantor H) X ∧ IsMeasure H X A ∧ IsMeasure H X B ∧
          ¬ ProductTest H X X A B ∧ ¬ Boundary.Square H X X A B ∧
          ¬ Boundary.Internal H X X A B := by
  constructor
  · intro H m ad
    obtain ⟨K,_,x,g,u,v,_,_,n⟩ := negative m ad
    exact ⟨K ∪ degrees H,x,g,_,_,u,v,n⟩
  intro M H m lr ad
  obtain ⟨_,a,p,b,c,_,_,e⟩ := Goldberg.commonreal m lr ad
  exact ⟨a,p,b,c,e⟩

end
end GoldIntegration
