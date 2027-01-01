import V3Main.Further

namespace V3Main
noncomputable section
open UniversalDet ZFSet Search.Code Search.Code.Small Measure Forcing TA Boundary
open Integration Unified Expanded Revised SieveTransport Literature VerificationMaster
variable {Ω : Cardinal.{0}}

theorem combined (v : Standard.StructureVopenka Ω) :
    (∃ D K W, Joint Ω D K W ∧ ParameterGames D W ∧ SequenceGames D W ∧
      MartinPart D ∧ Stronger.ExampleOnReals D ∧ ¬ RealUA D ∧ UnboundedExtendibles D ∧
      MitchellChoice.Results D W ∧
      (∃ δ, ExtendibleIn W δ ∧ TA.Application.Inaccessible W δ ∧ TA.Application.Cover W D δ ∧
        Approx.Property W D δ ∧ ∀ η > δ, ExtendibleIn W η → ExtendibleIn D η) ∧
      EveryGap W D ∧ Intrinsic.Results D ∧ Cutoffs.Results D ∧ Expanded.Binary D ∧
      OrdinalUA D ∧ ¬ OrdinalUA W ∧ TA.UA D ∧ ¬ TA.UA W ∧
      Games.Agreement D W ∧ Games.Added D W ∧ Interpretation D ∧
      D = (Foundations.Berkeley.N W).carrier ∧ Sieve.ctm World W ∧ Sieve.countable World D ∧
      Sieve.N (Sieve.inside W) = Sieve.inside D ∧
      Sieve.Together (Sieve.inside W) (Sieve.inside D) ∧
      Sieve.companion (Sieve.inside W) (Sieve.inside D) ∧
      Sieve.patterns (Sieve.inside W) (Sieve.inside D) ∧
      Sieve.Words (Sieve.inside D) ∧ Sieve.Bare (Sieve.inside D) ∧
      Sieve.C (Sieve.inside D) ∧ Sieve.E (Sieve.inside D) ∧ Sieve.criterion (Sieve.inside D) ∧
      Sieve.D (Sieve.inside D) ∧ Sieve.F (Sieve.inside W) ∧
      Selection.Application D W ∧ ClubPart D ∧ ¬ ArbitraryUA D ∧
      ∃ G, ∃ a : MitchellChoice.Actual D W G, Outside a ∧
        (∀ κ : Ord, Cutoffs.Measurable W κ → Zero.At a κ) ∧ Applications D W ∧ Further D W) ∧
    ((∀ H : Z, ModelsZF H → AD H →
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
          ¬ Boundary.Internal H X X A B) := by
  obtain ⟨⟨D,K,W,j,p,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,
    G,a,e,z,t⟩,g⟩ := V3Main.paper v
  exact ⟨⟨D,K,W,j,p,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,
    G,a,e,z,t,further j a⟩,g⟩

end
end V3Main
