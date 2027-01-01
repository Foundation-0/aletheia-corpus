import V3Becker.Review

open V3Main CanonicalContinuum CanonicalContinuum.Matrix UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
set_option maxHeartbeats 1000000
noncomputable section
open UniversalDet ZFSet Search.Code Search.Code.Small Measure Forcing TA Boundary
open Integration Unified Expanded Revised SieveTransport Literature VerificationMaster
variable {Ω : Cardinal.{0}}

example (v : Standard.StructureVopenka Ω) :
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
        (∀ κ : Ord, Cutoffs.Measurable W κ → Zero.At a κ) ∧ Applications D W ∧ Further D W ∧
        (∀ α : UniversalDet.Ord, Ordinal.omega0 ≤ α →
          powers D omegaZ ⊆ CountableIn D α.toZFSet ∧ ¬ Wellorderable D (CountableIn D α.toZFSet)) ∧
        (∃ δ ε H C, V3Main.Bits.Cohen W δ ε H ∧
      let B := extension W H
      V3Main.Split D W B C ∧ D = V3Invariant.J W ∧ V3Invariant.J B = V3Invariant.J C ∧
      V3Invariant.J B ≠ D ∧ Weak.Universal D ∧ Weak.Universal (V3Invariant.J B) ∧
      Weak.Universal (V3Invariant.J C) ∧ UniversalOD W ∧ ¬ UniversalOD B ∧ ¬ UniversalOD C ∧
      ∃ ν : UniversalDet.Ord, ν.toZFSet ∈ B ∧ ν.toZFSet ∈ C ∧ 0 < ν ∧
      ∃ A, IsPayoff B ν.toZFSet A ∧ OD B A ∧ ¬ WinnerIn B ν.toZFSet A ∧
        IsPayoff C ν.toZFSet A ∧ OD C A ∧ ¬ WinnerIn C ν.toZFSet A ∧ A ∉ V3Invariant.J B) ∧
        (∀ (κ : UniversalDet.Ord) U, Cutoffs.Measurable W κ → OrdNormal W κ.toZFSet U →
          (OrdNormal D κ.toZFSet (U ∩ powers D κ.toZFSet) ∧
    (∀ V, IsMeasure D κ.toZFSet V → Boundary.Internal D κ.toZFSet κ.toZFSet (U ∩ powers D κ.toZFSet) V) ∧
    ∃ ν, Next D κ ν ∧ CardinalIn D ν ∧ κ < ν ∧
      ¬ Disintegrates D (CountableIn D κ.toZFSet) (CountableIn D ν.toZFSet)
        (quasi D κ.toZFSet) (quasi D ν.toZFSet) (fun t => t ∩ κ.toZFSet)) ∧
          ∀ τ, CardinalIn D τ → κ < τ →
          let I := CountableIn D κ.toZFSet
    let J := CountableIn D τ.toZFSet
    let A := quasi D κ.toZFSet
    let B := quasi D τ.toZFSet
    let H := Boundary.push D (prod I J) B (fun t => pair (t ∩ κ.toZFSet) t)
    OrdNormal D κ.toZFSet (U ∩ powers D κ.toZFSet) ∧ Cutoffs.Measurable D κ ∧ ¬ Wellorderable D I ∧
    Projects D I J A B (fun t => t ∩ κ.toZFSet) ∧ IsMeasure D (prod I J) H ∧
    Intrinsic.First D I J H A ∧ Intrinsic.Second D I J H B ∧
    (∀ L Q P : Z, IsMeasure D (prod I J) L → Intrinsic.Rows D I J A L Q →
      Intrinsic.Columns D I J B L P → AE L (fun z => ∃ t ∈ J, z = pair (t ∩ κ.toZFSet) t) ∧ L = H) ∧
    ¬ Disintegrates D I J A B (fun t => t ∩ κ.toZFSet) ∧ ¬ Boundary.Internal D I J A B) ∧
        ModelsZFC (V3Invariant.I W ∅) ∧ V3Invariant.I W ∅ ⊆ HOD D ∧
        HOD D ⊆ D ∧ V3Invariant.I W ∅ ⊆ D ∧
        (∀ x ∈ W, x.IsOrdinal → x ∈ V3Invariant.I W ∅) ∧
        (∀ ⦃X⦄, Geology.Ground W X → V3Invariant.I W ∅ = V3Invariant.I X ∅) ∧
        V3Invariant.I W ∅ ⊂ V3Invariant.Ghod W ∧
        ∀ ⦃κ : UniversalDet.Ord⦄, Omega.Big W κ → V3Invariant.IsRamsey (V3Invariant.I W ∅) κ) ∧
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
          ¬ Boundary.Internal H X X A B) := V3Becker.with_opening v

end
