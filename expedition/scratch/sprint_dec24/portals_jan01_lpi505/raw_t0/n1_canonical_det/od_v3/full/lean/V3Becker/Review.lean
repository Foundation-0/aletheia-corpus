import V3Becker.Opening
import V3Becker.Abstract
namespace V3Becker
set_option maxHeartbeats 1200000
noncomputable section
open UniversalDet ZFSet Search.Code Search.Code.Small Measure Forcing TA Boundary
open CanonicalContinuum CanonicalContinuum.Matrix UniversalDet.Foundations UniversalDet.Companion
open Integration Unified Expanded Revised SieveTransport Literature VerificationMaster
open V3Main UniversalDet.Limit.Packing

variable {Ω : Cardinal.{0}}

def NewOpening (D W : Z) :=
  (∀ α : UniversalDet.Ord, Ordinal.omega0 ≤ α → Cantor D ⊆ CountableIn D α.toZFSet ∧
    ¬ Wellorderable D (CountableIn D α.toZFSet)) ∧
  (∃ δ ε H C, V3Main.Bits.Cohen W δ ε H ∧
      let B := extension W H
      V3Main.Split D W B C ∧ D = V3Invariant.J W ∧ V3Invariant.J B = V3Invariant.J C ∧
      V3Invariant.J B ≠ D ∧ Weak.Universal D ∧ Weak.Universal (V3Invariant.J B) ∧
      Weak.Universal (V3Invariant.J C) ∧ UniversalOD W ∧ ¬ UniversalOD B ∧ ¬ UniversalOD C ∧
      V3Main.OneGame B C) ∧
  (∀ (κ : UniversalDet.Ord) (U : Z), Cutoffs.Measurable W κ → OrdNormal W κ.toZFSet U →
    (let T := U ∩ powers D κ.toZFSet
    OrdNormal D κ.toZFSet T ∧
    (∀ V, IsMeasure D κ.toZFSet V → Boundary.Internal D κ.toZFSet κ.toZFSet T V) ∧
    ∃ τ, Next D κ τ ∧ CardinalIn D τ ∧ κ < τ ∧
      ¬ Disintegrates D (CountableIn D κ.toZFSet) (CountableIn D τ.toZFSet)
        (quasi D κ.toZFSet) (quasi D τ.toZFSet) (fun z => z ∩ κ.toZFSet)) ∧
    ∀ τ, CardinalIn D τ → κ < τ →
    let I := CountableIn D κ.toZFSet
    let J := CountableIn D τ.toZFSet
    let A := quasi D κ.toZFSet
    let B := quasi D τ.toZFSet
    let g := fun z => z ∩ κ.toZFSet
    let H := Boundary.push D (prod I J) B (fun z => pair (g z) z)
    OrdNormal D κ.toZFSet (U ∩ powers D κ.toZFSet) ∧ Cutoffs.Measurable D κ ∧ ¬ Wellorderable D I ∧
    Projects D I J A B g ∧ IsMeasure D (prod I J) H ∧
    Intrinsic.First D I J H A ∧ Intrinsic.Second D I J H B ∧
    (∀ L Q P, IsMeasure D (prod I J) L → Intrinsic.Rows D I J A L Q →
      Intrinsic.Columns D I J B L P → AE L (fun z => ∃ y ∈ J, z = pair (g y) y) ∧ L = H) ∧
    ¬ Disintegrates D I J A B g ∧ ¬ Boundary.Internal D I J A B) ∧
  let I₀ := V3Invariant.I W ∅
  ModelsZFC I₀ ∧ I₀ ⊆ HOD D ∧ HOD D ⊆ D ∧ I₀ ⊆ D ∧
      (∀ x ∈ W, x.IsOrdinal → x ∈ I₀) ∧
      (∀ ⦃X⦄, Geology.Ground W X → I₀ = V3Invariant.I X ∅) ∧
      I₀ ⊂ V3Invariant.Ghod W ∧
      ∀ ⦃κ : UniversalDet.Ord⦄, Omega.Big W κ → V3Invariant.IsRamsey I₀ κ

theorem with_opening (v : Standard.StructureVopenka Ω) :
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
        (∀ κ : Ord, Cutoffs.Measurable W κ → Zero.At a κ) ∧ Applications D W ∧ Further D W ∧ NewOpening D W) ∧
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
    G,a,e,z,t,f⟩,g⟩ := V3Main.combined v
  exact ⟨⟨D,K,W,j,p,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,
    G,a,e,z,t,f,fun _ w => ⟨contains_bits j.zf w,no_relabel j.zf w j.ad⟩,
    verdicts j a p,fun _ _ m n => ⟨start j m n,fun _ r l => illustration j m n r l⟩,
    Blocks.abstract_positive j⟩,g⟩

end
end V3Becker
