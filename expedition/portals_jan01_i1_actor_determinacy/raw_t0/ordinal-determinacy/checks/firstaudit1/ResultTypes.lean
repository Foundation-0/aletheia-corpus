import VerificationMaster.Result
namespace MasterResult
open ZFSet UniversalDet VerificationMaster Foundations ExteriorHigh Integration Boundary
open Search.Code Search.Code.Small Measure TA Forcing Expanded Revised Unified
variable {M D W K X A : Z} {Ω : Cardinal.{0}} {χ : Ord}

example (v : Standard.StructureVopenka Ω) :
    ∃ D K W, Integration.Joint Ω D K W ∧ ParameterGames D W ∧ SequenceGames D W ∧
    MartinPart D ∧ Stronger.ExampleOnReals D ∧ ¬ RealUA D ∧ UnboundedExtendibles D ∧
    MitchellChoice.Results D W ∧
    (∃ δ, ExtendibleIn W δ ∧ TA.Application.Inaccessible W δ ∧ TA.Application.Cover W D δ ∧
      Approx.Property W D δ ∧ ∀ η > δ, ExtendibleIn W η → ExtendibleIn D η) ∧
    EveryGap W D ∧ Intrinsic.Results D ∧ Cutoffs.Results D ∧ Expanded.Binary D ∧
    OrdinalUA D ∧ ¬ OrdinalUA W ∧ TA.UA D ∧ ¬ TA.UA W ∧ Games.Agreement D W ∧
    Games.Added D W ∧ Interpretation D ∧ D = (Berkeley.N W).carrier ∧ Sieve.ctm World W ∧
    Sieve.countable World D ∧ Sieve.N (Sieve.inside W) = Sieve.inside D ∧
    Sieve.Together (Sieve.inside W) (Sieve.inside D) ∧
    Sieve.companion (Sieve.inside W) (Sieve.inside D) ∧
    Sieve.patterns (Sieve.inside W) (Sieve.inside D) ∧
    Sieve.Words (Sieve.inside D) ∧ Sieve.Bare (Sieve.inside D) ∧
    Sieve.C (Sieve.inside D) ∧ Sieve.E (Sieve.inside D) ∧ Sieve.criterion (Sieve.inside D) ∧
    Sieve.D (Sieve.inside D) ∧ Sieve.F (Sieve.inside W) ∧
    Selection.Application D W ∧ ClubPart D ∧ ¬ ArbitraryUA D ∧
    ∃ G, ∃ a : MitchellChoice.Actual D W G, Outside a ∧
      ∀ κ : Ord, Cutoffs.Measurable W κ → Zero.At a κ :=
  VerificationMaster.result v


example : Sieve.Joint World ∧ Sieve.A World ∧ Sieve.B World ∧ Sieve.G World ∧
    Sieve.SameWitness World ∧ ∀ U : Z, Sieve.C (Sieve.inside U) ∧ Sieve.D (Sieve.inside U) ∧
    Sieve.E (Sieve.inside U) ∧ Sieve.F (Sieve.inside U) ∧ Sieve.Words (Sieve.inside U) ∧
    Sieve.Bare (Sieve.inside U) ∧ (Sieve.ZF (Sieve.inside U) → Sieve.criterion (Sieve.inside U)) :=
  VerificationMaster.concordance
local notation "S" => Sieve.inside M
example : Sieve.D S := SieveTransport.martincrit M
example (x y : Z) :
    Sieve.reducible (SieveTransport.Real.stream x) (SieveTransport.Real.stream y) ↔
      Boundary.Computes y x := SieveTransport.RM.correct x y
example (m : ModelsZF M) (h : X ∈ M) (c : χ.toZFSet ∈ M) :
    Sieve.complementing S X A χ.toZFSet ↔ AtBound M X A χ := Nice.bound m h c
example (m : ModelsZF M) (h : X ∈ M) :
    (∀ d, Sieve.ordinal S d → Sieve.complementing S X A d) ↔ Absolute M X A :=
  Nice.absolute m h
example : Sieve.F S := Selection.external M
example (z : Sieve.ZFC S) (sc : Sieve.properClass S (Sieve.supercompact S))
    (x : Sieve.game S X A) (c : ∀ d, Sieve.ordinal S d → Sieve.complementing S X A d)
    (k : Z) (o : Sieve.ordinal S k) :
    Sieve.homogeneous S X A k ∧ Sieve.homogeneous S X (Selection.opposite M X A) k :=
  Selection.high z sc x c k o
example (m : ModelsZFC M) (sc : UnboundedSupercompacts M)
    (x : X ∈ M) (ne : X.Nonempty) (p : IsPayoff M X A) (f : Absolute M X A)
    (c : χ.toZFSet ∈ M) :
    Selection.Both M X A χ ∧ Selection.Both M X (Selection.opposite M X A) χ :=
  Selection.paired m sc x ne p f c
example (m : ModelsZFC M) (sc : UnboundedSupercompacts M)
    (x : X ∈ M) (ne : X.Nonempty) (p : IsPayoff M X A) (f : Absolute M X A) :
    ∀ θ : Ord, CardinalIn M θ → Ordinal.omega0 ≤ θ →
      Homogeneous M X A θ ∧ Homogeneous M X (Selection.opposite M X A) θ ∧
      Selection.Both M X A θ ∧ Selection.Both M X (Selection.opposite M X A) θ :=
  Selection.every m sc x ne p f
example (j : Integration.Joint Ω D K W) :
    ∀ Y ∈ D, Y.Nonempty → ∀ U, IsPayoff D Y U →
      Absolute W Y U ∧ WinnerIn W Y U ∧ ArbitrarilyHigh W Y U ∧
      ∀ χ : Ord, χ.toZFSet ∈ W →
        Selection.Both W Y U χ ∧ Selection.Both W Y (Selection.opposite W Y U) χ :=
  Selection.application j
end MasterResult
