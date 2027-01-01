import VerificationMaster.Paper
import Literature.Inner

namespace MasterMiddle
open ZFSet UniversalDet VerificationMaster Foundations ExteriorHigh Integration Boundary
open Search.Code Search.Code.Small Measure TA Forcing Expanded Revised Unified
variable {M X Y P R U V Z' T H A D W K I J : Z} {Ω : Cardinal.{0}}

section Joint
example : Sieve.A World := SieveTransport.main
example : Sieve.Joint World := VerificationMaster.joint
example : Sieve.B World := VerificationMaster.companion
example : Sieve.G World := VerificationMaster.exterior
example : Sieve.SameWitness World := VerificationMaster.same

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
    ∃ G, ∃ a : MitchellChoice.Actual D W G, Outside a ∧
      ∀ κ : Ord, Cutoffs.Measurable W κ → Zero.At a κ :=
  VerificationMaster.paper v

example (v : Sieve.Vopenka World Ω.ord.toZFSet) :
    ∃ D K W, Integration.Joint Ω D K W ∧ Sieve.ctm World W ∧ Sieve.countable World D ∧
      Sieve.N (Sieve.inside W) = Sieve.inside D ∧ SieveTransport.FullPair W D ∧
      ∃ G, ∃ a : MitchellChoice.Actual D W G, Outside a :=
  blind v
end Joint

local notation "S" => Sieve.inside M
example (h : Sieve.ZF S) (d : Sieve.DC S) (t : Sieve.TA S) : Sieve.UA S ∧
    Sieve.uniqueness S ∧ Sieve.orders S ∧ Sieve.agreement S ∧ Sieve.leastComparison S :=
  SieveTransport.gameUA M h d t
example (h : Sieve.ZF S) (d : Sieve.DC S) (t : Sieve.TA S) : Sieve.tower S :=
  SieveTransport.classTower M h d t
example (h : Sieve.ZF S) : ∀ I J U V, Sieve.measure S I U → Sieve.measure S J V →
    (Sieve.compare S I J U V ↔ Sieve.productTest S I J U V) := SieveTransport.criterion M h
example : Sieve.Words S := SieveTransport.words M
example : Sieve.Bare S := SieveTransport.bare M
example (m : ModelsZF M) (a : IsMeasure M I U) (b : IsMeasure M J V) :
    Sieve.compare S I J U V ↔ Boundary.Square M I J U V := SieveTransport.compare_iff m a b
example (m : ModelsZF M) (a : IsMeasure M I U) (b : IsMeasure M J V) :
    Sieve.productTest S I J U V ↔ ProductTest M I J U V := SieveTransport.product_iff m a b
example (m : ModelsZFC M) : Sieve.properClass S (Sieve.supercompact S) ↔ UnboundedSupercompacts M :=
  GH.many m
example (m : ModelsZFC M) (u : UnboundedSupercompacts M) (h : Y ∈ M) (o : Y.IsOrdinal) :
    Sieve.canonicalSet S Y X ↔ X ∈ Berkeley.sets M Y := GH.canonical m u h o
example (m : ModelsZFC M) (u : UnboundedSupercompacts M) :
    Sieve.N S = Sieve.inside (Berkeley.N M).carrier := VerificationMaster.identity m u
example (j : Integration.Joint Ω D K W) : Sieve.N (Sieve.inside W) = Sieve.inside D :=
  restoration j

example (m : ModelsZF M) (hd : D ∈ M) (hx : X ∈ M) (hy : Y ∈ M) (hz : Z' ∈ M)
    (t : T ∈ M) (u : H ∈ M) (f : Forced M D X Y Z' T H)
    (o : Sieve.forcing S P R) (e : Sieve.embeds S P D) : Sieve.partition S P R X Y Z' T H :=
  Nice.partition m hd hx hy hz t u f o e
example (m : Sieve.ZFC S) (u : Sieve.properClass S (Sieve.supercompact S))
    (x : Sieve.N S X) (a : Sieve.N S A) (g : Sieve.game S X A) :
    (∀ d, Sieve.ordinal S d → Sieve.complementing S X A d) ∧ Sieve.determined S X A :=
  first_two m u x a g
example (m : ModelsZF M) (h : X ∈ M) (u : ArbitrarilyHigh M X A) :
    Sieve.properClass S (fun k => Sieve.cardinal S k ∧ Sieve.homogeneous S X A k) :=
  SieveTransport.high m h u
example : Boundary.Sacks := Literature.sacks
example (m : ModelsZF M) (ad : AD M) (k : OmegaOne M K) {x : Z} (h : x ∈ Cantor M) :
    ∃ B ∈ M, Club K B ∧ ∀ a ∈ B, (∀ b ∈ a, ∃ c ∈ a, b ∈ c) ∧
      ∃ y ∈ Cantor M, Computes y x ∧
        ∀ b ∈ K, (b ∈ a ↔ ∃ z ∈ degree M y, Codes M z b) :=
  Literature.sacks M m ad K k x h
end MasterMiddle
