import VerificationMaster.External
import Revised.Result

/-! The full revised tuple and frozen interpretation on one common D,K,W,G,a.
No selection from two different existence statements. -/
namespace VerificationMaster
noncomputable section
open UniversalDet ZFSet Search.Code Search.Code.Small Measure Forcing TA Boundary
open Integration Unified Expanded Revised SieveTransport
variable {Ω : Cardinal.{0}}

theorem paper (v : Standard.StructureVopenka Ω) :
    ∃ D K W, Joint Ω D K W ∧ ParameterGames D W ∧ SequenceGames D W ∧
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
      ∃ G, ∃ a : MitchellChoice.Actual D W G, Outside a ∧
        ∀ κ : Ord, Cutoffs.Measurable W κ → Zero.At a κ := by
  obtain ⟨D,K,W,j,p,q,m,e,n,u,r,t,b,i,c,x,y,z,l,k,ag,ad,intp,G,a,o,zero⟩ :=
    Revised.paper (Standard.structure_iff.mp v)
  obtain ⟨w,d,h,_,_⟩ := both j
  obtain ⟨tot,cmp,pat,words',bare'⟩ := fullPair j u o
  exact ⟨D,K,W,j,p,q,m,e,n,u,r,t,b,i,c,x,y,z,l,k,ag,ad,intp,j.identity,w,d,
    restoration j,tot,cmp,pat,words',bare',gameUA D,classTower D,criterion D h,G,a,o,zero⟩

theorem blind (v : Sieve.Vopenka World Ω.ord.toZFSet) :
    ∃ D K W, Joint Ω D K W ∧ Sieve.ctm World W ∧ Sieve.countable World D ∧
      Sieve.N (Sieve.inside W) = Sieve.inside D ∧ FullPair W D ∧
      ∃ G, ∃ a : MitchellChoice.Actual D W G, Outside a := by
  obtain ⟨D,K,W,j,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,d,h,t,c,p,f,r,_,_,_,G,a,o,_⟩ :=
    paper (structure_ambient.mp v)
  exact ⟨D,K,W,j,w,d,h,⟨t,c,p,f,r⟩,G,a,o⟩

end
end VerificationMaster
