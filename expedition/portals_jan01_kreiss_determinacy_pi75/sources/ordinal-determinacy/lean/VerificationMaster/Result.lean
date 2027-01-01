import VerificationMaster.Paper
import VerificationMaster.High
import TransportReduction
import Literature.Club

/-! The independently frozen general statements and direct application to the same
    D = N^W. The relative positive L(ℝ) problem is independent of this theorem. -/
namespace VerificationMaster
noncomputable section
open UniversalDet ZFSet Search.Code Search.Code.Small Measure Forcing TA Boundary
open Integration Unified Expanded Revised SieveTransport
variable {Ω : Cardinal.{0}}

theorem result (v : Standard.StructureVopenka Ω) :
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
      Sieve.D (Sieve.inside D) ∧ Sieve.F (Sieve.inside W) ∧
      Selection.Application D W ∧ ClubPart D ∧ ¬ ArbitraryUA D ∧
      ∃ G, ∃ a : MitchellChoice.Actual D W G, Outside a ∧
        ∀ κ : Ord, Cutoffs.Measurable W κ → Zero.At a κ := by
  obtain ⟨D,K,W,j,p,q,m,e,n,u,r,t,b,i,c,x,y,z,l,k,ag,ad,intp,idw,w,d,h,tot,cmp,pat,wd,br,
    ua,tw,cr,G,a,o,zero⟩ := VerificationMaster.paper v
  exact ⟨D,K,W,j,p,q,m,e,n,u,r,t,b,i,c,x,y,z,l,k,ag,ad,intp,idw,w,d,h,tot,cmp,pat,wd,br,
    ua,tw,cr,martincrit D,Selection.external W,Selection.application j,Literature.club j.zf j.ad,
    (Literature.commonreal j.zf j.ad).2.2,G,a,o,zero⟩

/-- The large-cardinal construction is interpreted in the ambient universe.
Each standalone implication is interpreted for every transitive set model,
so the arbitrary-model hypotheses retain their literal force. -/
theorem concordance :
    Sieve.Joint World ∧ Sieve.A World ∧ Sieve.B World ∧ Sieve.G World ∧ Sieve.SameWitness World ∧
    ∀ M : Z, let S := Sieve.inside M
      Sieve.C S ∧ Sieve.D S ∧ Sieve.E S ∧ Sieve.F S ∧ Sieve.Words S ∧ Sieve.Bare S ∧
        (Sieve.ZF S → Sieve.criterion S) :=
  ⟨joint, SieveTransport.main, companion, VerificationMaster.exterior, VerificationMaster.same,
   fun M => ⟨gameUA M,martincrit M,classTower M,Selection.external M,
      SieveTransport.words M,bare M,criterion M⟩⟩

end
end VerificationMaster
