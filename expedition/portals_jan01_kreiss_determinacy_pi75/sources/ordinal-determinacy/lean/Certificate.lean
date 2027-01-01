import TransportReverse
import VerificationMaster.High

/- This package is a consumer. Production modules of all three packets are
   imported without changing their definitions or their namespace roots. -/
namespace SieveDelivery
open UniversalDet ZFSet SieveTransport
open Expanded MitchellChoice
noncomputable section

/-- The ambient and internal universes of the inventory are different. -/
theorem statements :
    Sieve.Standard ambient ∧ Sieve.ZFC ambient ∧
    (Sieve.initial ambient ↔ ∃ Ω, Standard.StructureVopenka Ω) ∧
    Sieve.Joint ambient ∧ Sieve.SameWitness ambient ∧
    Sieve.A ambient ∧ Sieve.B ambient ∧ Sieve.G ambient ∧
    ∀ W : Z, let w := Sieve.inside W
             Sieve.F w ∧ Sieve.C w ∧ Sieve.D w ∧ Sieve.E w ∧
             Sieve.Words w ∧ Sieve.Bare w ∧ (Sieve.ZF w → Sieve.criterion w) :=
  ⟨VerificationMaster.standard, VerificationMaster.zfc, VerificationMaster.initial,
   VerificationMaster.joint, VerificationMaster.same, SieveTransport.main,
   VerificationMaster.companion, VerificationMaster.exterior, fun W =>
   ⟨VerificationMaster.Selection.external W, gameUA W, martincrit W, classTower W,
    words W, bare W, criterion W⟩⟩

def martin (d : Sieve.Region Z) :=
  ∃ t C J m, Sieve.two d t ∧ Sieve.words d t C ∧ Sieve.degrees d C J ∧
    Sieve.martin d C J m ∧ Sieve.measure d J m ∧
    ∀ I U, Sieve.measure d I U → (∃ a, Sieve.ordinal d a ∧ Sieve.equalSize d I a) →
      Sieve.equivalences d I U C J m ∧
      ∀ K w, Sieve.ct d C K → Sieve.fineNormal d C K w → Sieve.equivalences d I U C K w

def payoffs (w d : Sieve.Region Z) :=
  ∀ X A, d X → d A → Sieve.game w X A →
    (∀ k, Sieve.ordinal w k → Sieve.complementing w X A k) ∧
    Sieve.determined w X A ∧
    Sieve.properClass w (fun k => Sieve.cardinal w k ∧ Sieve.homogeneous w X A k)

/-- Apply the external and Martin theorems at the particular W and D
    obtained from a single use of the restoration proof. -/
theorem realization (h : Sieve.initial ambient) :
    ∃ Ω : Cardinal.{0}, ∃ D K W, Integration.Joint Ω D K W ∧
      D = (Foundations.Berkeley.N W).carrier ∧
      Sieve.N (Sieve.inside W) = Sieve.inside D ∧
      Sieve.ctm ambient W ∧ Sieve.countable ambient D ∧ FullPair W D ∧
      Sieve.AD (Sieve.inside D) ∧ martin (Sieve.inside D) ∧
      payoffs (Sieve.inside W) (Sieve.inside D) ∧
      ∃ G, ∃ a : Actual D W G, Outside a := by
  obtain ⟨Ω,D,K,W,j,i,t,p,a⟩ := SieveTransport.same h
  have c := VerificationMaster.restoration j
  have e := (ad_iff j.zf).mpr j.ad
  have u := (VerificationMaster.GH.many j.zfc).mpr
    (Foundations.unbounded_supercompacts j.zfc.1 j.exteriorLarge)
  refine ⟨Ω,D,K,W,j,i,c,t,(VerificationMaster.both j).2.1,p,e,
    martincrit D p.1.ax e,?_,a⟩
  rw [←c]
  exact VerificationMaster.Selection.external W t.2.2 u

end
end SieveDelivery
