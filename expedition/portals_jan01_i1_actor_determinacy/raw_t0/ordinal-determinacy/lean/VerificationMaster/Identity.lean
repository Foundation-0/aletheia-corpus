import VerificationMaster.Canonical
import VerificationMaster.Carrier
import TransportPair
import Standard.Result

namespace VerificationMaster
noncomputable section
open ZFSet UniversalDet SieveTransport Foundations
variable {W M D K : Z} {Ω : Cardinal.{0}}

theorem identity (m : ModelsZFC M) (u : UnboundedSupercompacts M) :
    Sieve.N (Sieve.inside M) = Sieve.inside (Berkeley.N M).carrier := by
  have e {y : Z} (h : y ∈ M) :
      Sieve.clubFilter (Sieve.inside M) (Berkeley.sets M y) = Sieve.inside (Berkeley.filter M y) :=
    funext fun _ => propext (GH.filter m.1 h)
  funext x
  apply propext
  change _ ↔ x ∈ Berkeley.carrier M
  rw [Berkeley.carrier,mem_sep]
  constructor
  · rintro ⟨y,C,o,_,v,b⟩
    obtain ⟨hy,k⟩ := ord_iff.mp o
    obtain ⟨δ,rfl⟩ : ∃ δ : Ord, δ.toZFSet = y := ⟨_,k.toZFSet_rank_eq⟩
    obtain rfl := (GH.seeds m u hy k).mp v
    rw [e hy] at b
    exact ⟨b.1,δ,hy,(constructible_iff m.1 hy).mp b⟩
  rintro ⟨_,δ,h,t⟩
  refine ⟨_,_,ord_iff.mpr ⟨h,isOrdinal_toZFSet δ⟩,Berkeley.sets_in m.1 h,
    (GH.seeds m u h (isOrdinal_toZFSet δ)).mpr rfl,?_⟩
  rw [e h]
  exact (constructible_iff m.1 h).mpr t

theorem restoration (j : Integration.Joint Ω D K W) :
    Sieve.N (Sieve.inside W) = Sieve.inside D := by
  rw [identity j.zfc (unbounded_supercompacts j.zfc.1 j.exteriorLarge)]
  exact congrArg Sieve.inside j.identity.symm

theorem same : Sieve.SameWitness World := by
  intro h
  obtain ⟨_,_,_,W,j,_,t,p,_⟩ := SieveTransport.same h
  refine ⟨W,t,?_⟩
  dsimp only
  rw [restoration j]
  exact p

theorem joint : Sieve.Joint World := by
  intro h
  obtain ⟨w,t,p⟩ := same h
  exact ⟨w,t,p.1⟩

theorem companion : Sieve.B World := by
  intro h
  obtain ⟨w,t,p⟩ := same h
  exact ⟨w,t,p.2.1⟩

theorem exterior : Sieve.G World := by
  intro h
  obtain ⟨w,t,p⟩ := same h
  exact ⟨w,t,p.1.fibers,p.1.ordinalUA,p.1.failsUA⟩

end
end VerificationMaster
