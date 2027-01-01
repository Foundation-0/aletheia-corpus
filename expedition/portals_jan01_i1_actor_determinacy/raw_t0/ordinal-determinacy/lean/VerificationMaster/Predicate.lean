import VerificationMaster.Elementary
import VerificationMaster.Cardinal
import Standard.Proposition

namespace VerificationMaster
noncomputable section
open ZFSet UniversalDet SieveTransport Standard
variable {κ η ζ : Ord} {Ω : Cardinal.{0}} {P : Sieve.Region Z}

theorem jump (h : κ < η) :
    Sieve.jump World P κ.toZFSet η.toZFSet ζ.toZFSet ↔
      ∃ j, Elementary P (vonNeumann η) (vonNeumann ζ) j ∧ MovesPast j κ η := by
  constructor
  · rintro ⟨X,Y,g,t,x,y,e,a,b,c⟩
    obtain rfl := cumulative.mp x
    obtain rfl := cumulative.mp y
    obtain ⟨_,j,rfl,w⟩ := elementary.mp e
    refine ⟨j,w,fun i hi => ?_,?_⟩
    · exact (pair_graphOn.mp (at_iff.mp (a _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi)))).2.symm
    exact (pair_graphOn.mp (at_iff.mp b)).2 ▸ c
  rintro ⟨j,w,a,b⟩
  refine ⟨_,_,_,_,cumulative.mpr rfl,cumulative.mpr rfl,elementary.mpr ⟨trivial,j,rfl,w⟩,
    ?_,at_iff.mpr (pair_graphOn.mpr ⟨ord_mem h,rfl⟩),b⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  exact at_iff.mpr (pair_graphOn.mpr ⟨ord_mem (hi.trans h),(a i hi).symm⟩)

/-- The frozen definition asks for an ordinal. Derive its initiality
by applying one of the promised jumps at a limit source. -/
theorem critical (v : Ω.IsInaccessible) (h : κ < Ω.ord)
    (r : ∀ a, a ∈ Ω.ord.toZFSet → κ.toZFSet ∈ a →
      ∃ b, b ∈ Ω.ord.toZFSet ∧ Sieve.jump World P κ.toZFSet a b) :
    PredicateExtendible Ω.ord P κ := by
  have get (η : Ord) (l : κ < η) (t : η < Ω.ord) :
      ∃ ζ < Ω.ord, ∃ j, Elementary P (vonNeumann η) (vonNeumann ζ) j ∧ MovesPast j κ η := by
    obtain ⟨b,bh,k⟩ := r _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr t)
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
    obtain ⟨ζ,z,rfl⟩ := Ordinal.mem_toZFSet_iff.mp bh
    exact ⟨ζ,z,(jump l).mp k⟩
  refine ⟨h,?_,get⟩
  obtain ⟨η,t,l,lim⟩ := Limit.limit_above v h
  obtain ⟨ζ,_,j,e,w⟩ := get η l t
  have p : RankMap η ζ j := pure_map (actual_embedding.mpr e)
  have o := Iteration.maps_ordinal e (isTransitive_vonNeumann _) (isTransitive_vonNeumann _)
    (ord_mem l) (isOrdinal_toZFSet κ)
  exact p.initial lim l ⟨w.1,o.isTransitive _ w.2 (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)⟩

theorem structure_ambient :
    Sieve.Vopenka World Ω.ord.toZFSet ↔ Standard.StructureVopenka Ω := by
  constructor
  · rintro ⟨x,K,h,e⟩
    have v := inaccessible.mp x
    obtain rfl := cumulative.mp h
    apply (proposition7 v).mpr
    intro A k
    obtain ⟨i,l,_,a⟩ := e A trivial k
    obtain ⟨κ,b,rfl⟩ := Ordinal.mem_toZFSet_iff.mp l
    have q := critical v b a
    refine ⟨κ.card,(predicate_iff v).mpr ?_⟩
    rwa [q.2.1]
  intro v
  refine ⟨inaccessible.mpr v.1,_,cumulative.mpr rfl,?_⟩
  intro A _ ha
  obtain ⟨k,p⟩ := (proposition7 v.1).mp v A ha
  obtain ⟨h,_,g⟩ := (predicate_iff v.1).mp p
  refine ⟨k.ord.toZFSet,Ordinal.toZFSet_mem_toZFSet_iff.mpr h,
    ord_iff.mpr ⟨trivial,isOrdinal_toZFSet _⟩,?_⟩
  intro a m u
  obtain ⟨η,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp m
  have low := Ordinal.toZFSet_mem_toZFSet_iff.mp u
  obtain ⟨ζ,t,j,y⟩ := g η low l
  exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr t,(jump low).mpr ⟨j,y⟩⟩

theorem predicate : Sieve.Vopenka World Ω.ord.toZFSet ↔ UniversalDet.Vopenka Ω :=
  structure_ambient.trans Standard.structure_iff

theorem initial : Sieve.initial World ↔ ∃ Ω, Standard.StructureVopenka Ω := by
  constructor
  · rintro ⟨_,o,h⟩
    have t := (ord_iff.mp h.1.1.1.1).2.toZFSet_rank_eq
    have v : Sieve.Vopenka World o.rank.toZFSet := by rwa [t]
    refine ⟨o.rank.card,structure_ambient.mp ?_⟩
    rwa [cardinal.mp v.1.1.1]
  rintro ⟨Ω,v⟩
  exact ⟨zfc,_,structure_ambient.mpr v⟩

end
end VerificationMaster
