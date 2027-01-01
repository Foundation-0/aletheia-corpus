import Standard.FromPredicate
import Standard.Jump

namespace UniversalDet.Standard
noncomputable section
open ZFSet Limit
variable {Ω : Cardinal.{0}} {S : Z → Prop}

theorem diagonal (v : StructureVopenka Ω) (S : Z → Prop) (F : Ord → Ord)
    (small : ∀ i < Ω.ord, F i < Ω.ord) :
    ∃ κ < Ω.ord, κ.card.ord = κ ∧ ∃ t < Ω.ord, ∃ q : Z → Z,
      Elementary S (vonNeumann (F κ)) (vonNeumann t) q ∧ MovesPast q κ (F κ) := by
  let I := Ω.ord.toZFSet
  let a (i : I) := i.val.rank
  have eq (i : I) : (a i).toZFSet = i.val := ((isOrdinal_toZFSet _).mem i.property).toZFSet_rank_eq
  have lo (i : I) : a i < Ω.ord :=
    (rank_lt_of_mem i.property).trans_eq (Ordinal.rank_toZFSet _)
  choose b η h using fun i : I => space v.1 (lo i) small
  let R (i : I) := entry S F (a i) (η i)
  have inj : Function.Injective (fun i => (R i).code) := by
    intro i k t
    have o : R i = R k := Model.code_injective t
    have e : Embeds (R i) (R k) id := by
      rw [o]
      exact ⟨fun _ y => y,fun _ _ _ _ y => y,fun _ _ _ _ => Iff.rfl⟩
    have l := (h i).identify e
    simp only [id_eq,eq] at l
    exact Subtype.ext l
  let A := ZFSet.range fun i => (R i).code
  have fam : Family Ω A := by
    refine ⟨?_,range_size inj,?_⟩
    · intro x hx
      obtain ⟨i,rfl⟩ := mem_range.mp hx
      exact Model.in_rank v.1 ((h i).valid S)
        (mem_vonNeumann.mpr ((rank_vonNeumann _).trans_lt (h i).top))
    intro x hx
    obtain ⟨i,rfl⟩ := mem_range.mp hx
    exact ⟨R i,(h i).valid S,rfl⟩
  obtain ⟨M,N,hm,hn,ne,j,e⟩ := v.2 A fam
  obtain ⟨i,t⟩ := mem_range.mp hm
  obtain ⟨k,u⟩ := mem_range.mp hn
  have l : R i = M := Model.code_injective t
  have r : R k = N := Model.code_injective u
  subst M N
  refine (h i).jump e ?_ (h k).top
  intro d
  have z : i = k := Subtype.ext ((eq i).symm.trans ((congrArg Ordinal.toZFSet d).trans (eq k)))
  exact ne (congrArg R z)

theorem to_predicate (v : StructureVopenka Ω) : Vopenka Ω := by
  refine ⟨v.1,?_⟩
  intro S
  by_contra bad
  have fail (i : Ord) : ∃ y : Ord, y < Ω.ord ∧
      (i < Ω.ord → i.card.ord = i → ¬ ∃ z < Ω.ord, ∃ j : Z → Z,
        Elementary S (vonNeumann y) (vonNeumann z) j ∧ MovesPast j i y) := by
    by_cases t : i < Ω.ord ∧ i.card.ord = i
    · by_contra! k
      exact bad ⟨i,t.1,t.2,fun y _ hy => (k y hy).2.2⟩
    exact ⟨0,Cardinal.ord_pos.mpr v.1.pos,fun a b => (t ⟨a,b⟩).elim⟩
  choose F h using fail
  obtain ⟨κ,hκ,eq,t⟩ := diagonal v S F (fun i _ => (h i).1)
  exact (h κ).2 hκ eq t

theorem structure_iff : StructureVopenka Ω ↔ Vopenka Ω :=
  ⟨to_predicate,from_predicate⟩

end
end UniversalDet.Standard
