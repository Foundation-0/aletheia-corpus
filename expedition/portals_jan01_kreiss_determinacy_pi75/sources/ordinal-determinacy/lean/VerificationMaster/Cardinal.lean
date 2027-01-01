import VerificationMaster.Ambient

namespace VerificationMaster
noncomputable section
open ZFSet UniversalDet SieveTransport Cardinal Order
open scoped Cardinal
variable {a b : Ord} {Ω : Cardinal.{0}} {X Y : Z}

theorem cardinal : Sieve.cardinal World a.toZFSet ↔ a.card.ord = a := by
  constructor
  · rintro ⟨_,k⟩
    refine (ord_card_le a).eq_of_not_lt fun lt => ?_
    exact k _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt) (sizes.mpr (by
      rw [Ordinal.card_toZFSet,Ordinal.card_toZFSet,card_ord]))
  intro h
  refine ⟨ord_iff.mpr ⟨trivial,isOrdinal_toZFSet _⟩,?_⟩
  intro x hx sz
  obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  have bad := sizes.mp sz
  rw [Ordinal.card_toZFSet,Ordinal.card_toZFSet] at bad
  rw [←h,←bad] at hi
  exact hi.not_ge (ord_card_le i)

theorem countable : Sieve.countable World X ↔ X.card ≤ ℵ₀ := by
  have e : omegaZ.card = ℵ₀ := by
    unfold omegaZ
    rw [Ordinal.card_toZFSet,Ordinal.card_omega0]
  constructor
  · rintro ⟨_,n,h,b⟩
    obtain ⟨_,rfl⟩ := omega_iff.mp h
    exact (embeds.mp b).trans_eq e
  intro h
  exact ⟨trivial,omegaZ,omega_iff.mpr ⟨trivial,rfl⟩,embeds.mpr (h.trans_eq e.symm)⟩

theorem power : Sieve.power World X Y ↔ Y = X.powerset := by
  constructor
  · exact fun h => ZFSet.ext fun z => (h.2 z).trans
      (Iff.trans (show World z ∧ Sieve.sub z X ↔ z ⊆ X from ⟨And.right,fun p => ⟨trivial,p⟩⟩) mem_powerset.symm)
  rintro rfl
  exact ⟨trivial,fun _ => mem_powerset.trans ⟨fun h => ⟨trivial,h⟩,And.right⟩⟩

theorem regular (v : Ω.IsInaccessible) : Sieve.regular World Ω.ord.toZFSet := by
  intro i k f hf
  obtain ⟨a,lt,rfl⟩ := Ordinal.mem_toZFSet_iff.mp k
  let g (x : a.toZFSet) := (read hf x).val.rank
  have out (x : a.toZFSet) : g x < Ω.ord :=
    (rank_lt_of_mem (read hf x).property).trans_eq (Ordinal.rank_toZFSet _)
  have small : #a.toZFSet < Cardinal.lift.{1} Ω := by
    rw [cardinalMk_coe_sort,Ordinal.card_toZFSet,lift_lt,←lt_ord]
    exact lt
  refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (Limit.sup_small v small out),?_⟩
  intro j y hj
  obtain ⟨x,z⟩ := pair_mem_prod.mp ((maps_iff.mp hf).2.1 (at_iff.mp hj))
  have eq : y = (read hf ⟨j,x⟩).val := (hf.1.2.2 _ x).choose_spec.2 _ hj
  rw [←((isOrdinal_toZFSet _).mem z).toZFSet_rank_eq,eq]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.lt_iSup_add_one g ⟨j,x⟩)

theorem cofinality (r : Sieve.regular World Ω.ord.toZFSet) : Ω ≤ Ω.ord.cof := by
  by_contra! lt
  let d := Ω.ord.cof.ord.toZFSet
  obtain ⟨U,cof,count⟩ := Order.exists_cof_eq (Set.Iio Ω.ord)
  have size : #d = #U := by
    rw [count,Ordinal.cof_Iio,←Ordinal.lift_cof,cardinalMk_coe_sort]
    unfold d
    rw [Ordinal.card_toZFSet,card_ord]
  obtain ⟨u⟩ := Cardinal.eq.mp size
  let g (i : d) := (u i).val.val.toZFSet
  have k : Sieve.maps World (graph d g) d Ω.ord.toZFSet := by
    refine ⟨isGraph _ _,?_⟩
    intro i j p
    obtain ⟨t,rfl⟩ := entry.mp p
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (u ⟨i,t⟩).val.property
  obtain ⟨b,bh,kb⟩ := r d (Ordinal.toZFSet_mem_toZFSet_iff.mpr (ord_lt_ord.mpr lt)) _ k
  obtain ⟨a,ah,rfl⟩ := Ordinal.mem_toZFSet_iff.mp bh
  obtain ⟨z,hz,hh⟩ := cof ⟨a,ah⟩
  obtain ⟨i,hi⟩ := u.surjective ⟨z,hz⟩
  have m : (u i).val.val < a :=
    Ordinal.toZFSet_mem_toZFSet_iff.mp (kb i.val (g i) (entry.mpr ⟨i.property,rfl⟩))
  rw [hi] at m
  exact m.not_ge hh

theorem inaccessible : Sieve.inaccessible World Ω.ord.toZFSet ↔ Ω.IsInaccessible := by
  constructor
  · rintro ⟨⟨_,big⟩,reg,strong⟩
    rw [countable,Ordinal.card_toZFSet,card_ord,not_le] at big
    refine ⟨big,cofinality reg,?_⟩
    intro k h
    obtain ⟨p,b,v,t,i⟩ := strong _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (ord_lt_ord.mpr h))
    obtain ⟨a,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp t
    have q := embeds.mp i
    rw [power.mp v,card_powerset,Ordinal.card_toZFSet,Ordinal.card_toZFSet,card_ord] at q
    exact q.trans_lt (lt_ord.mp l)
  intro v
  refine ⟨⟨cardinal.mpr (by rw [card_ord]),?_⟩,regular v,?_⟩
  · rw [countable,Ordinal.card_toZFSet,card_ord,not_le]
    exact v.aleph0_lt
  intro i hi
  obtain ⟨a,k,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  refine ⟨_,_,power.mpr rfl,Ordinal.toZFSet_mem_toZFSet_iff.mpr
    (ord_lt_ord.mpr (v.isStrongPrelimit (lt_ord.mp k))),embeds.mpr ?_⟩
  rw [card_powerset,Ordinal.card_toZFSet,Ordinal.card_toZFSet,card_ord]

end
end VerificationMaster
