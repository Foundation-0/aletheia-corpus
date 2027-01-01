import SieveInventory
import TransportLarge
import Standard.Proposition

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Cardinal
open scoped Cardinal
variable {κ β : Ord}
theorem card_le (u : Sieve.embeds ambient X Y) : X.card ≤ Y.card := by
  obtain ⟨f,h,inj⟩ := u
  have g := (maps_iff.mp h).2
  let F : X → Y := fun a => ⟨(g.2 _ a.property).choose,
    (pair_mem_prod.mp (g.1 (g.2 _ a.property).choose_spec.1)).2⟩
  have e (a : X) : Sieve.atGraph f a.val (F a).val :=
    at_iff.mpr (g.2 _ a.property).choose_spec.1
  have hf : Function.Injective F := by
    intro i j h
    exact Subtype.ext (inj _ _ _ (e i) (h.symm ▸ e j))
  have k := Cardinal.mk_le_of_injective hf
  rwa [cardinalMk_coe_sort,cardinalMk_coe_sort,lift_le] at k

theorem graph_map (q : Z → Z) (h : ∀ x ∈ X, q x ∈ Y) :
    Sieve.maps ambient (graphOn X q) X Y := by
  refine maps_iff.mpr ⟨trivial,?_,?_⟩
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_graphOn.mp hp
    exact pair_mem_prod.mpr ⟨hz,h _ hz⟩
  · exact fun x hx => ⟨_,pair_graphOn.mpr ⟨hx,rfl⟩,fun _ g => (pair_graphOn.mp g).2⟩

theorem reg (r : Sieve.regular ambient κ.toZFSet) : κ.cof.ord = κ := by
  refine (Ordinal.ord_cof_le κ).eq_of_not_lt ?_
  intro bad
  obtain ⟨U,h,c⟩ := Order.exists_cof_eq (Set.Iio κ)
  let A := κ.cof.ord.toZFSet
  have e : #A = #U := by
    rw [c,Ordinal.cof_Iio,←Ordinal.lift_cof,cardinalMk_coe_sort,
      show A = κ.cof.ord.toZFSet from rfl,Ordinal.card_toZFSet,card_ord]
  obtain ⟨f⟩ := Cardinal.eq.mp e
  classical
  let q (x : Z) := if h : x ∈ A then (f ⟨x,h⟩).val.val.toZFSet else ∅
  have ev (z : A) : q z.val = (f z).val.val.toZFSet := by simp [q,z.property]
  have ins (x : Z) (hx : x ∈ A) : q x ∈ κ.toZFSet := by
    rw [ev ⟨x,hx⟩]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (f ⟨x,hx⟩).val.property
  obtain ⟨b,hb,bound⟩ := r _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr bad) _ (graph_map q ins)
  obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
  obtain ⟨t,ht,le⟩ := h ⟨i,hi⟩
  obtain ⟨z,hz⟩ := f.surjective ⟨t,ht⟩
  have lt := bound _ _ (at_iff.mpr (pair_graphOn.mpr ⟨z.property,rfl⟩))
  rw [ev,hz,Ordinal.toZFSet_mem_toZFSet_iff] at lt
  exact lt.not_ge le

theorem inacc (h : Sieve.inaccessible ambient κ.toZFSet) : κ.cof.IsInaccessible := by
  obtain ⟨u,r,s⟩ := h
  have eq := reg r
  refine ⟨?_,(Ordinal.cof_ord_cof κ).ge,?_⟩
  · rw [←ord_lt_ord,ord_aleph0,eq]
    by_contra! le
    have sub := Ordinal.toZFSet_subset_toZFSet_iff.mpr le
    refine u.2 ⟨trivial,omegaZ,omega_iff.mpr ⟨trivial,rfl⟩,_,
      graph_map id (fun _ hx => sub hx),?_⟩
    intro i j y p q
    exact (pair_graphOn.mp (at_iff.mp p)).2.symm.trans (pair_graphOn.mp (at_iff.mp q)).2
  · intro a ha
    obtain ⟨P,b,⟨_,e⟩,hb,f⟩ := s _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr
      ((ord_lt_ord.mpr ha).trans_eq eq))
    have ep : P = a.ord.toZFSet.powerset :=
      ZFSet.ext fun z => (e z).trans ((and_iff_right trivial).trans mem_powerset.symm)
    obtain ⟨j,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
    have k := card_le f
    rw [ep,card_powerset,Ordinal.card_toZFSet,card_ord,Ordinal.card_toZFSet] at k
    exact k.trans_lt (Cardinal.lt_ord.mp (l.trans_eq eq.symm))

end
end SieveTransport
