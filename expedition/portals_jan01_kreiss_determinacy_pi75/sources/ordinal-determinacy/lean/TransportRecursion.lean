import SieveInventory
import TransportPredicates

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


namespace Tower
open Search.Code.Listing
variable {ι : Type} {K N : Z}

def JumpMem (W N K X x : Z) :=
  x = X ∨ x ∈ X ∨ ∃ C ∈ W, Count W N X C ∧ ∃ P ∈ W, Power W C P ∧
    ∃ T ∈ W, Product W P K T ∧ ∃ H ∈ W, Stop W T H ∧ x ∈ H
def NextValue (W N K i F X : Z) :=
  ∀ x ∈ W, x ∈ X ↔ x ∈ K ∨ ∃ j ∈ i, ∃ t ∈ W, Value W F j t ∧ JumpMem W N K t x
def History (W N K i X : Z) := ∃ F ∈ W,
  (∀ j ∈ i, ∃ y ∈ W, Value W F j y ∧ NextValue W N K j F y) ∧ NextValue W N K i F X
def First (W N K : Z) := OrdinalTest K ∧ ∃ C ∈ W, Count W N K C ∧ K ∉ C ∧ ∀ j ∈ K, j ∈ C
def Level (W i X : Z) := ∃ N ∈ W, Seed.Omega N ∧ ∃ K ∈ W, First W N K ∧ History W N K i X

theorem jump_iff (m : ModelsZF W) (hk : K ∈ W) (hx : X ∈ W) :
    JumpMem W omegaZ K X x ↔ x ∈ jump W K X := by
  have c := countable_in m hx
  have p : powers W (CountableIn W X) ∈ W := m.power _ c
  have t := m.product p hk
  have h := (hart_spec m t).1
  rw [JumpMem,jump,mem_union,mem_insert_iff,or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨C,hc,e,P,hp,f,T,ht,g,H,hh,k,a⟩
    obtain rfl := (count_eq m hx hc).mp e
    obtain rfl := (power_eq m c hp).mp f
    obtain rfl := (product_eq m p hk ht).mp g
    obtain rfl := (stop_eq m t hh).mp k
    exact a
  · exact fun a => ⟨_,c,(count_eq m hx c).mpr rfl,_,p,(power_eq m c p).mpr rfl,
      _,t,(product_eq m p hk t).mpr rfl,_,h,(stop_eq m t h).mpr rfl,a⟩

theorem rise_eq (m : ModelsZF W) (hk : K ∈ W) (hi : i ∈ W) (hf : F ∈ W) (hx : X ∈ W) :
    NextValue W omegaZ K i F X ↔ X = rise W K i F := by
  have hr : rise W K i F ∈ W := by
    unfold rise
    apply m.un hk
    apply m.union
    apply im_mem m hi
    unfold jump bound
    uniform
  have e (x : Z) : x ∈ rise W K i F ↔
      x ∈ K ∨ ∃ j ∈ i, ∃ t ∈ W, Value W F j t ∧ JumpMem W omegaZ K t x := by
    rw [rise_iff]
    refine or_congr Iff.rfl (exists_congr fun j => and_congr_right fun a => ?_)
    have b := m.trans _ hi a
    have c := ev_old m hf b
    refine ⟨fun k => ⟨_,c,(value_eq m hf b c).mpr rfl,(jump_iff m hk c).mpr k⟩,?_⟩
    rintro ⟨t,ht,v,l⟩
    obtain rfl := (value_eq m hf b ht).mp v
    exact (jump_iff m hk ht).mp l
  exact ⟨fun h => extW m hx hr fun x a => (h x a).trans (e x).symm,
    by rintro rfl; exact fun _ _ => e _⟩

theorem history_iff (m : ModelsZF W) (hk : K ∈ W) (hi : i ∈ W) (o : i.IsOrdinal) (hx : X ∈ W) :
    History W omegaZ K i X ↔ Stage W K i X := by
  constructor
  · rintro ⟨F,hf,r,h⟩
    refine ⟨o,F,hf,?_,(rise_eq m hk hi hf hx).mp h⟩
    intro j a
    have b := m.trans _ hi a
    obtain ⟨y,hy,t,g⟩ := r j a
    exact ((value_eq m hf b hy).mp t).symm.trans ((rise_eq m hk b hf hy).mp g)
  · rintro ⟨_,F,hf,r,h⟩
    refine ⟨F,hf,?_,(rise_eq m hk hi hf hx).mpr h⟩
    intro j a
    have b := m.trans _ hi a
    have c := ev_old m hf b
    exact ⟨_,c,(value_eq m hf b c).mpr rfl,(rise_eq m hk b hf c).mpr (r j a)⟩

theorem first_iff (m : ModelsZF W) (hk : K ∈ W) : First W omegaZ K ↔ OmegaOne W K := by
  constructor
  · rintro ⟨o,C,hc,e,p,q⟩
    obtain rfl := (count_eq m hk hc).mp e
    exact ⟨hk,ordinal_iff.mp o,p,q⟩
  · intro h
    have c := countable_in m hk
    exact ⟨ordinal_iff.mpr h.ord,_,c,(count_eq m hk c).mpr rfl,h.large,h.small⟩

theorem level_eq (m : ModelsZF W) (k : OmegaOne W K) (hi : i ∈ W)
    (o : i.IsOrdinal) (hx : X ∈ W) : Level W i X ↔ X = level W K i := by
  constructor
  · rintro ⟨N,_,n,L,hl,l,h⟩
    obtain rfl := Seed.omega_iff.mp n
    obtain rfl := ((first_iff m hl).mp l).unique k
    exact (pickValue_eq (p := Stage W L i) (fun _ _ _ _ a b => a.unique b) hx
      ((history_iff m hl hi o hx).mp h)).symm
  · rintro rfl
    refine ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,_,k.old,(first_iff m k.old).mpr k,
      (history_iff m k.old hi o hx).mpr ⟨o,_,graph_mem m hi (level_definable m k.old),
        ?_,level_rec m k.old hi o⟩⟩
    intro j a
    rw [ev_graph a,level_rec m k.old (m.trans _ hi a) (o.mem a)]
    ext x
    rw [rise_iff,rise_iff]
    exact or_congr Iff.rfl (exists_congr fun t => and_congr_right fun b => by
      rw [ev_graph b,ev_graph (o.mem_trans b a)])

end Tower


end
end SieveTransport
