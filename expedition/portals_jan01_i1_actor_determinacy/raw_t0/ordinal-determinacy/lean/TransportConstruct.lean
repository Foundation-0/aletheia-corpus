import SieveInventory
import TransportSame

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


open Foundations Foundations.Construct
variable {α β γ : Ord} {d : Z}

theorem seed_iff (m : ModelsZF W) (hd : d ∈ W) :
    Sieve.hullSeed (Sieve.inside W) (Berkeley.sets W d) X ↔
      X = Berkeley.base (Berkeley.sets W d) := by
  have old := Berkeley.base_in m (Berkeley.sets_in m hd)
  have t := Berkeley.base_trans W d
  have tr : Sieve.trans (Berkeley.base (Berkeley.sets W d)) := fun _ a _ b => t _ a b
  have c := mem_insert (Berkeley.sets W d)
    (Berkeley.sets W d ∪ (⋃₀ Berkeley.sets W d ∪ ⋃₀ ⋃₀ Berkeley.sets W d))
  constructor
  · rintro ⟨_,u,v,h⟩
    exact ZFSet.ext fun _ => ⟨h _ old tr c _,fun k => Berkeley.least (fun _ a _ => u _ a _) v k⟩
  · rintro rfl
    exact ⟨old,tr,c,fun _ _ u v _ h => Berkeley.least (fun _ a _ => u _ a _) v h⟩

theorem defSub_iff (m : ModelsZF W) (hx : X ∈ W) (hf : F ∈ W) :
    Sieve.definableSub (Sieve.inside W) (Sieve.inside F) X B ↔ Definable X F B := by
  constructor
  · rintro ⟨_,a,p,h,e⟩
    refine ⟨fun x k => ((e x).mp k).1,_,translate p (up (List.finRange a.length)),
      a.get,(enum_params _ _).mp h,?_⟩
    intro x t
    rw [sat_translate,up_map,enum_list]
    exact (e x).trans (and_iff_right t)
  · intro h
    refine ⟨definable_in m hx hf h,?_⟩
    obtain ⟨s,n,p,v,hv,q⟩ := h
    refine ⟨List.ofFn v,encode p (shift Fin.val),(ofFn_params _ _).mpr hv,?_⟩
    intro x
    have a := sat_encode (W := X) (P := Sieve.inside F) p (bindVar x v)
      (shift Fin.val) (x :: List.ofFn v) (by intro i; cases i <;> simp [shift,bindVar])
    exact ⟨fun t => ⟨s t,a.mpr ((q _ (s t)).mp t)⟩,fun t => (q _ t.1).mpr (a.mp t.2)⟩

theorem lim_iff : Sieve.limit α.toZFSet ↔ Order.IsSuccLimit α := by
  rw [←Limit.noLast_iff]
  simp [Sieve.limit,Sieve.inhabited,Limit.NoLast]

theorem history (m : ModelsZF W) (hx : X ∈ W) (hf : F ∈ W) (ha : α.toZFSet ∈ W) :
    ∃ H, Sieve.graph (Sieve.inside W) H (fun i => Sieve.leOrd i α.toZFSet) ∧
      ∀ i t, Sieve.atGraph H i t ↔ ∃ β ≤ α, i = β.toZFSet ∧ t = stage X F β := by
  have hb : (α+1).toZFSet ∈ W := by
    rw [Ordinal.toZFSet_add_one]
    exact m.adjoin ha ha
  obtain ⟨H,hh,h⟩ := Recurrence.exists_history rule_code m (m.ordered hx hf)
    (isOrdinal_toZFSet _) hb
  obtain ⟨Y,hy,g,_⟩ := id h
  have dom : (fun i => Sieve.leOrd i α.toZFSet) = Sieve.inside (α+1).toZFSet := by
    funext i
    rw [Ordinal.toZFSet_add_one]
    exact propext mem_insert_iff.symm
  rw [dom]
  refine ⟨H,((maps_iff (M := Sieve.inside W)).mpr ⟨hh,g⟩).1,?_⟩
  have eq (β : Ord) (l : β ≤ α) : pair β.toZFSet (stage X F β) ∈ H := by
    have k := Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ_iff.mpr l)
    obtain ⟨y,a,e⟩ := h.entry m k
    obtain ⟨b,v⟩ := stage_value m hx hf (m.trans _ hb k)
    exact ((h.value m (isOrdinal_toZFSet _) hb hh e).unique m (isOrdinal_toZFSet _) a b v) ▸ e
  intro i t
  rw [at_iff]
  constructor
  · intro p
    obtain ⟨β,k,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (pair_mem_prod.mp (g.1 p)).1
    have l := Order.lt_succ_iff.mp k
    exact ⟨β,l,rfl,(isFunc_iff.mp g).2.1 p (eq β l)⟩
  · rintro ⟨β,l,rfl,rfl⟩
    exact eq β l


end
end SieveTransport
