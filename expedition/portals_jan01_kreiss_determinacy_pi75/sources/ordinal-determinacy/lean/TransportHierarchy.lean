import SieveInventory
import TransportConstruct

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


open Foundations Foundations.Construct
variable {α β γ : Ord} {d : Z}

theorem old_le (m : ModelsZF W) (ha : α.toZFSet ∈ W) (l : β ≤ α) : β.toZFSet ∈ W := by
  rcases l.eq_or_lt with rfl|t
  · exact ha
  · exact m.trans _ ha (Ordinal.toZFSet_mem_toZFSet_iff.mpr t)

theorem constructible_iff (m : ModelsZF W) (hd : d ∈ W) :
    Sieve.constructible (Sieve.inside W) (Berkeley.sets W d)
      (Sieve.inside (Berkeley.filter W d)) x ↔
    ∃ α : Ord, α.toZFSet ∈ W ∧ x ∈ Berkeley.level W d α := by
  have b := Berkeley.base_in m (Berkeley.sets_in m hd)
  have f := Berkeley.filter_in m hd
  have t := Berkeley.base_trans W d
  have succ (β : Ord) (hβ : β.toZFSet ∈ W) (z : Z) :
      z ∈ Berkeley.level W d (β+1) ↔ Sieve.definableSub (Sieve.inside W)
        (Sieve.inside (Berkeley.filter W d)) (Berkeley.level W d β) z := by
    rw [Berkeley.level,step t,mem_next,defSub_iff m (Berkeley.level_in m hd hβ) f]
    rfl
  constructor
  · rintro ⟨_,a,H,Y,ha,g,e,u,k⟩
    obtain ⟨aW,o⟩ := ord_iff.mp ha
    obtain ⟨α,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp o
    have eq (β : Ord) (l : β ≤ α) (X : Z) (p : Sieve.atGraph H β.toZFSet X) :
        X = Berkeley.level W d β := by
      induction β using Ordinal.limitRecOn generalizing X with
      | zero =>
        rw [Berkeley.level,initial]
        exact (seed_iff m hd).mp ((k _ _ p).1 (empty_iff.mpr Ordinal.toZFSet_zero))
      | add_one β ih =>
        have r := (lt_add_one β).le.trans l
        obtain ⟨Z,h,_⟩ := g.2.2 _ (le_iff.mpr r)
        obtain rfl := ih r Z h
        have a := (k _ _ p).2.1 _ _ (succ_iff.mpr (Ordinal.toZFSet_add_one β)) h
        exact ZFSet.ext fun z => (a z).trans (succ β (old_le m aW r) z).symm
      | limit β lim ih =>
        have a := (k _ _ p).2.2 (lim_iff.mpr lim)
        ext z
        rw [a,Berkeley.level,Construct.limit lim]
        constructor
        · rintro ⟨i,Z,q,h,v⟩
          obtain ⟨γ,y,rfl⟩ := Ordinal.mem_toZFSet_iff.mp q
          rw [ih γ y (y.le.trans l) Z h] at v
          exact ⟨γ,y,v⟩
        · rintro ⟨γ,y,v⟩
          obtain ⟨Z,h,_⟩ := g.2.2 _ (le_iff.mpr (y.le.trans l))
          exact ⟨_,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr y,h,
            (ih γ y (y.le.trans l) Z h).symm ▸ v⟩
    exact ⟨α,aW,eq α le_rfl Y e ▸ u⟩
  · rintro ⟨α,ha,u⟩
    obtain ⟨H,g,e⟩ := history m b f ha
    refine ⟨m.trans _ (Berkeley.level_in m hd ha) u,_,H,_,ord_iff.mpr ⟨ha,isOrdinal_toZFSet _⟩,
      g,(e _ _).mpr ⟨α,le_rfl,rfl,rfl⟩,u,?_⟩
    intro i X p
    obtain ⟨β,l,rfl,rfl⟩ := (e _ _).mp p
    refine ⟨?_,?_,?_⟩
    · intro z
      have q : β = 0 := Ordinal.toZFSet_injective ((empty_iff.mp z).trans Ordinal.toZFSet_zero.symm)
      rw [q,initial]
      exact (seed_iff m hd).mpr rfl
    · intro j Y z h
      obtain ⟨γ,r,rfl,rfl⟩ := (e _ _).mp h
      have q : β = γ+1 := Ordinal.toZFSet_injective
        ((succ_iff.mp z).trans (Ordinal.toZFSet_add_one γ).symm)
      rw [q]
      exact succ γ (old_le m ha r)
    · intro z y
      rw [Construct.limit (lim_iff.mp z)]
      constructor
      · rintro ⟨γ,r,v⟩
        exact ⟨_,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr r,
          (e _ _).mpr ⟨γ,r.le.trans l,rfl,rfl⟩,v⟩
      · rintro ⟨j,Y,t,h,v⟩
        obtain ⟨γ,_,rfl,rfl⟩ := (e _ _).mp h
        exact ⟨γ,Ordinal.toZFSet_mem_toZFSet_iff.mp t,v⟩


end
end SieveTransport
