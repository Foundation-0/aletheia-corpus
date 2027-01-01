import SieveInventory
import TransportMeasurable

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}

open Forcing Cutoffs Limit.Packing
variable {α β γ δ ν κ τ : Ord}
local notation "C" => CountableIn

theorem next_iff (m : ModelsZF W) (h : α.toZFSet ∈ W) :
    Sieve.successorCard (Sieve.inside W) α.toZFSet β.toZFSet ↔ Next W α β := by
  constructor
  · rintro ⟨c,l,least⟩
    obtain ⟨ν,a⟩ := next_exists m h
    have le := le_iff.mp (least _ (card (a.initial m h))
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr (a.above m h)))
    have e := le_antisymm le (upper m a ((card_iff m).mp c)
      (Ordinal.toZFSet_mem_toZFSet_iff.mp l))
    exact e.symm ▸ a
  · intro a
    refine ⟨card (a.initial m h),Ordinal.toZFSet_mem_toZFSet_iff.mpr (a.above m h),?_⟩
    intro t c l
    obtain ⟨ν,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp (ord_iff.mp c.1).2
    exact le_iff.mpr (upper m a ((card_iff m).mp c) (Ordinal.toZFSet_mem_toZFSet_iff.mp l))

theorem finite_iff (m : ModelsZF W) {n : ℕ} :
    Sieve.thetaPlus (Sieve.inside W) n X ↔
      ∃ δ β : Ord, X = β.toZFSet ∧ Theta W δ.toZFSet ∧ FiniteNext W δ n β := by
  induction n generalizing X with
  | zero =>
    rw [Sieve.thetaPlus,theta_iff m]
    constructor
    · intro h
      obtain ⟨β,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp h.2.1
      exact ⟨β,β,rfl,h,rfl⟩
    · rintro ⟨δ,β,rfl,h,k⟩
      rw [FiniteNext] at k
      exact k.symm ▸ h
  | succ n ih =>
    rw [Sieve.thetaPlus]
    constructor
    · rintro ⟨t,h,k⟩
      obtain ⟨δ,α,rfl,b,l⟩ := ih.mp h
      obtain ⟨β,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp (ord_iff.mp k.1.1).2
      exact ⟨δ,β,rfl,b,α,l,(next_iff m (l.mem b.1)).mp k⟩
    · rintro ⟨δ,β,rfl,b,α,l,k⟩
      exact ⟨_,ih.mpr ⟨_,_,rfl,b,l⟩,(next_iff m (l.mem b.1)).mpr k⟩

theorem bare (W : Z) : Sieve.Bare (Sieve.inside W) := by
  intro z d a b h
  have m := zf_iff.mp z
  have dc := (dc_iff m).mp d
  have ta := (ta_iff m).mp a
  have r := results m dc ta
  have goal (β : Ord) (c : CardinalIn W β) (big : Ordinal.omega0 < β)
      (no : ∀ {τ}, CardinalIn W τ → β < τ → Excluded W β τ) :
      Sieve.uncountable (Sieve.inside W) β.toZFSet ∧
      ∀ t, Sieve.cardinal (Sieve.inside W) t → β.toZFSet ∈ t →
        Sieve.failure (Sieve.inside W) β.toZFSet t := by
    refine ⟨unct m c big,?_⟩
    intro t k l
    obtain ⟨τ,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp (ord_iff.mp k.1).2
    have lt := Ordinal.toZFSet_mem_toZFSet_iff.mp l
    exact failure m dc ta c.1 k.1.1 lt (no ((card_iff m).mp k) lt)
  rcases h with h|⟨n,h⟩
  · obtain ⟨β,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp (ord_iff.mp h.1.1.1).2
    have t := (measurable_iff m).mp h
    exact goal β t.2.1 t.1 (fun c => r.measurable t c)
  · obtain ⟨δ,β,rfl,k,l⟩ := (finite_iff m).mp h
    obtain ⟨c,big,_⟩ := r.arithmetic (sequences_in m (two_mem m))
      (two_words m (two_mem m) (ordinal_two le_rfl)) (arrays m (two_mem m))
      (binary_cutoff m k) n l
    exact goal β c big (fun c => r.finiteTheta k n l c)


end
end SieveTransport
