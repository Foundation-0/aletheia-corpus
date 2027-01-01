import Cutoffs.Normal
import Cutoffs.Average
import Intrinsic.Two

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

local notation "C" => CountableIn

def Compares (D X Y : Z) :=
  Boundary.Square D (C D X) (C D Y) (quasi D X) (quasi D Y)

def Excluded (D : Z) (β τ : Ord) :=
  ¬ Compares D β.toZFSet τ.toZFSet ∧
    ¬ Disintegrates D (C D β.toZFSet) (C D τ.toZFSet)
       (quasi D β.toZFSet) (quasi D τ.toZFSet) (fun s => s ∩ β.toZFSet)

theorem upper (m : ModelsZF D) (n : Next D β ν)
    (ct : CardinalIn D τ) (lt : β < τ) : ν ≤ τ := by
  by_contra! bad
  exact (n.small τ bad).contra m ct lt

theorem exclude (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hb : β.toZFSet ∈ D) (n : Next D β ν)
    (no : ¬ Intrinsic.R D (C D β.toZFSet) (quasi D β.toZFSet) ν.toZFSet)
    (ct : CardinalIn D τ) (lt : β < τ) : Excluded D β τ := by
  have u := quasi_ultra m dc ta hb
  have v := quasi_ultra m dc ta ct.1
  have bad : ¬ Compares D β.toZFSet τ.toZFSet := fun q =>
    no (((Intrinsic.twohit m dc ta hb ct.1).mp q).1.subset m u.measure n.mem
      (sub (upper m n ct lt)))
  exact ⟨bad,fun h => bad ((square_disintegrates m hb ct.1 (sub lt.le) u v).mpr h)⟩

theorem measurable (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (h : Measurable D β) (ct : CardinalIn D τ) (lt : β < τ) : Excluded D β τ := by
  obtain ⟨big,c,U,u,np,full⟩ := (measurable_iff m).mp h
  obtain ⟨F,_,_,_,_,l,w⟩ := normalization m dc (isOrdinal_toZFSet _) u np full
  obtain ⟨ν,n⟩ := next_exists m c.1
  exact exclude m dc ta c.1 n (average_obstruction m dc ta c big.le n l.toIsMeasure w) ct lt

theorem normal_measurable (m : ModelsZF D) (c : CardinalIn D β) (big : Ordinal.omega0 < β)
    (u : OrdNormal D β.toZFSet U) : Measurable D β :=
  (measurable_iff m).mpr ⟨big,c,U,u.toIsMeasure,fun _ => u.nonprincipal,
    u.complete_below m (isOrdinal_toZFSet _)⟩

theorem normal_excluded (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (c : CardinalIn D β) (big : Ordinal.omega0 < β) (u : OrdNormal D β.toZFSet U)
    (ct : CardinalIn D τ) (lt : β < τ) : Excluded D β τ :=
  measurable m dc ta (normal_measurable m c big u) ct lt

end
end UniversalDet.Cutoffs
