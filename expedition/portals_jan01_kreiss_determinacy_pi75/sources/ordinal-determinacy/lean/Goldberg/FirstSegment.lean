import Goldberg.SignedTree

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

open Literature.Game Literature.CodesAD
variable {v₆ : Fin 6 → Z} {p₆ : Form (Option (Fin 6))} {E₀ : Z → Prop}

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}

open SuslinSelect
variable {ψ : Form (Fin 2)} {ε : Bool}

theorem Origin.ranked_scores (o : Origin φ M (Cantor D) z T I H) (a : M ∈ D)
    (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    RankedCover D I (scores D M z T I H) :=
  ⟨o.cover_scores lr.1.1 a,crossed lr.1.1 ⟨o.signed_scores a w lr ad true,
    o.signed_scores a w lr ad false⟩⟩

theorem first_ranked (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K) :
    RankedBelow D (firstSup D K) := by
  have m := lr.1.1
  have dc := Sample.dependent w lr
  intro j h b
  obtain ⟨_,_,_,a,_,_,_,o,i⟩ := (firstSup_mem m dc ad t).mp h
  exact truncate_rank m (m.trans _ (firstSup_old m t.1) h) (o.ord.mem i) b o.ord
    (o.ord.subset_of_mem i) (o.ranked_scores a w lr ad)

theorem first_bounded (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K)
    (l : LimitBase D L) : firstSup D K ⊆ L := by
  have h := firstSup_ord lr.1.1 (Sample.dependent w lr) ad t
  exact (l.2.1.notMem_iff_subset h).mp (fun u => l.2.2.2.2
    (first_ranked w lr ad t _ u ⟨_,l.2.2.1⟩))

theorem first_segment (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K) :
    (∀ i ∈ firstSup D K, Pullback.CutTree.Available D i) ∧
    (∀ i ∈ firstSup D K, TA.Square.UAAt D i) ∧
    (∀ i ∈ firstSup D K, ∀ j ∈ firstSup D K, ∀ U V,
      IsMeasure D i U → IsMeasure D j V →
      ProductTest D i j U V ∧ Square D i j U V ∧ Boundary.Internal D i j U V) ∧
    (OrdinalUA D ↔ ∀ X ∈ K, firstSup D K ⊆ X → Propagation.Initial D X → TA.Square.UAAt D X) := by
  obtain ⟨_,_,l,a,b,c,_⟩ := residual w lr ad
  have s := first_bounded w lr ad t l
  have u := fun i h => b i (s h)
  exact ⟨fun i h => a i (s h),u,fun i h j k => c i (s h) j (s k),
    remaining w lr ad t (firstSup_ord lr.1.1 (Sample.dependent w lr) ad t) u⟩

end
end VerificationMaster.Goldberg
