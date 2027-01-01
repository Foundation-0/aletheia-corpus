import Goldberg.HartReflection
import CutRanks.Reflection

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

open Companion Stronger.Cone Boundary.ChoiceGame Literature.Propagation
variable {r₀ : Seat} {σ : Strat}

variable {f g : Z → Z}
variable {E : Z}

theorem first_initial (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K) :
    Initial D (firstSup D K) := by
  have m := lr.1.1
  have o := firstSup_ord m (Sample.dependent w lr) ad t
  have u := omega_before w lr ad t
  refine ⟨u,?_⟩
  intro i j e
  have n : i.Nonempty := by
    obtain ⟨_,_,p,_⟩ := e
    exact ⟨_,p _ u⟩
  obtain ⟨_,_,h⟩ := hart_exists m (m.trans _ (firstSup_old m t.1) j)
  exact h.2.1 (e.down (o.subset_of_mem (bounded_hart w lr ad t j n h)))

theorem first_total (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K) :
    ComparisonStep.Total D (firstSup D K) := by
  obtain ⟨_,b,_,o,f,v,s⟩ := first_presentation w lr ad t
  exact CommonBase.total w lr ad t (firstSup_below lr.1.1 (Sample.dependent w lr) ad t)
    (first_initial w lr ad t) (first_segment w lr ad t).1 b o f v s

theorem first_comparison (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K) :
    (∀ U V, IsMeasure D (firstSup D K) U → IsMeasure D (firstSup D K) V →
      ProductTest D (firstSup D K) (firstSup D K) U V) ∧ TA.Square.UAAt D (firstSup D K) :=
  ComparisonStep.of_total lr.1.1 (Sample.dependent w lr) (firstSup_old lr.1.1 t.1)
    (firstSup_ord lr.1.1 (Sample.dependent w lr) ad t) (first_initial w lr ad t)
      (first_total w lr ad t)

theorem first_support (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K)
    (u : IsMeasure D I U) (v : IsMeasure D J V)
    (a : ∃ X ∈ U, Emb D X (firstSup D K)) (b : ∃ Y ∈ V, Emb D Y (firstSup D K)) :
    ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V :=
  CommonBase.lift lr.1.1 (firstSup_old lr.1.1 t.1) (first_comparison w lr ad t).1 u v a b

theorem through_first (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K)
    (a : I ⊆ firstSup D K) (b : J ⊆ firstSup D K) (u : IsMeasure D I U) (v : IsMeasure D J V) :
    ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V := by
  have m := lr.1.1
  exact first_support w lr ad t u v
    ⟨_,u.unit,emb_of_fn m (dom u) (q := fun x => x) (by model)
      (fun _ h => a h) fun _ _ _ _ e => e⟩
    ⟨_,v.unit,emb_of_fn m (dom v) (q := fun x => x) (by model)
      (fun _ h => b h) fun _ _ _ _ e => e⟩

end
end VerificationMaster.Goldberg
