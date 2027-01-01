import Goldberg.Ancestry

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}

namespace Origin
variable (o : Origin φ M X z T I H)
include o

theorem stage_values (a : i ∈ I) :
    ∀ x ∈ ev H i, Named M (augmented X z T I H) x := by
  induction i using ZFSet.mem_wf.induction with
  | h i ih =>
    intro x t
    have k := o.trans _ (o.old a) t
    rcases (o.rule a).mp t with u|⟨j,h,d⟩
    · exact Support.Names.atom k (.inl (.inl u))
    have v := o.ord.mem_trans h a
    exact named_subset o.trans (o.stage_name v) k d (ih _ h v)

theorem augmented_names (s : X.IsTransitive) (a : x ∈ M) :
    Named M (augmented X z T I H) x := by
  have i : AllNames M (augmented X z T I H) I :=
    AllNames.make (Support.Names.atom o.time (.inr o.ord))
      (fun _ t => AllNames.inside (fun _ e => o.ordinal_name e) o.ord.isTransitive t)
  have b : AllNames M (augmented X z T I H) H := by
    apply AllNames.make (Support.Names.atom o.book (.inl (.inr (.inr (.inr (.inr (.inr rfl)))))))
    intro t j
    obtain ⟨u,e,rfl⟩ := mem_graphOn.mp (o.graph ▸ j)
    have v : (ev H u).IsTransitive := by rw [o.stages _ e]; exact Construct.trans s _
    have w := AllNames.make (o.stage_name e)
      (fun _ t => AllNames.inside (o.stage_values e) v t)
    exact AllNames.ordered o.trans
      (AllNames.inside (fun _ l => o.ordinal_name l) o.ord.isTransitive e) w (o.trans _ o.book j)
  obtain ⟨n,p|p⟩ := o.bare.depth o.trans o.time o.book a
  · exact i _ _ p
  exact b _ _ p

theorem name_hull (s : X.IsTransitive) :
    Hull (namable M (anchors X z T I H)) M :=
  named_hull o.trans o.seed (.inr (.inl rfl)) (fun _ a => o.augmented_names s a)
end Origin

end
end VerificationMaster.Goldberg
