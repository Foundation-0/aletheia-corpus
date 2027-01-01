import Foundations.SeedOrderScore
import Foundations.PartialsCommon

/-! The forcing test for an order type is absolute between
countable models with the same poset and relation. -/
namespace UniversalDet.Foundations.SeedOrder
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}
open Blend
variable {β' ξ : Ord}
open Foundation
open OrderTest

theorem guard_iff (b : Base M P R) (d : Base V P R) (cnt : (M : Set Z).Countable)
    (cv : (V : Set Z).Countable) (s : M ⊆ V) (x : X ∈ M) (o : X.IsOrdinal) (l : a ∈ M) :
    Guard M P R p a X ↔ Guard V P R p a X := by
  constructor
  · intro u G g i
    have h := generic_restrict s g
    exact event_mono (b.zf h) (d.zf g) (b.generic_mem h) (d.generic_mem g)
      (fun _ k => k) (b.ground h x) (d.ground g (s x)) o (b.ground h l) (u _ h i)
  intro u
  by_contra f
  obtain ⟨q,j,k,t⟩ := stops_of_failure b cnt x l f
  obtain ⟨G,g,i⟩ := d.through cv j
  have h := generic_restrict s g
  exact t.sound b x l h i (event_mono (d.zf g) (b.zf h) (d.generic_mem g) (b.generic_mem h)
    (fun _ e => e) (d.ground g (s x)) (b.ground h x) o (d.ground g (s l))
    (u _ g (g.upward _ i _ (d.right k) k)))

theorem score_same (b : Base M P R) (d : Base V P R) (cnt : (M : Set Z).Countable)
    (cv : (V : Set Z).Countable) (s : M ⊆ V) (x : X ∈ M) (o : X.IsOrdinal) :
    score M P R X p = score V P R X p := by
  ext a
  rw [score,score,mem_sep,mem_sep]
  exact and_congr_right (fun i => guard_iff b d cnt cv s x o (b.model.trans _ x i))

def localScore (M K U Γ X p : Z) :=
  score M (conditions M U Γ) (endSteps K (conditions M U Γ)) X p

theorem local_same (m : ModelsZF M) (v : ModelsZF V) (cnt : (M : Set Z).Countable)
    (cv : (V : Set Z).Countable) (s : M ⊆ V) (h : OldPlays M V)
    (k : K ∈ M) (u : U ∈ M) (r : Γ ∈ M) (x : X ∈ M) (o : X.IsOrdinal) :
    localScore M K U Γ X p = localScore V K U Γ X p := by
  have j := conditions_mem m u r
  unfold localScore
  rw [conditions_same m s h u]
  exact score_same (step_base m k j) (step_base v (s k) (s j)) cnt cv s x o

open Search.Code.Collapse

theorem compare_worlds (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (b : Basis M U Γ) (x : X ∈ M) (o : X.IsOrdinal) :
    ∃ H, LevyGeneric M κ H ∧ over w U Γ = conditions (extension M H) U Γ ∧
      ∀ p, lowerScore w U Γ X p = localScore (extension M H) (rankIn M κ) U Γ X p := by
  obtain ⟨H,t,_,⟨_,_,_,F,e,_,_,f,rfl⟩,s,i,j,_⟩ :=
    Partials.common w.model cnt unb w.card w.gen
  have k := w.model.1.rank_mem w.card.2.1.1
  have v := w.forcing.zf w.gen
  have y := w.forcing.ground w.gen
  have d := levy_order w.model.1 w.card.2.1.1
  have r := d.ground t
  have a := e.ground f
  have m := e.zf f
  have l := extension_countable cnt g
  have n := extension_countable l F
  have u := b.levels.member
  have z := (countable_parts b.count).1
  refine ⟨_,t,(conditions_same v a i (y u)).symm.trans
    (conditions_same (d.zf t) s j (r u)),?_⟩
  intro p
  exact (local_same v m l n a i (y k) (y u) (y z) (y x) o).trans
    (local_same (d.zf t) m (extension_countable cnt H) n s j (r k) (r u) (r z) (r x) o).symm

end
end UniversalDet.Foundations.SeedOrder
