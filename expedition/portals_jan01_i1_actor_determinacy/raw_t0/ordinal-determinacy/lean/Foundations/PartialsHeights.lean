import Foundations.PartialsCut

/-! Sample both the height witnessing each partial generic and
the collapse order at each sampled ordinal. -/
namespace UniversalDet.Foundations.Partials
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}
open Fusion

abbrev body (M : Z) (κ : Ord) (g : Z) := conditions M κ (extension M g)
abbrev requests (M : Z) (κ : Ord) (g : Z) :=
  openSets (extension M g) (body M κ g) (reverse (body M κ g))

theorem levels (w : Founded M κ g) (hu : U ∈ extension M g) (s : rankIn M κ ⊆ U) :
    HoldsClub (extension M g) U (fun a => ∀ α < κ, α.toZFSet ∈ a → levy α ∈ a) := by
  have m := w.model.1
  have sk := w.card
  have v := w.forcing.zfc w.gen w.model.2
  have i := w.forcing.ground w.gen
  have hk := i sk.2.1.1
  let T : Rule3 (Fin 3) := fun W r x _ z =>
    x ∈ r 0 → sectionTest W (r 1) (r 2) x z
  have c : Described3 T := by
    intro β r x y z
    unfold T sectionTest Collapse.rows
    firstOrder
  have h : InModel (extension M g) ![κ.toZFSet,levy κ,omegaZ] := by
    intro j; fin_cases j; exact hk; exact levy_in v.1 hk; exact v.1.omega_mem
  have t := answer_club v hu c h (by
    intro x hx y _
    by_cases l : x ∈ κ.toZFSet
    · obtain ⟨α,u,rfl⟩ := Ordinal.mem_toZFSet_iff.mp l
      exact ⟨_,s (small_levy m sk u),fun _ => (section_iff v.1 hk u).mpr rfl⟩
    exact ⟨_,hx,fun a => (l a).elim⟩)
  apply t.mono
  intro a _ r α l x
  obtain ⟨A,hA,q⟩ := r _ x _ x
  exact (section_iff v.1 hk l).mp (q (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)) ▸ hA

theorem heights (w : Founded M κ g) (hu : U ∈ extension M g) (s : rankIn M κ ⊆ U) :
    HoldsClub (extension M g) U (fun a => ∀ H ∈ a, H ∈ body M κ g →
      ∃ α < κ, α.toZFSet ∈ a ∧ LevyGeneric M α H) := by
  have m := w.model.1
  have sk := w.card
  have v := w.forcing.zfc w.gen w.model.2
  have i := w.forcing.ground w.gen
  have hk := i sk.2.1.1
  let T : Rule3 (Fin 5) := fun W r x _ z => x ∈ r 0 →
    z ∈ r 1 ∧ ∃ A ∈ r 2, sectionTest W (r 3) (r 4) z A ∧ passes (r 2) A x
  have c : Described3 T := by
    intro β r x y z
    unfold T sectionTest Collapse.rows passes Dense
    firstOrder
  have h : InModel (extension M g) ![body M κ g,κ.toZFSet,rankIn M κ,levy κ,omegaZ] := by
    intro j; fin_cases j; exact (base w).order.conditions; exact hk
    exact i (m.rank_mem sk.2.1.1); exact levy_in v.1 hk; exact v.1.omega_mem
  have t := answer_club v hu c h (by
    intro x hx y _
    by_cases l : x ∈ body M κ g
    · obtain ⟨_,α,u,f⟩ := inside.mp l
      have a := small_levy m sk u
      have z := Ordinal.toZFSet_mem_toZFSet_iff.mpr u
      exact ⟨_,s (ordinal_in m sk z),fun _ =>
        ⟨z,_,a,(section_iff v.1 hk u).mpr rfl,(passes_iff a).mpr f⟩⟩
    exact ⟨_,hx,fun a => (l a).elim⟩)
  apply t.mono
  intro a _ r H x l
  obtain ⟨z,hz,q⟩ := r _ x _ x
  obtain ⟨p,A,hA,e,j⟩ := q l
  obtain ⟨α,u,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show z ∈ κ.toZFSet from p)
  obtain rfl := (section_iff v.1 hk u).mp e
  exact ⟨_,u,hz,(passes_iff hA).mp j⟩

end
end UniversalDet.Foundations.Partials
