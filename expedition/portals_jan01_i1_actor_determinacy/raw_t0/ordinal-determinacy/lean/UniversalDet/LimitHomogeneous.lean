import UniversalDet.LimitClosed
import UniversalDet.Homogeneous

/-!
# Homogeneity with a prescribed fixed prefix

The quantifier over automorphisms ranges over D, not the surrounding
countable universe. In particular fixing a chosen top is preserved.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Search.Code Forcing Iteration
variable {M N P R D L t : Z} {π : Z → Z}

theorem homogeneous_code : Expressible (fun _ (v : Fin 4 → Z) =>
    RelativeHomogeneous (v 0) (v 1) (v 2) (v 3)) := by
  unfold RelativeHomogeneous PrefixCompatible
  apply Expressible.boundedAll
  apply Expressible.boundedAll
  apply Expressible.impl
  · firstOrder
  apply Expressible.bounded
  apply Expressible.conj
  · apply perm_formula
  · firstOrder

theorem top_code : Expressible (fun _ (v : Fin 3 → Z) => Forcing.IsTop (v 0) (v 1) (v 2)) := by
  unfold Forcing.IsTop relates
  firstOrder

namespace Map
variable (e : Map M N π)
include e

theorem homogeneous (hd : D ∈ M) (hp : P ∈ M) (hr : R ∈ M) (hl : L ∈ M) :
    RelativeHomogeneous D P R L ↔ RelativeHomogeneous (π D) (π P) (π R) (π L) := by
  let v := ![D,P,R,L]
  have hv : InModel M v := by
    intro k
    fin_cases k
    · exact hd
    · exact hp
    · exact hr
    · exact hl
  exact homogeneous_code.transfer e.elem e.left e.right v hv

theorem top (hp : P ∈ M) (hr : R ∈ M) (ht : t ∈ M) :
    Forcing.IsTop P R t ↔ Forcing.IsTop (π P) (π R) (π t) := by
  let v := ![P,R,t]
  have hv : InModel M v := by
    intro k
    fin_cases k
    · exact hp
    · exact hr
    · exact ht
  exact top_code.transfer e.elem e.left e.right v hv

theorem singleton (ht : t ∈ M) (hs : ({t} : Z) ∈ M) : π {t} = {π t} := by
  have p : Expressible (fun _ (v : Fin 2 → Z) => ∀ y ∈ v 1, y = v 0) := by firstOrder
  let v := ![t,({t} : Z)]
  have hv : InModel M v := by
    intro k
    fin_cases k
    · exact ht
    · exact hs
  have u : ∀ y ∈ π {t}, y = π t :=
    (p.transfer e.elem e.left e.right v hv).mp (fun _ hy => mem_singleton.mp hy)
  ext y
  rw [mem_singleton]
  exact ⟨u _,fun h => h.symm ▸ (e.elem.mem ht hs).mp (mem_singleton.mpr rfl)⟩

theorem weak (hd : D ∈ M) (hp : P ∈ M) (hr : R ∈ M) (ht : t ∈ M)
    (m : ModelsZF D) (sub : P ⊆ D) (top : Forcing.IsTop (π P) (π R) (π t))
    (h : RelativeHomogeneous (π D) (π P) (π R) {π t}) :
    Forcing.IsTop P R t ∧ RelativeHomogeneous D P R {t} := by
  have t' := (e.top hp hr ht).mpr top
  have hs := e.left _ hd (m.sing (sub t'.1))
  refine ⟨t',(e.homogeneous hd hp hr hs).mpr ?_⟩
  rwa [e.singleton ht hs]

end Map
end
end UniversalDet.Limit
