import Comparison.Project
import Comparison.UnionGame

/-! Diagonal closure suffices for a multivalued regressive relation.
The only family used below is indexed by X and belongs to D. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing
variable {R : Z}

def fiber (I R x : Z) := I.sep fun s => pair s x ∈ R

theorem fiber_in (m : ModelsZF D) (hi : I ∈ D) (hr : R ∈ D) (hx : a ∈ D) :
    fiber I R a ∈ D := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    pair (v none) (v (some 1)) ∈ v (some 0)) := by firstOrder
  exact e.sep m hi ![R,a] (by intro i; fin_cases i; exact hr; exact hx)

def excludesRel (I R x A : Z) := ∀ s ∈ I, s ∈ A ↔ pair s x ∉ R

theorem excludes_iff (sub : A ⊆ I) : excludesRel I R a A ↔ A = I \ fiber I R a := by
  constructor
  · intro h
    ext s
    rw [mem_sdiff,fiber,mem_sep]
    exact ⟨fun e => ⟨sub e,fun k => (h _ (sub e)).mp e k.2⟩,
      fun e => (h _ e.1).mpr (fun k => e.2 ⟨e.1,k⟩)⟩
  · rintro rfl s hs
    simp [fiber,hs]

theorem FineMeasure.regressive (u : FineMeasure D X U) (m : ModelsZF D)
    (hx : X ∈ D) (hr : R ∈ D) (ha : A ∈ U)
    (hit : ∀ s ∈ A, ∃ x ∈ s, pair s x ∈ R) :
    ∃ x ∈ X, fiber (CountableIn D X) R x ∈ U := by
  let I := CountableIn D X
  have hi : I ∈ D := countable_in m hx
  have v := u.measure
  by_contra no
  let F := filterPairs (prod X U) (excludesRel I R)
  have code : Definable (α := Fin 2) (fun _ v => excludesRel (v 0) (v 1)) := by
    intro β g a b; unfold excludesRel; firstOrder
  have w : InModel D ![I,R] := by intro i; fin_cases i; exact hi; exact hr
  have hf : F ∈ D := internal_pairs m (m.product hx v.internal) (@code) w
  have funF : IsFunc X U F := by
    refine ⟨by unfold F filterPairs; exact sep_subset,?_⟩
    intro x x'
    have good : fiber I R x ∈ powers D I :=
      mem_powers.mpr ⟨fiber_in m hi hr (m.trans _ hx x'),sep_subset⟩
    have k := (v.decides _ good).resolve_left (fun a => no ⟨x,x',a⟩)
    refine ⟨_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨x',k⟩,
      (excludes_iff (v.parts k).2).mpr rfl⟩,?_⟩
    intro y hy
    unfold F at hy
    obtain ⟨a,b⟩ := pair_filterPairs.mp hy
    exact (excludes_iff (v.parts (pair_mem_prod.mp a).2).2).mp b
  obtain ⟨s,_,a,b⟩ := v.somewhere ha (u.normal F hf funF)
  obtain ⟨x,e,k⟩ := hit s a
  obtain ⟨B,_,r,t⟩ := (mem_sep.mp b).2 x e
  unfold F at r
  exact ((pair_filterPairs.mp r).2 s ((v.parts ha).2 a)).mp t k

theorem prepare_cones (m : ModelsZF D) (hx : X ∈ D) :
    Prepare D (fun _ H => ∀ x ∈ X, x ∈ H → cone D X x ∈ H) := by
  have p : Definable (α := Fin 0) (fun _ _ a s => a ∈ s) := by intro β g x y; firstOrder
  exact Prepare.sets m hx (countable_in m hx) (@p) (v := Fin.elim0) (fun i => Fin.elim0 i)

end
end UniversalDet.TA
