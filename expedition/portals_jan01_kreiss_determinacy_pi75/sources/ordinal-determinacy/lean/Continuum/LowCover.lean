import Continuum.LowEntry
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)


variable (gen : Forcing.Generic M (conditions M γ.toZFSet ε.toZFSet) (reverse (conditions M γ.toZFSet ε.toZFSet)) G)
include w gen

theorem hit (h : b ∈ E₀) (r : b ∉ Γ) (s : a ∈ b) :
    ∃ i ∈ Γ, pair (pair b i) a ∈ ⋃₀ G := by
  let D := (P₀).sep fun p => ∃ i ∈ Γ, ∃ u ∈ M, u = pair b i ∧ pair u a ∈ p
  have e : Expressible (fun M (v : Option (Fin 3) → Z) =>
      ∃ i ∈ v (some 0), ∃ u ∈ M, u = pair (v (some 1)) i ∧ pair u (v (some 2)) ∈ v none) := by
    firstOrder
  have m := w.model
  have u := m.trans _ w.height h
  have c : D ∈ M := e.sep m (base w).order.conditions ![Γ,b,a] (by
    intro i; fin_cases i; exact w.row; exact u; exact m.trans _ u s)
  have l : ∀ p ∈ G, ∃ q ∈ D, relates R₀ q p := by
    intro p k
    obtain ⟨q,g,d,i,j,t⟩ := add w (gen.cond p k) h r s
    exact ⟨q,mem_sep.mpr ⟨g,i,j,_,m.ordered u (m.trans _ w.row j),rfl,t⟩,d⟩
  obtain ⟨p,k,z⟩ := (base w).meet gen c l
  obtain ⟨_,i,h,_,_,rfl,t⟩ := mem_sep.mp z
  exact ⟨i,h,mem_sUnion_of_mem t k⟩

omit w in
theorem unique : UniqueValues (⋃₀ G) := by
  intro x y z hy hz
  obtain ⟨p,hp,h⟩ := mem_sUnion.mp hy
  obtain ⟨q,hq,k⟩ := mem_sUnion.mp hz
  obtain ⟨s,hs,l,t⟩ := gen.directed p hp q hq
  exact (member.mp (gen.cond s hs)).2.2.1 ((reverse_mem.mp l).2.2 h) ((reverse_mem.mp t).2.2 k)

theorem covers (l : β < ε) : Lists V₁ Γ β.toZFSet := by
  have m := (base w).zf gen
  have k := (base w).ground gen
  have a := k w.row
  have b := k (low w.model w.height l)
  rcases lt_or_ge β γ with s|s
  · exact (Lists.idle m a).adjust (fun _ h => h) (Limit.Packing.sub s.le)
  have u := m.union _ ((base w).generic_mem gen)
  let H := filterPairs (prod Γ β.toZFSet) (fun i z => pair (pair β.toZFSet i) z ∈ ⋃₀ G)
  have v : H ∈ V₁ := Long.filter_in m (m.product a b)
    (Limit.pair_link (some (some (some 0))) (some none) none (some (some (some 1))))
    (i := ![β.toZFSet,⋃₀ G]) (by intro j; fin_cases j; exact b; exact u) (fun _ _ _ => Iff.rfl)
  refine ⟨H,v,fun _ _ _ x y =>
    unique gen (pair_filterPairs.mp x).2 (pair_filterPairs.mp y).2,?_⟩
  intro z j
  obtain ⟨i,h,t⟩ := hit w gen (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
    (fun e => s.not_gt (Ordinal.toZFSet_mem_toZFSet_iff.mp e)) j
  exact ⟨i,h,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,j⟩,t⟩⟩

end
end CanonicalContinuum.Low
