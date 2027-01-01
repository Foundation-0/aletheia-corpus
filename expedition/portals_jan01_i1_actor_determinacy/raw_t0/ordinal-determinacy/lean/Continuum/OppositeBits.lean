import Continuum.IsolationTable
namespace CanonicalContinuum.Binary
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
local notation "𝟚" => natZ 2
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)


def Opposite (M a b : Z) := ∃ x ∈ M, ∃ y ∈ 𝟚, ∃ z ∈ 𝟚, a = pair x y ∧ b = pair x z ∧ z ≠ y
def against (M I J p : Z) := (Graph I J).sep fun b => ∃ a ∈ p, Opposite M a b

theorem opposite_code (k a b : ι) :
    Expressible (fun M v => ∃ x ∈ M, ∃ y ∈ v k, ∃ z ∈ v k,
      v a = pair x y ∧ v b = pair x z ∧ z ≠ y) := by firstOrder

theorem two (a : x ∈ 𝟚) (b : y ∈ 𝟚) (c : z ∈ 𝟚) (e : y ≠ x) (d : z ≠ x) : y = z := by
  obtain ⟨u,l,rfl⟩ := index_lt a
  obtain ⟨v,k,rfl⟩ := index_lt b
  obtain ⟨w,h,rfl⟩ := index_lt c
  have j : v ≠ u := fun r => e (congrArg natZ r)
  have s : w ≠ u := fun r => d (congrArg natZ r)
  exact congrArg natZ (by omega)

theorem unique (h : Opposite M a b) (k : Opposite M a c) : b = c := by
  obtain ⟨x,_,y,d,z,l,rfl,rfl,u⟩ := h
  obtain ⟨v,_,r,_,t,a,e,rfl,w⟩ := k
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact congrArg (pair x) (two d l a u w)

theorem avoids (h : UniqueValues p) (a : x ∈ against M I J p) : x ∉ p := by
  obtain ⟨_,_,c,_,_,_,_,_,_,rfl,rfl,u⟩ := mem_sep.mp a
  exact fun k => u (h k c)

include w

theorem small_against (u : p ∈ P₀) :
    against M Γ E₀ p ∈ M ∧ SmallDomain M γ (against M Γ E₀ p : Set Z) := by
  have m := w.model
  have a := (member.mp u).1
  have z := natZ_mem m 2
  have y := m.product (m.product w.row w.height) z
  have e : Expressible (fun M (v : Option (Fin 2) → Z) =>
      ∃ a ∈ v (some 0), ∃ x ∈ M, ∃ b ∈ v (some 1), ∃ c ∈ v (some 1),
        a = pair x b ∧ v none = pair x c ∧ c ≠ b) := by firstOrder
  refine ⟨e.sep m y ![p,𝟚] (by intro i; fin_cases i; exact a; exact z),?_⟩
  let R := filterPairs (prod p (Graph Γ E₀)) (Opposite M)
  have r : R ∈ M := Long.filter_in m (m.product a y)
    (opposite_code (some (some (some (0 : Fin 1)))) (some none) none)
    (i := ![𝟚]) (by intro i; fin_cases i; exact z) (fun _ _ _ => Iff.rfl)
  apply partial_image_small m w.row a y r (fun {_ _ _} c d =>
    unique (pair_filterPairs.mp c).2 (pair_filterPairs.mp d).2) (member.mp u).2.2.2
  intro x t
  obtain ⟨l,b,e,k⟩ := mem_sep.mp t
  exact ⟨l,b,e,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨e,l⟩,k⟩⟩

theorem union_small (h : p ∈ P₀) (k : q ∈ P₀) :
    SmallDomain M γ ((p ∪ q : Z) : Set Z) := by
  let r : Iteration.Row {s | SmallDomain M γ s} := ⟨M,w.model,γ,
    Ordinal.omega0_pos.trans w.infinite,w.row,short_choice w.model w.row w.dc,
    w.regular,w.rectangles,fun _ => Iff.rfl⟩
  have a : (2 : UniversalDet.Ord) < γ := by
    have l := Ordinal.natCast_lt_omega0 (2 : ℕ)
    rw [Nat.cast_ofNat] at l
    exact l.trans w.infinite
  exact r.two_domains (X := p) (Y := q) a (member.mp h).1 (member.mp k).1
    (member.mp h).2.2.2 (member.mp k).2.2.2 (fun _ i => mem_union.mp i)

end
end CanonicalContinuum.Binary
