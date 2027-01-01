import Continuum.LowProduct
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

open UniversalDet.Successor UniversalDet.Search.Code.Small
local notation "BoxP" => prod P Q
local notation "BoxR" => pairOrder P R Q (prod P Q)
theorem same_product (x : P.Nonempty) (y : Q.Nonempty) (e : prod P Q = prod X Y) :
    P = X ∧ Q = Y := by
  obtain ⟨p,h⟩ := x
  obtain ⟨q,k⟩ := y
  have w (a b : Z) : a ∈ P ∧ b ∈ Q ↔ a ∈ X ∧ b ∈ Y := by
    rw [← pair_mem_prod,← pair_mem_prod,e]
  obtain ⟨i,j⟩ := (w _ _).mp ⟨h,k⟩
  exact ⟨ZFSet.ext fun _ => ⟨fun u => ((w _ _).mp ⟨u,k⟩).1,fun u => ((w _ _).mpr ⟨u,j⟩).1⟩,
    ZFSet.ext fun _ => ⟨fun u => ((w _ _).mp ⟨h,u⟩).2,fun u => ((w _ _).mpr ⟨i,u⟩).2⟩⟩

theorem extension_product (b : Base M P R) (q : Q ∈ M) (g : Forcing.Generic M P R G)
    (h : Forcing.Generic V₁ Q (reverse Q) H) :
    extension M (prod G H) = extension V₁ H := by
  have a := product_generic b q g h
  obtain ⟨u,v⟩ := same_product g.nonempty h.nonempty (Reflection.projections b q a)
  have r := Reflection.double_extension b q a
  rwa [← u,← v] at r

theorem project_bound {π : Z → Z}
    (m : ModelsZF M) (i : A₀ ∈ M) (a : X ∈ M) (b : P ∈ M)
    (u : graphOn X π ∈ M) (c : ∀ x ∈ X, π x ∈ P)
    (k : ∀ x ∈ X, ∀ y ∈ X, relates S x y → relates R (π x) (π y))
    (l : Lists M A₀ X)
    (d : ∀ x ∈ X, ∀ y ∈ X, ∃ z ∈ X, relates S z x ∧ relates S z y)
    (r : Directed.Bounded M P R α) :
    ∃ p ∈ P, ∀ x ∈ X, relates R p (π x) := by
  let Y := P.sep fun y => ∃ x ∈ X, pair x y ∈ graphOn X π
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ x ∈ v (some 0), pair x (v none) ∈ v (some 1)) := by firstOrder
  have j : Y ∈ M := e.sep m b ![X,graphOn X π] (by intro i; fin_cases i; exact a; exact u)
  have z (x) (v : x ∈ X) : π x ∈ Y :=
    mem_sep.mpr ⟨c _ v,_,v,pair_graphOn.mpr ⟨v,rfl⟩⟩
  have f : Lists M X Y := by
    refine ⟨_,u,fun _ _ _ w t =>
      (pair_graphOn.mp w).2.trans (pair_graphOn.mp t).2.symm,?_⟩
    intro y v
    exact (mem_sep.mp v).2
  have s : ∀ p ∈ Y, ∀ q ∈ Y, ∃ t ∈ Y, relates R t p ∧ relates R t q := by
    intro p h q g
    obtain ⟨_,x,hx,o⟩ := mem_sep.mp h
    obtain ⟨_,y,hy,n⟩ := mem_sep.mp g
    obtain ⟨v,w,t,h⟩ := d _ hx _ hy
    rw [(pair_graphOn.mp o).2,(pair_graphOn.mp n).2]
    exact ⟨_,z _ w,k _ w _ hx t,k _ w _ hy h⟩
  obtain ⟨p,h,g⟩ := r _ j sep_subset (l.chain f m i a j) s
  exact ⟨_,h,fun _ v => g _ (z _ v)⟩

end
end CanonicalContinuum.Low
