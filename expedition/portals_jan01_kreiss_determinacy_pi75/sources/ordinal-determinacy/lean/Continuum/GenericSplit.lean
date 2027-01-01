import Continuum.UnusedRow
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


def Cell (M U i j z : Z) := ∃ t ∈ M, t = pair i j ∧ pair t z ∈ U

theorem cell_iff (m : ModelsZF M) (l : i ∈ M) (h : j ∈ M) :
    Cell M U i j z ↔ pair (pair i j) z ∈ U :=
  ⟨by rintro ⟨_,_,rfl,t⟩; exact t,fun t => ⟨_,m.ordered l h,rfl,t⟩⟩

def Diff (M I x y a b p : Z) := ∃ i ∈ I, Cell M p i x a ∧ Cell M p i y b

theorem diff_code (k x y a b p : ι) :
    Expressible (fun M v => Diff M (v k) (v x) (v y) (v a) (v b) (v p)) := by
  unfold Diff Cell; firstOrder

include w

theorem generic_split (g : Forcing.Generic M P₀ R₀ G) (l : x ∈ E₀) (r : y ∈ E₀) (n : x ≠ y) :
    ∃ i ∈ Γ, pair (pair i x) (natZ 0) ∈ ⋃₀ G ∧ pair (pair i y) (natZ 1) ∈ ⋃₀ G := by
  have m := w.model
  have a := m.trans _ w.height l
  have b := m.trans _ w.height r
  let u := fun i : Fin 5 => some i
  have d := diff_code (u 0) (u 1) (u 2) (u 3) (u 4) none
  have t : InModel M ![Γ,x,y,natZ 0,natZ 1] := by
    intro j; fin_cases j; exact w.row; exact a; exact b; exact natZ_mem m 0; exact natZ_mem m 1
  have z := (base w).order.conditions
  have i : (P₀).sep (Diff M Γ x y (natZ 0) (natZ 1)) ∈ M := d.sep m z _ t
  have f : ∀ p ∈ G, ∃ q ∈ (P₀).sep (Diff M Γ x y (natZ 0) (natZ 1)), relates R₀ q p := by
    intro p k
    have e := g.cond _ k
    obtain ⟨q,h,o,j,v,c,d⟩ := separate w e l r n
    have j' := m.trans _ w.row v
    exact ⟨_,mem_sep.mpr ⟨h,j,v,(cell_iff m j' a).mpr c,(cell_iff m j' b).mpr d⟩,
      reverse_mem.mpr ⟨h,e,o⟩⟩
  obtain ⟨p,h,e⟩ := (base w).meet g i f
  obtain ⟨j,k,s,t⟩ := (mem_sep.mp e).2
  have j' := m.trans _ w.row k
  exact ⟨j,k,mem_sUnion_of_mem ((cell_iff m j' a).mp s) h,mem_sUnion_of_mem ((cell_iff m j' b).mp t) h⟩

omit w in
theorem union_unique (g : Forcing.Generic M P₀ R₀ G) : UniqueValues (⋃₀ G) := by
  intro x y z hy hz
  obtain ⟨p,hp,h⟩ := mem_sUnion.mp hy
  obtain ⟨q,hq,k⟩ := mem_sUnion.mp hz
  obtain ⟨s,hs,l,t⟩ := g.directed p hp q hq
  exact (member.mp (g.cond s hs)).2.2.1 ((reverse_mem.mp l).2.2 h) ((reverse_mem.mp t).2.2 k)

end
end CanonicalContinuum.Binary
