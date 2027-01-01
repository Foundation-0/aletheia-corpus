import Continuum.TouchSeed
namespace CanonicalContinuum.Seeds
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
variable {s : OrdinaryTower M δ}
local notation "F₀" => Long.lists M Λ E
local notation "C₀" => trace M Λ
variable {q : Cross.Supported M δ} {e r : Z}
local notation "X₀" => q.f.support
local notation "U₀" => CountableIn M X₀
local notation "h₀" => q.f.graph

def Sign (d : Bool) (v : Fin 5 → Z) (x : Z) :=
  ∃ r ∈ v 3, AtValue (v 0) (v 1) (v 2) x r ∧ (if d then r ∈ v 4 else r ∉ v 4)

theorem sign_code (d : Bool) : LocalCode (Sign d) := by
  intro ι w a
  cases d <;> simp only [Sign,AtValue,Restricts,Bool.false_eq_true,↓reduceIte] <;> firstOrder

theorem image_sub (m : ModelsZF M) (j : Image M) (a : S ∈ M) (b : X ∈ M) (d : S ⊆ X) :
    j.map S ⊆ j.map X := by
  have c : Expressible (fun _ (v : Fin 2 → Z) => ∀ u ∈ v 0, u ∈ v 1) := by firstOrder
  have w : InModel M ![S,X] := by intro i; fin_cases i; exact a; exact b
  exact fun _ h => (c.transfer j.elem m.trans j.trans _ w).mp (fun _ z => d z) _ h

namespace Point
variable (p : Point M α δ s)
include p

theorem opposed (ref : Reflects M Λ) (y : E ∈ M) (t : S ∈ M)
    (h : Represents s X₀ h₀ r) (b : ∀ k, r ∈ (s.images k).map E)
    (k l : s.Index) (u : r ∈ (s.images k).map S) (w : r ∉ (s.images l).map S) :
    ∃ D ∈ M, (∃ e ∈ M, Onto Λ D e) ∧
      (∃ i, ∃ z ∈ (s.images i).map E,
        pair (imageSupport (s.images i).map (D ∩ X₀)) z ∈ (s.images i).map h₀ ∧ z ∈ (s.images i).map S) ∧
      ∃ i, ∃ z ∈ (s.images i).map E,
        pair (imageSupport (s.images i).map (D ∩ X₀)) z ∈ (s.images i).map h₀ ∧ z ∉ (s.images i).map S := by
  let X := X₀ ∪ Λ
  have x := p.model.1.un q.f.inside p.first.mem
  have be : Λ ⊆ X := fun _ z => mem_union.mpr (.inr z)
  have lt : X.rank < δ := by unfold X; rw [rank_union]; exact max_lt q.f.small p.height
  have eq : X ∩ X₀ = X₀ := ZFSet.ext fun _ =>
    ⟨fun z => (mem_inter.mp z).2,fun z => mem_inter.mpr ⟨mem_union.mpr (.inl z),z⟩⟩
  let v := ![X₀,U₀,h₀,E,S]
  have hv : InModel M v := by
    intro i; fin_cases i
    · exact q.f.inside
    · exact countable_in p.model.1 q.f.inside
    · exact q.vis
    · exact y
    exact t
  have a (i : s.Index) :
      let j := (s.images i).map
      AtValue (j X₀) (j U₀) (j h₀) (imageSupport j X) r := by
    apply (at_value (q := q) p.model.1 s x i).mpr
    change pair (imageSupport _ (X ∩ X₀)) _ ∈ _
    rw [eq]
    exact h i
  have l₁ : Occurs s (Sign true) v X := ⟨k,r,b k,a k,u⟩
  have l₂ : Occurs s (Sign false) v X := ⟨l,r,b l,a l,w⟩
  obtain ⟨D,d,_,_,en,⟨i,z,c,f,g⟩,j,z',c',f',g'⟩ :=
    p.reflect ref x be lt (sign_code true) hv l₁ (sign_code false) hv l₂
  exact ⟨D,d,en,⟨i,z,c,(at_value (q := q) p.model.1 s d i).mp f,g⟩,
    j,z',c',(at_value (q := q) p.model.1 s d j).mp f',g'⟩

end Point
end
end CanonicalContinuum.Seeds
