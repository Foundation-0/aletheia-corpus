import Continuum.ReflectedTest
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
variable {e Z₀ : Z}
local notation "Θ" => β.toZFSet

/-- The two-set principle is needed only on internal cardinals
strictly above the first uncountable cardinal. -/
def OrdinalReflection (M : Z) (α : UniversalDet.Ord) :=
  ∀ β : UniversalDet.Ord, CardinalIn M β → α < β →
    ∀ A ∈ M, A ⊆ CountableIn M β.toZFSet → Meets M β.toZFSet A →
    ∀ B ∈ M, B ⊆ CountableIn M β.toZFSet → Meets M β.toZFSet B →
    ∃ D ∈ M, α.toZFSet ⊆ D ∧ D ⊆ β.toZFSet ∧ (∃ e ∈ M, Onto α.toZFSet D e) ∧
      Meets M D A ∧ Meets M D B

theorem range_sample (m : ModelsZF M) (k : I ∈ M) (x : X ∈ M) (h : e ∈ M)
    (f : Onto I X e) (d : D ∈ M) (b : D ⊆ I) :
    ∃ Y ∈ M, Y ⊆ X ∧ Lists M D Y ∧ ∀ j : Image M,
      RangeTest (j.map X) (j.map e) (imageSupport j.map D) (imageSupport j.map Y) := by
  let Y := X.sep fun v => ∃ i ∈ D, pair i v ∈ e
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1)) := by firstOrder
  have y : Y ∈ M := c.sep m x ![D,e] (by intro i; fin_cases i; exact d; exact h)
  refine ⟨Y,y,sep_subset,⟨_,h,isFunc_unique f.1,fun _ w => (mem_sep.mp w).2⟩,?_⟩
  intro j v _
  constructor
  · intro z
    obtain ⟨a,rfl⟩ := mem_range.mp z
    obtain ⟨i,q,g⟩ := (mem_sep.mp a.property).2
    exact ⟨_,mem_range.mpr ⟨⟨i,q⟩,rfl⟩,j.elem.entry m.trans j.trans h g⟩
  rintro ⟨i,q,g⟩
  obtain ⟨a,rfl⟩ := mem_range.mp q
  obtain ⟨u,p,_⟩ := f.1.2 _ (b a.property)
  have l : u ∈ Y := mem_sep.mpr ⟨(pair_mem_prod.mp (f.1.1 p)).2,a.val,a.property,p⟩
  exact mem_range.mpr ⟨⟨u,l⟩,isFunc_unique (lift m j k x h f.1)
    (j.elem.entry m.trans j.trans h p) g⟩

def Landing (v : Fin 5 → Z) (a : Z) :=
  ∃ x ∈ v 0, RangeTest (v 1) (v 2) a x ∧ x ∈ v 3 ∧ ∀ i ∈ a, i ∈ v 4 → i ∈ x

theorem landing_code : LocalCode Landing := by
  intro ι w a
  unfold Landing RangeTest
  firstOrder

theorem sample_sub (m : ModelsZF M) (j : Image M) (x : X ∈ M)
    (l : t ∈ j.map (CountableIn M X)) : t ⊆ j.map X := by
  have c : Expressible (fun _ (v : Fin 2 → Z) => ∀ a ∈ v 0, ∀ z ∈ a, z ∈ v 1) := by firstOrder
  have w : InModel M ![CountableIn M X,X] := by
    intro i; fin_cases i; exact countable_in m x; exact x
  exact fun _ b => (c.transfer j.elem m.trans j.trans _ w).mp
    (fun _ k _ l => (countable_parts k).2 l) _ l _ b

end
end CanonicalContinuum.Seeds
