import Continuum.FirstScores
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
namespace Point
variable (p : Point M α δ s)
include p

theorem signs (d : Bool) (y : E ∈ M) (a : f ∈ F₀) (b : S ∈ M) :
    (∃ T ∈ C₀, ∀ i ∈ T, ∃ x ∈ E, pair i x ∈ f ∧ (if d then x ∈ S else x ∉ S)) ↔
    ∀ k, if d then (score s Λ f k).toZFSet ∈ (s.images k).map S
         else (score s Λ f k).toZFSet ∉ (s.images k).map S := by
  let H := fun (v : Fin 3 → Z) (i : Z) =>
    ∃ x ∈ v 0, pair i x ∈ v 1 ∧ (if d then x ∈ v 2 else x ∉ v 2)
  have e : LocalCode H := by
    intro ι u x
    cases d <;> simp only [H,Bool.false_eq_true,↓reduceIte] <;> firstOrder
  have hv : InModel M ![E,f,S] := by
    intro i; fin_cases i; exact y; exact (Long.lists_iff.mp a).1; exact b
  refine (p.club_test e hv).trans (forall_congr' fun k => ?_)
  constructor
  · rintro ⟨r,_,l,t⟩
    obtain rfl := isFunc_unique (p.lifted y a k) l (p.entry y a k)
    exact t
  exact fun h => ⟨_,p.bound y a k,p.entry y a k,h⟩

theorem hits (y : E ∈ M) (a : f ∈ F₀) (b : S ∈ M) :
    Hit E C₀ f S ↔ (∀ k, (score s Λ f k).toZFSet ∈ (s.images k).map S) ∨
      ∀ k, (score s Λ f k).toZFSet ∉ (s.images k).map S :=
  or_congr (p.signs true y a b) (p.signs false y a b)

theorem fixed_test (y : E ∈ M) (b : S ∈ M) (h : Fixed s S) :
    ∀ f ∈ F₀, Constant (score s Λ) f → Hit E C₀ f S := by
  intro f a k
  apply (p.hits y a b).mpr
  by_cases t : ∃ i, (score s Λ f i).toZFSet ∈ (s.images i).map S
  · obtain ⟨i,r⟩ := t
    left
    intro j
    rw [k j i,h j i]
    exact r
  exact .inr (not_exists.mp t)

end Point
end
end CanonicalContinuum.Seeds
