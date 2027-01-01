import Continuum.SeedRegion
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

def score (s : OrdinaryTower M δ) (I f : Z) (k : s.Index) : UniversalDet.Ord := by
  classical
  let j := s.images k
  exact if h : ∃! z, pair (imageSupport j.map I) z ∈ j.map f then
    h.exists.choose.rank else 0

theorem lift (m : ModelsZF M) (j : Image M) (a : X ∈ M) (b : Y ∈ M) (f₁ : f ∈ M)
    (h : IsFunc X Y f) : IsFunc (j.map X) (j.map Y) (j.map f) := by
  have e : Expressible (fun _ (v : Fin 3 → Z) => IsFunc (v 0) (v 1) (v 2)) := by firstOrder
  exact (e.transfer j.elem m.trans j.trans ![X,Y,f] (by
    intro i; fin_cases i; exact a; exact b; exact f₁)).mp h

namespace Point
variable (p : Point M α δ s)
include p

theorem lifted (y : E ∈ M) (a : f ∈ F₀) (k : s.Index) :
    let j := s.images k
    IsFunc (j.map Λ) (j.map E) (j.map f) :=
  lift p.model.1 _ p.first.mem y (Long.lists_iff.mp a).1 (Long.lists_iff.mp a).2

theorem entry (y : E ∈ M) (a : f ∈ F₀) (k : s.Index) :
    let j := s.images k
    pair (imageSupport j.map Λ) (score s Λ f k).toZFSet ∈ j.map f := by
  let j := s.images k
  have fn := p.lifted y a k
  have h := fn.2 _ (p.seed k)
  have l := h.exists.choose_spec
  have o := (maps_ordinal j.elem p.model.1.trans j.trans y (isOrdinal_toZFSet η)).mem
    (pair_mem_prod.mp (fn.1 l)).2
  dsimp only [score]
  rw [dite_eq_left h,o.toZFSet_rank_eq]
  exact l

theorem bound (y : E ∈ M) (a : f ∈ F₀) (k : s.Index) :
    (score s Λ f k).toZFSet ∈ (s.images k).map E :=
  (pair_mem_prod.mp ((p.lifted y a k).1 (p.entry y a k))).2

theorem old (y : E ∈ M) (a : f ∈ F₀) (k : s.Index) :
    (score s Λ f k).toZFSet ∈ M :=
  old_ordinal s.base (s.target k
    ((s.images k).trans _ ((s.images k).elem.maps y) (p.bound y a k)))

theorem comparison (d : Bool) (y : E ∈ M) (a : f ∈ F₀) (b : g ∈ F₀) :
    pair f g ∈ table d F₀ E C₀ ↔ ∀ k, compares d (score s Λ f k) (score s Λ g k) := by
  let H := fun (v : Fin 3 → Z) (i : Z) =>
    ∃ r ∈ v 0, ∃ t ∈ v 0, pair i r ∈ v 1 ∧ pair i t ∈ v 2 ∧ rel d r t
  have e : LocalCode H := by
    intro ι u x
    cases d <;> simp only [H,rel,Bool.false_eq_true,↓reduceIte] <;> firstOrder
  have hv : InModel M ![E,f,g] := by
    intro i; fin_cases i
    · exact y
    · exact (Long.lists_iff.mp a).1
    exact (Long.lists_iff.mp b).1
  refine table_iff.trans ((and_iff_right ⟨a,b⟩).trans ((p.club_test e hv).trans ?_))
  refine forall_congr' fun k => ?_
  constructor
  · rintro ⟨r,_,t,_,l,w,h⟩
    obtain rfl := isFunc_unique (p.lifted y a k) l (p.entry y a k)
    obtain rfl := isFunc_unique (p.lifted y b k) w (p.entry y b k)
    exact (rel_ord _ _ _).mp h
  exact fun h => ⟨_,p.bound y a k,_,p.bound y b k,p.entry y a k,p.entry y b k,
    (rel_ord _ _ _).mpr h⟩

end Point
end
end CanonicalContinuum.Seeds
