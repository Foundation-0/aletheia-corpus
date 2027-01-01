import Continuum.ProjectSeed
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

def AtValue (X U F x r : Z) :=
  ∃ i ∈ U, Restricts X x i ∧ pair i r ∈ F

theorem at_value (m : ModelsZF M) (s : OrdinaryTower M δ)
    (a : D ∈ M) (k : s.Index) :
    let j := (s.images k).map
    AtValue (j X₀) (j U₀) (j h₀) (imageSupport j D) r ↔
      pair (imageSupport j (D ∩ X₀)) r ∈ j h₀ := by
  have d := cut_seed m (s.images k) q.f.inside a
  have sub : D ∩ X₀ ⊆ X₀ := fun _ h => (mem_inter.mp h).2
  constructor
  · rintro ⟨i,_,u,b⟩
    rwa [← u.unique d]
  exact fun b => ⟨_,sub_seed m s q.f.inside (m.intersection a q.f.inside) sub
    ((rank_mono sub).trans_lt q.f.small) k,d,b⟩

def Match (d : Bool) (v : Fin 7 → Z) (x : Z) :=
  ∃ i ∈ v 3, Restricts (v 3) x i ∧
    ∃ r ∈ v 4, ∃ u ∈ v 4, pair i r ∈ v 5 ∧ pair i u ∈ v 6 ∧ rel d r u ∧
      AtValue (v 0) (v 1) (v 2) x r

theorem match_code (d : Bool) : LocalCode (Match d) := by
  intro ι w a
  cases d <;> simp only [Match,Restricts,AtValue,rel,Bool.false_eq_true,↓reduceIte] <;> firstOrder

namespace Point
variable (p : Point M α δ s)
include p

theorem matched (d : Bool) (y : E ∈ M) (a : g ∈ F₀) (b : f ∈ F₀)
    (m : D ∈ M) (l : Λ ⊆ D) (k : s.Index) :
    let j := (s.images k).map
    Match d (j ∘ ![X₀,U₀,h₀,Λ,E,g,f]) (imageSupport j D) ↔
      compares d (score s Λ g k) (score s Λ f k) ∧
      pair (imageSupport j (D ∩ X₀)) (score s Λ g k).toZFSet ∈ j h₀ := by
  have z := restrict_seed p.model.1 (s.images k) p.first.mem m l
  constructor
  · rintro ⟨i,_,u,r,_,t,_,h,h',w,v⟩
    obtain rfl := u.unique z
    obtain rfl := isFunc_unique (p.lifted y a k) h (p.entry y a k)
    obtain rfl := isFunc_unique (p.lifted y b k) h' (p.entry y b k)
    exact ⟨(rel_ord _ _ _).mp w,(at_value (q := q) p.model.1 s m k).mp v⟩
  rintro ⟨w,v⟩
  exact ⟨_,p.seed k,z,_,p.bound y a k,_,p.bound y b k,p.entry y a k,p.entry y b k,
    (rel_ord _ _ _).mpr w,(at_value (q := q) p.model.1 s m k).mpr v⟩

end Point
end
end CanonicalContinuum.Seeds
