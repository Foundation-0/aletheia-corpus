import Continuum.Retiming
namespace CanonicalContinuum.Cone
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R X S K J H G F T W B D Y E U A C L V p q r i j k x y z a b : Z}
variable {f : Z → Z}

def shrink (M A U F D : Z) := (space M A).sep fun x => ∃ y ∈ D, Records A U F x y
def impose (A U F B E : Z) := B.sep fun y => ∃ x ∈ E, Records A U F x y

namespace Retime
variable (t : Retime M A L U f)
include t
local notation "ℱ" => graphOn A f
local notation "↓₀" => shrink M A U ℱ
local notation "↑₀" => impose A U ℱ B

theorem shrink_mem (d : D ∈ M) : ↓₀ D ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ y ∈ v (some 0), Records (v (some 1)) (v (some 2)) (v (some 3)) (v none) y) := by
    unfold Records
    firstOrder
  exact e.sep t.frame.model t.frame.matrices ![D,A,U,ℱ] (by
    intro l; fin_cases l; exact d; exact t.frame.cells; exact t.free; exact t.graph)

theorem impose_mem (b : B ∈ M) (h : E ∈ M) : ↑₀ E ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ x ∈ v (some 0), Records (v (some 1)) (v (some 2)) (v (some 3)) x (v none)) := by
    unfold Records
    firstOrder
  exact e.sep t.frame.model b ![E,A,U,ℱ] (by
    intro l; fin_cases l; exact h; exact t.frame.cells; exact t.free; exact t.graph)

theorem inverse_left (b : Split M A L U B) (h : E ⊆ space M A) : ↓₀ (↑₀ E) = E := by
  ext x
  constructor
  · intro i
    obtain ⟨u,_,y,a⟩ := mem_sep.mp i
    obtain ⟨_,z,v,w⟩ := mem_sep.mp y
    exact (t.ext_left u (h v) a w).symm ▸ v
  intro i
  obtain ⟨y,k,a⟩ := t.extend b (h i)
  exact mem_sep.mpr ⟨h i,_,mem_sep.mpr ⟨k,_,i,a⟩,a⟩

theorem inverse_right (b : Split M A L U B) (h : D ⊆ B) : ↑₀ (↓₀ D) = D := by
  ext y
  constructor
  · intro i
    obtain ⟨u,_,x,a⟩ := mem_sep.mp i
    obtain ⟨_,z,v,w⟩ := mem_sep.mp x
    exact (t.ext_right b u (h v) a w).symm ▸ v
  intro i
  obtain ⟨x,k,a⟩ := t.extract (b.matrices (h i))
  exact mem_sep.mpr ⟨h i,_,mem_sep.mpr ⟨k,_,i,a⟩,a⟩

theorem le (b : Split M A L U B) (h : E ⊆ space M A) (k' : D ⊆ space M A) : ↑₀ E ⊆ ↑₀ D ↔ E ⊆ D := by
  constructor
  · intro l x v
    obtain ⟨y,k,a⟩ := t.extend b (h v)
    obtain ⟨_,z,w,p⟩ := mem_sep.mp (l (mem_sep.mpr ⟨k,_,v,a⟩))
    exact (t.ext_left (h v) (k' w) a p).symm ▸ w
  intro l x v
  obtain ⟨u,z,w,p⟩ := mem_sep.mp v
  exact mem_sep.mpr ⟨u,_,l w,p⟩

end Retime
end
end CanonicalContinuum.Cone
