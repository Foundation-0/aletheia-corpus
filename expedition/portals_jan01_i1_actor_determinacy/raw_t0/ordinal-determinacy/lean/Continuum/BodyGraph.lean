import Continuum.ConeIso
namespace CanonicalContinuum.Cone
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R X S K J H G F T W B D Y E U A C L V p q r i j k x y z a b : Z}
variable {f : Z → Z}
variable {P : Z}

def Describes (A U F B x y : Z) :=
  (∀ z ∈ y, z ∈ B) ∧ ∀ z ∈ B, z ∈ y ↔ ∃ w ∈ x, Records A U F w z

theorem describes_iff : Describes A U F B x y ↔ y = impose A U F B x := by
  constructor
  · rintro ⟨u,v⟩
    ext z
    rw [impose,mem_sep]
    exact ⟨fun h => ⟨u _ h,(v _ (u _ h)).mp h⟩,fun h => (v _ h.1).mpr h.2⟩
  rintro rfl
  exact ⟨fun _ i => (mem_sep.mp i).1,
    fun _ h => ⟨fun a => (mem_sep.mp a).2,fun a => mem_sep.mpr ⟨h,a⟩⟩⟩

namespace Retime
variable (t : Retime M A L U f)
include t
local notation "ℱ" => graphOn A f
local notation "↓₀" => shrink M A U ℱ
local notation "↑₀" => impose A U ℱ B

theorem body_graph (p : P ∈ M) (b : B ∈ M) (v : ∀ x ∈ P, ↑₀ x ∈ P) :
    graphOn P (impose A U ℱ B) ∈ M := by
  let pred := fun z => ∃ x ∈ P, ∃ y ∈ P, z = pair x y ∧ Describes A U ℱ B x y
  have eq : graphOn P (impose A U ℱ B) = (prod P P).sep pred := by
    ext z
    constructor
    · intro a
      obtain ⟨x,h,rfl⟩ := mem_graphOn.mp a
      have i := v _ h
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨h,i⟩,_,h,_,i,rfl,describes_iff.mpr rfl⟩
    intro a
    obtain ⟨_,x,h,y,_,rfl,r⟩ := mem_sep.mp a
    exact pair_graphOn.mpr ⟨h,describes_iff.mp r⟩
  rw [eq]
  have e : Expressible (fun _ (u : Option (Fin 5) → Z) =>
      ∃ x ∈ u (some 0), ∃ y ∈ u (some 0), u none = pair x y ∧
        Describes (u (some 1)) (u (some 2)) (u (some 3)) (u (some 4)) x y) := by
    unfold Describes Records
    firstOrder
  exact e.sep t.frame.model (t.frame.model.product p p) ![P,A,U,ℱ,B] (by
    intro l; fin_cases l; exact p; exact t.frame.cells; exact t.free; exact t.graph; exact b)

end Retime
end
end CanonicalContinuum.Cone
