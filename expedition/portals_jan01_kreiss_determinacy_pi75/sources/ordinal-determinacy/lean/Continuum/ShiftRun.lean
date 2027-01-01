import Continuum.ShiftLift
import Continuum.RestoredTags

/- Bound the actual decision table in a countable ground via a higher elementary map. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open CanonicalContinuum.Reuse
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

open UniversalDet.Foundations UniversalDet.Foundations.Preserve

variable {ι : Type} {n : ℕ} {ρ ν β κ : Ord}

open UniversalDet.Search.Code
variable {L : Language} {E : Expanded} {K : Z} {high : Bool}

variable {τ : Ord}

variable {F x p q r i I : Z}
local notation "Δ" => δ.toZFSet
local notation "src" => rankIn K b

open UniversalDet.Limit.Family
variable {φ : Recurrence.Rule} {σ : Stages.Series}

local notation "P₀" => Family.carrier K σ
local notation "R₀" => Family.relation K σ
local notation "P₁" => Stages.Data.P (σ δ)
local notation "R₁" => Stages.Data.R (σ δ)

structure Run (W K : Z) (ρ τ : Ord) (φ : Recurrence.Rule) (σ : Stages.Series) : Prop where
  input : Prepared W K ρ τ
  valid : Shift.Legal φ K σ
  frames : ∀ i, Reflected K i → Realization K (σ i).P (σ i).R i (Reflected K)

namespace Run
variable (w : Run W K ρ τ φ σ)
theorem sys (w : Run W K ρ τ φ σ) : Family.System φ K σ := w.valid.system
include w

theorem cut (t : Adequate W K δ) :
    CutOrder (presentation w.sys.code) K P₀ R₀ δ P₁ R₁ ∅ :=
  w.sys.cut_order (w.input.toInnerWorld.cut t.1)

theorem bounded (t : Adequate W K δ) (g : Generic K P₁ R₁ G) :
    BoundedExtension K (extension K G) G δ := by
  have u := w.cut t
  have a := w.input
  have p : Base K P₁ R₁ := ⟨a.model,u.base⟩
  exact ⟨p.prefixExtension g,a.model,u.high,u.limit,regular w.sys a.toInnerWorld a.count t g⟩

theorem estimates (t : Adequate W K δ) (g : Generic K P₁ R₁ (G ∩ P₁)) :
    Estimates K G P₁ δ := by
  have e := w.bounded t g
  have x := w.input.toInnerWorld.cut t.1
  generalize h : P₁ = A at g e ⊢
  generalize y : R₁ = S at g
  have f := w.frames δ x
  rw [h,y] at f
  have big := t.1.2.1
  clear h y t
  obtain ⟨Q,inst,T,C,a,worlds,γ,⟨r⟩,rfl,rfl,rfl⟩ := f
  obtain ⟨s,c⟩ := r.local_data x g
  exact ⟨e.model,e.zfc big s c,e.names s⟩

theorem semantics (t : Adequate W K δ) (g : Generic K P₁ R₁ G) :
    CutSemantics (presentation w.sys.code).code.uniform K G (extension K G) δ := by
  have e := w.bounded t g
  have x := w.input.toInnerWorld.cut t.1
  have f := w.frames δ x
  have u := w.cut t
  generalize h : P₁ = A at g f u
  generalize y : R₁ = S at g f u
  clear h y t
  obtain ⟨Q,inst,T,C,a,worlds,γ,⟨r⟩,rfl,rfl,rfl⟩ := f
  have names := e.names (r.local_data x g).1
  exact ⟨names,u.union.truth r.model.trans r.model.sep (r.model.rank_mem u.high) u.base g names⟩

theorem cuts (v : Presented (presentation w.sys.code) U K G P₀ R₀) :
    CofinalCuts (presentation w.sys.code) K G P₀ R₀ := by
  intro i h
  obtain ⟨δ,k,_,t,_⟩ := w.input.ranks _ ((points w.input.model).mpr h)
  have c := w.cut t
  exact ⟨δ,k,_,_,_,c,w.estimates t (v.prefix_generic c)⟩

end Run

end
end CanonicalContinuum.Flat.Shift

