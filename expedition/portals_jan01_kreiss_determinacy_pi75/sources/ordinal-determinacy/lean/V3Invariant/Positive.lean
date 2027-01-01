import V3Invariant.Color
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

open Limit.Packing
namespace Ramsey
variable {r g Q E₀ : Z}
local notation "Ω₀" => Ordinal.omega0

theorem witness (m : ModelsZFC M) (p : Cutoffs.Measurable M κ)
    (f : F ∈ M) (g : IsFunc (finiteSubsets Λ) Two F) :
    F ∈ Hered M Λ ∧ ∃ H ∈ Hered M Λ, H ⊆ Λ ∧ ConstantPerArity H F ∧
      ∃ G ∈ Hered M Λ, IsFunc Λ H G ∧ (∀ x ∈ H, ∃ i ∈ Λ, ev G i = x) ∧
        ∀ i ∈ Λ, ∀ j ∈ Λ, i ∈ j ↔ ev G i ∈ ev G j := by
  have k := inaccessible m p
  obtain ⟨U,u⟩ := Expanded.Normalize.normal m p
  obtain ⟨H,h,v⟩ := homogeneous m k u (positive_mem m.1 k.cardinal.1 f)
  obtain ⟨y,s⟩ := u.parts h
  obtain ⟨_,_,G,a,r,b⟩ := measure_enumeration m.1
    ⟨k.cardinal,k.uncountable,k.regular⟩ u h
  exact ⟨small_coloring m p f g,H,small_sub m p y s,s,color g s v,G,
    small_graph m p a (Companion.widen s r).1,r,b⟩

end Ramsey
open Ramsey

/-- The partition property has one homogeneous set for the entire coloring.
    Both it and its increasing enumeration of type κ are internal. -/
def IsRamsey (M : Z) (κ : UniversalDet.Ord) :=
  Ordinal.omega0 < κ ∧ CardinalIn M κ ∧
    ∀ F ∈ M, IsFunc (finiteSubsets κ.toZFSet) Two F →
      ∃ H ∈ M, H ⊆ κ.toZFSet ∧ Cutoffs.OrderType M H κ.toZFSet ∧ ConstantPerArity H F

theorem I.first_ramsey (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (l : OmegaOne M Λ) : IsRamsey (I M A) κ := by
  have p := d.measurable w a.1 l
  have b : Λ ∈ I M A := ordinal d l.old l.ord
  refine ⟨p.1,⟨b,?_⟩,?_⟩
  · rintro β o ⟨F,f,g⟩
    exact p.2.1.2 β o ⟨_,sub d a f,g⟩
  intro F f g
  have t := witness (d.hod a.1) p (sub d a f) g
  rw [hereditary d w a l] at t
  obtain ⟨_,H,h,s,z,G,y,r⟩ := t
  exact ⟨H,(mem_sep.mp h).1,s,⟨b,l.ord,G,(mem_sep.mp y).1,r⟩,z⟩

theorem I.ramsey (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (k : Omega.Big M κ) :
    Elem (rankIn (I M A) κ) (I M A) id ∧ IsRamsey (I M A) κ := by
  have c := FiniteSupport.control d.m d.cnt k
  obtain ⟨G,g,_⟩ := c.base.through d.cnt (UniversalDet.Search.Code.Collapse.top κ).1
  let v : Geology.Ground M (extension M G) := ⟨d.m,_,_,_,c.base,g,rfl⟩
  have p := d.up v
  obtain ⟨B,⟨i,r⟩,_⟩ := d.parameter a v
  have t := ta d.m d.cnt d.u w v
  have l := FiniteSupport.first p.m.1 (FiniteSupport.collapsed d.m d.cnt k g)
  rw [eq d w a v i,← rank p t r l]
  exact ⟨elementary p t r l,first_ramsey p t r l⟩

end
end V3Invariant
