import Continuum.Threshold
import Continuum.SingleInput
namespace CanonicalContinuum.Recovery
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve
open CanonicalContinuum.Width
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet

local notation "M₀" => rankIn M θ
local notation "D₀" => rankIn M ζ
variable {μ ρ ν : UniversalDet.Ord}

open CanonicalContinuum.Stationary
variable {ξ₁ σ τ : UniversalDet.Ord}
local notation "Σ₀" => σ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Ω₀" => ξ₁.toZFSet
open CanonicalContinuum.Definition
variable {Ξ : Z → Prop}

theorem section_code (s : V ⊆ C) (v : Class C Ξ V) (φ : Form (Fin 2)) (i x : ι) :
    Pred C Ξ (fun u : Env ι => u x ∈ sectionAt V φ (u i)) := by
  apply ((Pred.inClass v x).conj ((relativize s v φ).relabel ![i,x])).change
  intro u _
  have d : u ∘ ![i,x] = ![u i,u x] := by funext p; fin_cases p <;> rfl
  rw [sectionAt,mem_sep,d]

theorem closed_code (m : ModelsZF C) (s : V ⊆ C) (v : Class C ZFSet.IsOrdinal V)
    (φ : Form (Fin 2)) (i : ι) :
    Pred C ZFSet.IsOrdinal (fun u : Env ι => OldPlays (sectionAt V φ (u i)) V) := by
  let L := Option (Option ι)
  have g : Expressible (fun _ (r : Option L → Z) =>
    IsFunc (r none) (r (some (some none))) (r (some none))) := by firstOrder
  have o : Def C ZFSet.IsOrdinal omegaZ := parameter m.omega_mem (isOrdinal_toZFSet _)
  have f : Pred C ZFSet.IsOrdinal (fun u : Env L => IsFunc omegaZ (u (some none)) (u none)) :=
    (Pred.of_code m g).fix o
  have x := section_code s v φ (some i) none
  have y := section_code s v φ (some (some i)) none
  apply (x.conj ((f.conj y.neg).groundExists v s)).bind.neg.change
  intro u _
  change (¬ ∃ X ∈ C, X ∈ sectionAt V φ (u i) ∧
      ∃ F ∈ V, IsFunc omegaZ X F ∧ F ∉ sectionAt V φ (u i)) ↔ _
  constructor
  · intro p X a z h
    exact Classical.byContradiction fun e => p ⟨X,s (mem_sep.mp a).1,a,_,h,play_isFunc z,e⟩
  rintro p ⟨X,_,a,F,h,t,r⟩
  obtain ⟨z,rfl⟩ := isFunc_iff_play.mp t
  exact r (p _ a z h)

theorem threshold_class (m : ModelsZF C) (s : V ⊆ C) (v : Class C ZFSet.IsOrdinal V)
    (a : Geology.Ground M V) (o : OldPlays M V) (l : Threshold M β)
    (b : Def C ZFSet.IsOrdinal (space M β.toZFSet)) :
    Class C ZFSet.IsOrdinal M := by
  obtain ⟨φ,w⟩ := Validation.uniform a.zfc
  let I := Option (Option Unit)
  have r := Pred.inClass v (none : I)
  have p := closed_code m s v φ (none : I)
  have q := section_code s v φ (none : I) (some none)
  have z := section_code s v φ (none : I) (some (some ()))
  apply (v.conj ((r.conj (p.conj (q.conj z.neg))).bind.neg.fix b)).change
  intro u _
  change (u () ∈ V ∧ ¬ ∃ i ∈ C, i ∈ V ∧ OldPlays (sectionAt V φ i) V ∧
    space M β.toZFSet ∈ sectionAt V φ i ∧ u () ∉ sectionAt V φ i) ↔ _
  constructor
  · rintro ⟨_,t⟩
    obtain ⟨i,h,y⟩ := (w M).mp a
    exact Classical.byContradiction fun n => t ⟨i,s h,h,y ▸ o,y ▸ a.1.1.power _ l.1,y ▸ n⟩
  intro h
  refine ⟨a.sub h,?_⟩
  rintro ⟨i,_,i',e,q',g⟩
  have f := (w (sectionAt V φ i)).mpr ⟨i,i',rfl⟩
  exact g (l.2 V _ a f (keeps_of_plays (fun _ t => a.ordinal t) o)
    (keeps_of_plays (fun _ t => f.ordinal t) e) q' h)

end
end CanonicalContinuum.Recovery
