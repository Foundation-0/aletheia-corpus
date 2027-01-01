import Continuum.LowHomogeneous
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

variable (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
variable (gen : Forcing.Generic M (conditions M γ.toZFSet ε.toZFSet) (reverse (conditions M γ.toZFSet ε.toZFSet)) G)
include w m cnt gen
theorem transfer : Transfer M V₁ := by
  have h := first w m cnt gen
  refine ⟨m,h.shared,fun T i c => ?_⟩
  exact descent h.base gen (Cone.decides_of_homogeneous h.base h.greatest h.hom gen)
    ((od_iff.mp h.conditions).enlarge i) ((od_iff.mp h.relation).enlarge i)
    ((od_iff.mp h.top).enlarge i) (fun _ a b => parameter (c _ a b) b)

theorem common : Long.CommonData M V₁ := by
  have a := shared w m cnt gen
  exact Long.common_data m.1 a.model.1 a.ground a.plays (fun _ => (a.ordinals _).mp)

theorem pmax {Φ : Star.Pmax.Theory} (a : Next M Ω₀ α) (l : α < γ)
    (h : Star.Pmax.Statement Φ M) : Star.Pmax.Statement Φ V₁ := by
  obtain ⟨i,P,R,F,p,z⟩ := h
  obtain rfl := Rows.next_unique a z.first
  have b := (a.above m.1 m.1.omega_mem).le
  have d : Long.CommonData M M := ⟨fun _ t => t,fun _ => Iff.rfl,rfl,fun _ _ => Iff.rfl⟩
  have u : ListsFrom M M α := ⟨m.1,m,fun _ t => t,a.mem,b,fun _ i _ => i⟩
  have v := lists w m gen b l
  have c := common w m cnt gen
  exact ⟨_,P,R,F,Star.Pmax.same_order u v d c p,Star.transport u v d c le_rfl z (v.sub z.filter)⟩

omit cnt m in
theorem short : Arithmetic.ShortLists M V₁ γ :=
  ⟨w.model,(base w).zf gen,(base w).ground gen,fun _ l _ => old w gen l⟩

theorem continuum (a : Next M Ω₀ α) (b : Next M α β) (l : β ≤ γ)
    (h : Canonical.ContinuumTwo M) : Canonical.ContinuumTwo V₁ := by
  obtain ⟨i,j,p,q,f,r,k,u⟩ := h
  rw [Rows.next_unique p a] at q
  rw [Rows.next_unique q b] at k u
  have t := short w gen
  have v := (b.above m.1 a.mem).le.trans l
  have z : Collapse.reals V₁ = Collapse.reals M := (common w m cnt gen).2.2.1
  rw [← z] at k
  exact ⟨_,_,t.next m.1.omega_mem a v,t.next a.mem b l,_,t.sub r,k,u⟩

omit cnt in
theorem restricted (a : Next M Ω₀ α) (b : Next M α β) (l : β < γ) :
    Reflection.Bounds.Restricted V₁ α β ↔ Reflection.Bounds.Restricted M α β := by
  have i := (a.above m.1 m.1.omega_mem).trans (b.above m.1 a.mem)
  exact Reflection.Bounds.restricted_iff (lists w m gen i.le l) (b.above m.1 a.mem).le

end
end CanonicalContinuum.Low
