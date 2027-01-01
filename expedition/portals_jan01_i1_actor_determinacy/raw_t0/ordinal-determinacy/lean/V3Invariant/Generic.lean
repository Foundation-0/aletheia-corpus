import V3Invariant.Exchange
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
variable {r g Q E₀ : Z}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Referee
namespace Hereditarily
variable {h q r E₀ t Q L₀ : Z}

theorem transfer_hod (b : Forcing.Base M P R) (g : Generic M P R G)
    (i : x ∈ M) (h : ∀ p ∈ P, ∃ H, Generic M P R H ∧ p ∈ H ∧ x ∈ HOD (extension M H)) :
    x ∈ HOD (extension M G) := by
  rw [← Parameters.hod (b.zf g),Parameters.member (b.zf g)]
  apply generic_transfer b g (Parameters.code (0 : Fin 2) 1) ![∅,x]
  · intro j
    fin_cases j
    · exact b.model.empty
    exact i
  intro p e
  obtain ⟨H,w,a,y⟩ := h _ e
  refine ⟨_,w,a,?_⟩
  rw [← Parameters.hod (b.zf w),Parameters.member (b.zf w)] at y
  exact y

end Hereditarily

open Hereditarily

theorem Ghod.down (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (v : Geology.Ground M V) :
    Ghod V ⊆ M := fun _ h=>(HOD.od (hod_down m cnt v h)).1

theorem Ghod.below (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (u : Geology.Ground M V) (v : Geology.Ground W V) : Ghod W ⊆ M :=
  fun _ h=>down m cnt u (Ghod.extension v h)

theorem Ghod.eq (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (v : Geology.Ground M V) :
    Ghod V = Ghod M := by
  refine le_antisymm ?_ (Ghod.extension v)
  intro x i
  have y := Ghod.down m cnt v i
  refine mem_sep.mpr ⟨y,?_⟩
  intro W u
  obtain ⟨P,R,G,t,b,g,_,rfl⟩ := with_top v
  obtain ⟨Q,S,H,k,c,h,l,rfl⟩ := with_top u
  apply transfer_hod c h y
  intro p e
  have a := base_up c (b.zf g) (b.ground g)
  obtain ⟨L,w,d⟩ := a.through (extension_countable cnt G) e
  have z := Successor.swap b c l cnt g w
  have j := generic_restrict (b.ground g) w
  have r := base_up b (c.zf j) (c.ground j)
  have f := Ghod.extension (ground_generic v.zfc a w) i
  rw [commute b c g w z] at f
  exact ⟨_,j,d,hod_down (c.zfc j m.2) (extension_countable cnt L) (ground_generic
    (c.zfc j m.2) r z) f⟩

end
end V3Invariant
