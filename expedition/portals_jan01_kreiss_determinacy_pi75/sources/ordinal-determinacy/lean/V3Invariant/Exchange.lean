import V3Invariant.Small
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

theorem commute (b : Forcing.Base M P R) (c : Forcing.Base M Q S)
    (g : Generic M P R G) (h : Generic (extension M G) Q S H)
    (z : Generic (extension M H) P R G) :
    extension (extension M G) H = extension (extension M H) G := by
  have w := generic_restrict (b.ground g) h
  have a := base_up c (b.zf g) (b.ground g)
  have d := base_up b (c.zf w) (c.ground w)
  have u : M ⊆ extension (extension M G) H := fun _ y=>a.ground h (b.ground g y)
  have v : M ⊆ extension (extension M H) G := fun _ y=>d.ground z (c.ground w y)
  exact le_antisymm (extension_inside (d.zf z) (extension_inside (d.zf z) v (d.generic_mem z))
      (d.ground z (c.generic_mem w)))
    (extension_inside (a.zf h) (extension_inside (a.zf h) u (a.generic_mem h))
      (a.ground h (b.generic_mem g)))

theorem ground_generic (m : ModelsZFC M) (b : Forcing.Base M P R) (g : Generic M P R G) :
    Geology.Ground M (extension M G) := ⟨m,_,_,_,b,g,rfl⟩

theorem hod_down (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (v : Geology.Ground M V) :
    Ghod V ⊆ HOD M := by
  obtain ⟨P,R,G,t,b,g,k,rfl⟩ := with_top v
  obtain ⟨δ,u⟩ := CanonicalContinuum.Collapse.size_exists m b.order.conditions ⟨t,k.1⟩
  have l : (δ+1).toZFSet ∈ M := by rw [Ordinal.toZFSet_add_one]; exact m.1.adjoin u.mem u.mem
  have c := levy_order m.1 l
  have a := base_up c (b.zf g) (b.ground g)
  have ht := UniversalDet.Search.Code.Collapse.top (δ+1)
  obtain ⟨H,h,_⟩ := a.through (extension_countable cnt G) ht.1
  have w := generic_restrict (b.ground g) h
  have z := Successor.swap b c ht cnt g h
  have d := base_up b (c.zf w) (c.ground w)
  have e : RevGen M (band 0 (δ+1)) H := by rw [Invariance.zero_band]; exact w
  have s := column_lists m.1 l (show 0 ≤ δ from bot_le) (Order.lt_succ _) e
  have r : Lists (extension M H) δ.toZFSet P := by
    obtain ⟨F,i,p⟩ := u.cover
    exact ⟨_,c.ground w i,p⟩
  have f := s.chain r (c.zf w) (c.zf w).omega_mem (c.ground w u.mem)
    (c.ground w b.order.conditions)
  intro x j
  have y := (mem_sep.mp j).2 (ground_generic v.zfc a h)
  rw [commute b c g h z] at y
  exact collapse_down m.1 l w (countable_down (c.zfc w m.2) d z f y)

end Hereditarily
end
end V3Invariant
