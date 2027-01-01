import V3Invariant.Recode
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

theorem omega_atomless : Atomless (levy Ω₀) := by
  rw [← Invariance.zero_band]
  intro p hp
  obtain ⟨n,h⟩ := fresh_row hp (show 0 ≤ ((2 : ℕ) : UniversalDet.Ord) from bot_le)
    (Ordinal.toZFSet_mem_toZFSet_iff.mp (natZ_in_omega 2))
  have a : natZ 0 ∈ natZ 2 := natZ_lt.mpr (by decide)
  have b : natZ 1 ∈ natZ 2 := natZ_lt.mpr (by decide)
  refine ⟨_,h _ a,_,h _ b,fun _ z => mem_insert_iff.mpr (.inr z),
    fun _ z => mem_insert_iff.mpr (.inr z),?_⟩
  rintro ⟨r,hr,i,j⟩
  have u := (levy_mem.mp (mem_sep.mp hr).1).2.1
  exact Nat.zero_ne_one (natZ_inj.mp (u (i (mem_insert _ _)) (j (mem_insert _ _))))

theorem countable_down (m : ModelsZFC M) (b : Forcing.Base M P R)
    (g : Generic M P R G) (s : Lists M omegaZ P) :
    HOD (extension M G) ⊆ HOD M := by
  by_cases e : extension M G = M
  · rw [e]
  obtain ⟨p,a,t⟩ := atomless_part b g e
  obtain ⟨c,u⟩ := orderAt b (g.cond _ a)
  have h := restrict_generic b g a
  have y := Upper.lists c (s.adjust (fun _ i=>i) sep_subset) ⟨p,u.1⟩
  have d := im_mem m.1 c.order.conditions (Upper.fn m.1 c.order.conditions c.order.order)
  have l : (Ω₀).toZFSet ∈ M := m.1.omega_mem
  obtain ⟨H,z,w⟩ := change_order m.1 d (levy_in m.1 l) y
    (FiniteSupport.lists_levy m le_rfl l) (Upper.atomless c t) omega_atomless
    ⟨_,(UniversalDet.Search.Code.Collapse.top _).1⟩ (Upper.rev c h)
  rw [restrict_eq b g a,Upper.eq c h,w]
  exact collapse_down m.1 l z

end Hereditarily
end
end V3Invariant
