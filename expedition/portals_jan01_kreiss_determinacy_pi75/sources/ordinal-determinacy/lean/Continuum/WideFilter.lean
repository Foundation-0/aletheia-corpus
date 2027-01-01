import Continuum.DecodeReal

namespace CanonicalContinuum.Star
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Matrix
local notation "Ord" => UniversalDet.Ord
variable {M N K V B W U T H X Y P Q R G F I J D A x y z p i j : Z}
variable {ρ α β γ δ κ : Ord} {ι : Type}
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => α.toZFSet
local notation "Κ" => ρ.toZFSet

/-- Pointed well-founded membership diagrams. The list may omit non-codes. -/
theorem list_H (m : ModelsZF M) (k : Κ ∈ M) (u : Λ ∈ M) (r : Ω₀ ≤ ρ)
    (a : ρ ≤ α) (l : Lists M Λ (space M Κ)) : Lists M Λ (hereditary M Κ) := by
  have h := m.product k k
  have x := list_power m k h (Limit.Packing.square m k r)
  have c := l.chain x m u (m.power _ k) (m.power _ h)
  have i := (Lists.idle m u).adjust (fun _ j => j) (Limit.Packing.sub a)
  have v := list_product m u (r.trans a) k (m.power _ h) i c
  exact v.chain (entries m k) m u (m.product k (m.power _ h)) (hereditary_mem m k)

def HC (M : Z) := hereditary M omegaZ

theorem list_HC (m : ModelsZF M) (a : Next M Ω₀ α) (b : Next M α β)
    (s : Canonical.ContinuumTwo M) : Lists M β.toZFSet (HC M) := by
  obtain ⟨i,j,w,t,f,u,h,_⟩ := s
  rw [Rows.next_unique w a] at t
  rw [Rows.next_unique t b] at h
  exact list_H m m.omega_mem b.mem le_rfl
    ((a.above m m.omega_mem).trans (b.above m a.mem)).le ⟨f,u,isFunc_unique h.1,h.2⟩

theorem wide (w : ListsFrom K V β) (v : ListsFrom K B β)
    (d : Long.CommonData K V) (b : Long.CommonData K B)
    (n : Next V α β) (s : Canonical.ContinuumTwo V)
    (p : P ⊆ HC V) (z : Witness V α P R G) :
    G ∈ K ∧ Witness B α P R G ∧ P ⊆ HC B := by
  have l := (list_HC w.outer.1 z.first n s).adjust (fun _ i => i) p
  have h := short_ground w d z l
  refine ⟨h,transport w v d b (n.above w.outer.1 z.first.mem).le z (v.sub h),?_⟩
  rwa [show HC B = HC V from (common w v w.infinite).symm]

end
end CanonicalContinuum.Star
