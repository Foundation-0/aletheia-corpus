import Continuum.WideFilter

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
open CanonicalContinuum.Collapse
open CanonicalContinuum.Canonical (ContinuumTwo two_not_ch)
variable {S L C : Z} {φ ψ : Form (Fin 1)} {high : Bool}
local notation "W₁" => extension K H
local notation "W₀" => extension K G

theorem ch_list (m : ModelsZFC M) (a : Next M Ω₀ α) : CH M ↔ Lists M Λ (reals M) := by
  refine ⟨?_,ch_of_list m a⟩
  rintro ⟨u,k,F,f,h,_⟩
  obtain rfl := Rows.next_unique a k
  exact ⟨F,f,isFunc_unique h.1,h.2⟩

theorem alist (w : ListsFrom K V ρ) (a : Next V Ω₀ α) (e : α ≤ ρ) :
    CH V ↔ Lists K Λ (reals K) := by
  rw [ch_list w.outer a,show reals V = reals K from reals_eq w.ground w.outer.1 w.sub w.plays]
  exact (w.listing_iff (Reflection.Bounds.below w e).1 (reals_mem w.ground)
    ((Lists.idle w.outer.1 (w.sub w.width)).adjust (fun _ i => i) (Limit.Packing.sub e))).symm

theorem common_ch (w : ListsFrom K V ρ) (v : ListsFrom K B ρ)
    (a : Next V Ω₀ α) (e : α ≤ ρ) : CH V ↔ CH B := by
  have y := (w.successor w.ground.omega_mem w.infinite).mpr a
  have z := (v.successor v.ground.omega_mem v.infinite).mp y
  exact (alist w a e).trans (alist v z e).symm

theorem narrow_size (w : ListsFrom K V α) (v : ListsFrom K B α)
    (a : Next V Ω₀ α) (b : Next V α β) (n : ¬ CH V) (s : Lists B β.toZFSet (reals B)) :
    ContinuumTwo B ∧ ¬ CH B := by
  have r := (w.successor w.ground.omega_mem w.infinite).mpr a
  have j := (v.successor v.ground.omega_mem v.infinite).mp r
  have k := (v.successor v.width le_rfl).mp ((w.successor w.width le_rfl).mpr b)
  have no : ¬ CH B := fun h => n ((common_ch w v a le_rfl).mpr h)
  have m := v.outer
  have t : Size B (reals B) β := ⟨k.mem,s,fun i l p => no (ch_of_list m j
    ((k.small _ l).chain p m.1 j.mem (low m.1 k.mem l) (reals_mem m.1)))⟩
  exact ⟨⟨α,β,j,k,t.bijection m (reals_mem m.1) (reals_nonempty m.1)⟩,no⟩

theorem first_size (w : ListsFrom K V α) (v : ListsFrom K B α)
    (a : Next V Ω₀ α) (b : Next V α β) (n : ¬ CH V)
    (u : ∃ F ∈ B, Approx.Surjects β.toZFSet (reals K) F) :
    ContinuumTwo B ∧ ¬ CH B := by
  obtain ⟨F,f,g⟩ := u
  apply narrow_size w v a b n
  rw [show reals B = reals K from reals_eq v.ground v.outer.1 v.sub v.plays]
  exact ⟨F,f,isFunc_unique g.1,g.2⟩

end
end CanonicalContinuum.Star
