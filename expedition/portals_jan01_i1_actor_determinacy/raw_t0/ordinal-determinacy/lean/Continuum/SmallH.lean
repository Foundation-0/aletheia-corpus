import Continuum.RankMixed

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

/-- Hereditary size at most I via an internal transitive cover. -/
def Small (M I x : Z) := ∃ T ∈ M, T.IsTransitive ∧ x ∈ T ∧ Lists M I T

def hereditary (M I : Z) := M.sep (Small M I)

theorem member (m : ModelsZF M) : x ∈ hereditary M I ↔ Small M I x := by
  rw [hereditary,mem_sep]
  exact and_iff_right_of_imp fun ⟨_,a,_,h,_⟩ => m.trans _ a h

theorem hereditary_trans (m : ModelsZF M) : (hereditary M I).IsTransitive := by
  intro x k y h
  obtain ⟨T,a,t,u,l⟩ := (member m).mp k
  exact (member m).mpr ⟨T,a,t,t _ u h,l⟩

theorem capture (w : ListsFrom K V ρ) (a : T ∈ V) (t : T.IsTransitive)
    (l : Lists V Κ T) : T ∈ K := by
  have r : ∀ x ∈ T, x ∈ K := by
    intro x
    induction x using ZFSet.inductionOn with
    | _ x ih =>
      intro i
      exact w.sets (w.outer.1.trans _ a i) (fun _ h => ih _ h (t _ i h))
        (l.adjust (fun _ h => h) (t _ i))
  exact w.sets a r l

theorem shrink (w : ListsFrom K V ρ) (e : α ≤ ρ) (a : T ∈ V) (t : T.IsTransitive)
    (l : Lists V Λ T) : T ∈ K ∧ Lists K Λ T := by
  have p := (Reflection.Bounds.below w e).1
  have u := capture w a t (l.adjust (Limit.Packing.sub e) (fun _ h => h))
  exact ⟨u,(w.listing_iff p u
    ((Lists.idle w.outer.1 (w.sub w.width)).adjust (fun _ h => h) (Limit.Packing.sub e))).mpr l⟩

theorem same (w : ListsFrom K V ρ) (e : α ≤ ρ) :
    hereditary V Λ = hereditary K Λ := by
  ext x
  rw [member w.outer.1,member w.ground]
  constructor
  · rintro ⟨T,a,t,k,l⟩
    obtain ⟨u,r⟩ := shrink w e a t l
    exact ⟨T,u,t,k,r⟩
  rintro ⟨T,a,t,k,l⟩
  exact ⟨T,w.sub a,t,k,Gap.enlarge l w.sub⟩

theorem common (w : ListsFrom K V ρ) (v : ListsFrom K B ρ) (e : α ≤ ρ) :
    hereditary V Λ = hereditary B Λ := (same w e).trans (same v e).symm

end
end CanonicalContinuum.Star
