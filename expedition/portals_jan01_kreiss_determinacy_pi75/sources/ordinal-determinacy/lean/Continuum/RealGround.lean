import Continuum.HSet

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

/-- L(R), built over the transitive set of reals as the bottom level. -/
def LR (M : Z) := Construct.sectionL M (Collapse.reals M) ∅

theorem trans_reals (m : ModelsZF M) : (Collapse.reals M).IsTransitive := by
  intro x a y h
  have u := (in_space.mp a).1 h
  exact in_space.mpr ⟨(isOrdinal_toZFSet Ω₀).isTransitive _ u,m.trans _ m.omega_mem u⟩

theorem model (m : ModelsZF M) : ModelsZF (LR M) :=
  Construct.model m (Collapse.reals_mem m) m.empty (trans_reals m)

theorem included : LR M ⊆ M := Construct.subset _ _ _

theorem contains_reals (m : ModelsZF M) : Collapse.reals M ∈ LR M := by
  have h : Ordinal.toZFSet (0 : Ord) ∈ M := by simpa using m.empty
  have u := Construct.stage_mem m (Collapse.reals_mem m) m.empty h
  rwa [Construct.initial] at u

theorem same_LR (m : ModelsZF M) (n : ModelsZF N) (d : Long.CommonData M N) :
    LR N = LR M := by
  ext x
  rw [LR,LR,Construct.mem_section n (Collapse.reals_mem n) n.empty,
    Construct.mem_section m (Collapse.reals_mem m) m.empty,
    show Collapse.reals N = Collapse.reals M from d.2.2.1]
  exact exists_congr fun α => and_congr_left' (d.2.1 α)

def AD (D : Z) := ∀ A, IsPayoff D omegaZ A → WinnerIn D omegaZ A

/-- The forcing is a parameter of this transfer theorem. Its conditions,
order, filter and all dense subsets are actual sets, with G in the exterior.
The ground for the generic and all name evaluations is L(R). -/
structure Witness (M : Z) (α : Ord) (P R G : Z) : Prop where
  first : Next M Ω₀ α
  determinacy : AD (LR M)
  base : Base (LR M) P R
  filter : G ∈ M
  generic : Forcing.Generic (LR M) P R G
  capture : space M α.toZFSet ⊆ extension (LR M) G

def HoldsAt (M : Z) (α : Ord) (P R : Z) := ∃ G, Witness M α P R G

theorem subsets (w : ListsFrom K V ρ) (e : α ≤ ρ) :
    space V Λ = space K Λ := by
  ext X
  rw [in_space,in_space]
  exact and_congr_right fun u => Reflection.Bounds.code w (Reflection.Bounds.below w e) u

theorem transport (w : ListsFrom K V ρ) (v : ListsFrom K B ρ)
    (d : Long.CommonData K V) (b : Long.CommonData K B) (e : α ≤ ρ)
    (z : Witness V α P R G) (g : G ∈ B) : Witness B α P R G := by
  have n := (v.successor v.ground.omega_mem v.infinite).mp
    ((w.successor w.ground.omega_mem w.infinite).mpr z.first)
  have a := (same_LR v.ground v.outer.1 b).trans (same_LR w.ground w.outer.1 d).symm
  refine ⟨n,by rw [a]; exact z.determinacy,by rw [a]; exact z.base,g,
    by rw [a]; exact z.generic,?_⟩
  rw [a,subsets v e,← subsets w e]
  exact z.capture

end
end CanonicalContinuum.Star
