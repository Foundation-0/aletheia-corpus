/- Reading edition
Defines products of torus-conjugated transvections along indexed level lists and their
orbit points, proving append and permutation behaviour and an explicit packed formula
through torus actions at each level.
-/

module

public import P.CoordinateModels.C.CyclotomicDefectIdealLatticeExprPart2
import P.CoordinateModels.A.ActiveTorusProductPackingsPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

namespace TorusOrbits
def levelProduct (D : ℕ) (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) : ValPreservingAut (Ω.Sub Unit) :=
  (𝔴.map fun l => X.indicatorWeight 0 l.1 D l.2).prod
def scale2 (D : ℕ) (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) : Ω.F := X.levelProduct D 𝔴 • X.ζ (toFamily2 (basisVector 0))
abbrev _root_.AuxiliaryTheory.CoordinateModels.IndexedLevelList (p m : ℕ) [Fact p.Prime] (ι : Type) :=
  List (LevelVector p m × (ι → PrimeFieldClosure p))
def _root_.AuxiliaryTheory.CoordinateModels.IndexedLevelList.at (𝔴 : IndexedLevelList p m ι) (i : ι) : List (LevelVector p m × PrimeFieldClosure p) :=
  𝔴.map fun l => (l.1, l.2 i)
def orbitAt (𝔴 : IndexedLevelList p m ι) (D : ℕ) (i : ι) : ValPreservingAut (Ω.Sub Unit) := X.levelProduct D (𝔴.at i)
def orbitPoint (𝔴 : IndexedLevelList p m ι) (D : ℕ) (i : ι) : Ω.F := X.scale2 D (𝔴.at i)
theorem genericFiber_append (𝔴 levelList2 : IndexedLevelList p m ι) (D : ℕ) (i : ι) :
    X.orbitAt (𝔴 ++ levelList2) D i = X.orbitAt 𝔴 D i * X.orbitAt levelList2 D i := by
  simp [orbitAt, levelProduct, IndexedLevelList.at]
theorem orbitPoint_append (𝔴 levelList2 : IndexedLevelList p m ι) (D : ℕ) (i : ι) :
    X.orbitPoint (𝔴 ++ levelList2) D i = X.orbitAt 𝔴 D i • X.orbitPoint levelList2 D i := by
  simp [orbitPoint, scale2, orbitAt, levelProduct, IndexedLevelList.at, mul_smul]
theorem orbitPoint_nil (D : ℕ) (i : ι) : X.orbitPoint ([] : IndexedLevelList p m ι) D i = X.ζ (toFamily2 (basisVector 0)) := by
  simp [orbitPoint, scale2, levelProduct, IndexedLevelList.at]

def _root_.AuxiliaryTheory.CoordinateModels.ofNatLevels (p m : ℕ) [Fact p.Prime] (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) : IndexedLevelList p m ι :=
  𝔞.map fun l => (basisVector l.1, l.2)
section
variable {𝔞 levelList : List (ℕ × (ι → PrimeFieldClosure p))} (nd : (𝔞.map Prod.fst).Nodup)
  (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0)
include nd h0
open Classical in
theorem orbitPoint_packed_formula : UniformGeometricApprox p (X.orbitPoint (ofNatLevels p m 𝔞)) fun D i =>
    unitAction2 (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.coordGrading l.1).tor p D (Units.mk0 _ h)).prod •
      X.ζ (toFamily2 (basisVector 0 + (𝔞.map fun l => if l.2 i = 0 then 0 else basisVector l.1).sum)) := by
  change UniformGeometricApprox p _ (IteratedTorusShears.rhs X 𝔞)
  induction 𝔞 with
  | nil =>
    refine UniformGeometricApprox.of_eq2 fun D i => ?_
    simp [orbitPoint, scale2, levelProduct, ofNatLevels, IndexedLevelList.at, IteratedTorusShears.rhs, IteratedTorusShears.activeTorusProduct, IteratedTorusShears.activeBasisSum]
  | cons l 𝔞 ih =>
    obtain ⟨n1, hNodupTail⟩ := List.nodup_cons.1 nd
    refine (UniformGeometricApprox.of_eq2 fun D i => ?_).trans
      (((ih hNodupTail fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')).smul _).trans
        (IteratedTorusShears.packed_shear_rhs_cons X h0 fun l' hl' e => n1 (e ▸ List.mem_map_of_mem hl')))
    simp [orbitPoint, scale2, levelProduct, ofNatLevels, IndexedLevelList.at, mul_smul]
theorem packed_of_perm (h : 𝔞.Perm levelList) : UniformGeometricApprox p (X.orbitPoint (ofNatLevels p m 𝔞)) (X.orbitPoint (ofNatLevels p m levelList)) :=
  (X.orbitPoint_packed_formula nd h0).trans (.trans (.of_eq2 fun D i => IteratedTorusShears.rhs_eq_of_perm X h D i)
    (X.orbitPoint_packed_formula ((h.map Prod.fst).nodup_iff.1 nd) fun l hl => h0 l (h.mem_iff.2 hl)).symm)
theorem orbitPoint_controlled : PrimeEventualFamily (X.coordGrading 0) p (X.orbitPoint (ofNatLevels p m 𝔞)) :=
  (IteratedTorusShears.rhs_grading_condition X h0).of_packed_stages (X.orbitPoint_packed_formula nd h0).symm
end
end TorusOrbits

end AuxiliaryTheory.CoordinateModels
