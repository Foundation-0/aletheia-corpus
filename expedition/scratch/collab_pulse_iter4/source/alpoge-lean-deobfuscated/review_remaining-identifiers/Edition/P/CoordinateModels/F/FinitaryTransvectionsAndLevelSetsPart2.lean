/- Reading edition
Studies finitary linear automorphisms acting on submodules of level vectors.
Transvections, coordinate scalings and coordinate swaps are shown to preserve or transport
the level sets cut out by integer gradings.
-/

module

public import P.CoordinateModels.C.CoordinateGradingsAndEquivariancePart2
public import P.CoordinateModels.L.LowBlocksTamenessAndLogIndicesPart2
public import P.PrimeCoordinates.F.FinitarySupportedSubmodules

@[expose] public section

open Filter
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} {k k' : ℕ →₀ ℤ} {g : LinearGroup p m}

theorem mem_grade_iff {c : ℤ} {v : LevelVector p m} : v ∈ levelSet p m k c ↔ ∀ l, k l ≠ c → v l = 0 :=
  Finsupp.mem_supported' _ _

theorem modularAction_eq_of_mem_iff {N N' : Condition p m} (h : ∀ v, g.1 v ∈ N' ↔ v ∈ N) : modularAction g N = N' := by
  ext v; rw [modularAction, Submodule.mem_map_equiv, ← h, LinearEquiv.apply_symm_apply]

theorem modularAction_span_singleton (g : LinearGroup p m) (v : LevelVector p m) : modularAction g (toFamily2 v) = toFamily2 (g.1 v) := by
  rw [modularAction, Submodule.map_span, Set.image_singleton]; rfl

theorem unit_generator_basis_vector (l : ℕ) : PrimeCoordinates.survives (1 : LinearGroup p m) l = basisVector l := rfl
theorem LinearGroup.mul_apply2 (g g' : LinearGroup p m) (v : LevelVector p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem mapsLevels.mul {g' : LinearGroup p m} {k'' : ℕ →₀ ℤ} (h : mapsLevels g k' k'') (h' : mapsLevels g' k k') :
    mapsLevels (g * g') k k'' := fun c => by
  rw [← h c, ← h' c]
  exact Submodule.map_comp (g'.1 : LevelVector p m →ₗ[_] LevelVector p m) g.1.toLinearMap _
theorem homogeneous_of_le_grade {N : Condition p m} {c : ℤ} (h : N ≤ levelSet p m k c) : PositivelyHomogeneous k N :=
  le_antisymm (le_iSup_of_le c (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem shear_basis_self (a : ℕ) (u : LevelVector p m) : (transvectionElem a u).1 (basisVector a) = basisVector a + u.erase a := by
  simp [transvectionElem_apply]
theorem shear_eq_self_of_coord_zero {a : ℕ} (u : LevelVector p m) {v : LevelVector p m} (h : v a = 0) : (transvectionElem a u).1 v = v := by
  simp [transvectionElem_apply, h]
theorem shear_basis_of_ne {a l : ℕ} (u : LevelVector p m) (h : l ≠ a) : (transvectionElem a u).1 (basisVector l) = basisVector l :=
  shear_eq_self_of_coord_zero u (by simp [h])
theorem shear_preserves_grading {a : ℕ} {u : LevelVector p m} (h : u.erase a ∈ levelSet p m k (k a)) : mapsLevels (transvectionElem a u) k k :=
  fun c => modularAction_eq_of_mem_iff fun v => by
  rw [transvectionElem_apply]
  rcases eq_or_ne (k a) c with rfl | hc
  · exact Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ h)
  · have e : ∀ w ∈ levelSet p m k c, w a = 0 := fun w hw => mem_grade_iff.1 hw a hc
    refine ⟨fun hWitness => ?_, fun hWitness => by simpa [e _ hWitness]⟩
    have := e _ hWitness
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_same, smul_zero,
      add_zero] at this
    simpa [this] using hWitness

def scaleCoordinate (b : ℕ) (u : (ZMod (p ^ (m + 1)))ˣ) : LinearGroup p m :=
  MixedLift.finitaryDilatransvection (Finsupp.lapply b) ((u.1 - 1) • basisVector b) (by simp)
    ((eventually_gt_atTop b).mono fun l hl => by simp [Finsupp.single_eq_of_ne hl.ne])
variable {a b l : ℕ} (u : (ZMod (p ^ (m + 1)))ˣ)
theorem scaleCoordinate_apply (v : LevelVector p m) : (scaleCoordinate b u).1 v = v + v b • (u.1 - 1) • basisVector b :=
  MixedLift.finitaryDilatransvection_apply _ _ v
theorem scaleCoordinate_basis_self : (scaleCoordinate b u).1 (basisVector b) = u.1 • basisVector b := by
  rw [scaleCoordinate_apply]; simp [sub_smul]
theorem scaleCoordinate_basis_of_ne (h : l ≠ b) : (scaleCoordinate b u).1 (basisVector l) = basisVector l := by
  rw [scaleCoordinate_apply]; simp [h, h.symm]
theorem scaleCoordinate_eq_zero_iff (v : LevelVector p m) (l : ℕ) : (scaleCoordinate b u).1 v l = 0 ↔ v l = 0 := by
  rw [scaleCoordinate_apply]
  rcases eq_or_ne l b with rfl | h
  · simp [mul_sub, Units.mul_right_eq_zero]
  · simp [h, h.symm]
theorem scaleCoordinate_preserves_grading (b : ℕ) (k : ℕ →₀ ℤ) : mapsLevels (scaleCoordinate b u) k k :=
  fun _ => modularAction_eq_of_mem_iff fun _ => by simp only [mem_grade_iff, scaleCoordinate_eq_zero_iff]

def swapBasis (p m a b : ℕ) : LinearGroup p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b),
    ((eventually_ne_atTop a).and (eventually_ne_atTop b)).mono fun l hl => by
    rw [Finsupp.domLCongr_single, Equiv.swap_apply_of_ne_of_ne hl.1 hl.2]⟩
theorem swapNodes_basis (a b l : ℕ) : (swapBasis p m a b).1 (basisVector l) = basisVector (Equiv.swap a b l) :=
  Finsupp.domLCongr_single _ _ _

theorem exists_basis_images_zero_one (h : a ≠ b) :
    ∃ g : LinearGroup p m, PrimeCoordinates.survives g 0 = basisVector a ∧ PrimeCoordinates.survives g 1 = basisVector b := by
  have hc : Equiv.swap 0 a b ≠ 0 := by
    rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]; exact h.symm
  refine ⟨swapBasis p m 0 a * swapBasis p m 1 (Equiv.swap 0 a b), ?_, ?_⟩ <;>
    simp only [PrimeCoordinates.survives, LinearGroup.mul_apply2, swapNodes_basis, Equiv.swap_apply_left, Equiv.swap_apply_self,
      Equiv.swap_apply_of_ne_of_ne zero_ne_one hc.symm]

end AuxiliaryTheory.CoordinateModels
