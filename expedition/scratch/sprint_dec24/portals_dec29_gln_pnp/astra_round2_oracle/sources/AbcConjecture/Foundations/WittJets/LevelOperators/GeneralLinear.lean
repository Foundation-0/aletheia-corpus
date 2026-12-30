module

public import AbcConjecture.Foundations.WittJets.LevelOperators.WeightedLevels
public import AbcConjecture.Foundations.WittJets.ExactJets.Submodules
public import AbcConjecture.Foundations.JetTheory.SubspacePoints.GeneralLinear

@[expose] public section

open Filter
noncomputable section
namespace AbcFoundations.WittJets
open AbcFoundations.JetTheory
variable {p m : ℕ} {k k' : ℕ →₀ ℤ} {g : FinitaryGLZModPow p m}

theorem mem_weightSpace₂ {c : ℤ} {v : AA p m} : v ∈ onW p m k c ↔ ∀ l, k l ≠ c → v l = 0 := Finsupp.mem_supported' _ _

theorem mem_mv {N : Sm p m} {v : AA p m} : v ∈ mv g N ↔ g.1.symm v ∈ N := Submodule.mem_map_equiv _

theorem mv_eq_of_iff {N N' : Sm p m} (h : ∀ v, g.1 v ∈ N' ↔ v ∈ N) : mv g N = N' :=
  Submodule.ext fun v => by rw [mem_mv, ← h, LinearEquiv.apply_symm_apply]

theorem map_span_singleton₂ (g : FinitaryGLZModPow p m) (v : AA p m) : mv g (sp v) = sp (g.1 v) := by
  rw [mv, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]

theorem fr_one (l : ℕ) : JetTheory.fr (1 : FinitaryGLZModPow p m) l = eA l := rfl
theorem FinitaryGeneralLinear.mul_apply (g g' : FinitaryGLZModPow p m) (v : AA p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem GrMap.mul {g' : FinitaryGLZModPow p m} {k'' : ℕ →₀ ℤ} (h : GrMap g k' k'') (h' : GrMap g' k k') : GrMap (g * g') k k'' :=
  fun c => by rw [← h c, ← h' c, mv, mv, mv, ← Submodule.map_comp]; rfl
theorem homog_of_le {N : Sm p m} {c : ℤ} (h : N ≤ onW p m k c) : Homog k N :=
  le_antisymm (le_iSup_of_le c (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem shear_apply_eA_self (a : ℕ) (u : AA p m) : (basisShear a u).1 (eA a) = eA a + u.erase a := by
  rw [basisShear_apply, Finsupp.single_eq_same, one_smul]
theorem basisShear_of_eq_zero {a : ℕ} (u : AA p m) {v : AA p m} (h : v a = 0) : (basisShear a u).1 v = v := by
  rw [basisShear_apply, h, zero_smul, add_zero]
theorem shear_apply_eA_of_ne {a l : ℕ} (u : AA p m) (h : l ≠ a) : (basisShear a u).1 (eA l) = eA l :=
  basisShear_of_eq_zero u (Finsupp.single_eq_of_ne h.symm)
theorem basisShear_apply_self (a : ℕ) (u v : AA p m) : (basisShear a u).1 v a = v a := by simp [basisShear_apply]
theorem grMap_basisShear {a : ℕ} {u : AA p m} (h : u.erase a ∈ onW p m k (k a)) : GrMap (basisShear a u) k k := fun c =>
  mv_eq_of_iff fun v => by
    rcases eq_or_ne (k a) c with rfl | ne
    · rw [basisShear_apply, Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ h)]
    · refine ⟨fun H => ?_, fun H => ?_⟩
      · rwa [basisShear_of_eq_zero u ((basisShear_apply_self a u v).symm.trans (mem_weightSpace₂.1 H a ne))] at H
      · rwa [basisShear_of_eq_zero u (mem_weightSpace₂.1 H a ne)]

def diagonalUnit₅ (b : ℕ) (u : (ZMod (p ^ (m + 1)))ˣ) : FinitaryGLZModPow p m :=
  SubspacePoints.dil (Finsupp.lapply b) ((u.1 - 1) • eA b) (by simp)
    ((eventually_gt_atTop b).mono fun l hl => by simp [Finsupp.single_eq_of_ne hl.ne])
variable {a b l : ℕ} (u : (ZMod (p ^ (m + 1)))ˣ)
theorem diagonalUnit_apply (v : AA p m) : (diagonalUnit₅ b u).1 v = v + v b • (u.1 - 1) • eA b := SubspacePoints.dil_apply _ _ v
theorem diagonalUnit_apply_self (v : AA p m) : (diagonalUnit₅ b u).1 v b = u * v b := by
  simp [diagonalUnit_apply, sub_mul, mul_comm (v b)]
theorem diagonalUnit_apply_ne (h : l ≠ b) (v : AA p m) : (diagonalUnit₅ b u).1 v l = v l := by
  simp [diagonalUnit_apply, Finsupp.single_eq_of_ne h]
theorem diagUnit_apply_eA_self : (diagonalUnit₅ b u).1 (eA b) = u.1 • eA b := by
  rw [diagonalUnit_apply, Finsupp.single_eq_same, one_smul, sub_smul, one_smul, add_sub_cancel]
theorem diagUnit_apply_eA_of_ne (h : l ≠ b) : (diagonalUnit₅ b u).1 (eA l) = eA l := by
  rw [diagonalUnit_apply, Finsupp.single_eq_of_ne h.symm, zero_smul, add_zero]
theorem diagonalUnit_eq_zero_iff (v : AA p m) (l : ℕ) : (diagonalUnit₅ b u).1 v l = 0 ↔ v l = 0 := by
  rcases eq_or_ne l b with rfl | h
  · rw [diagonalUnit_apply_self, Units.mul_right_eq_zero]
  · rw [diagonalUnit_apply_ne u h]
theorem grMap_diagonalUnit (b : ℕ) (k : ℕ →₀ ℤ) : GrMap (diagonalUnit₅ b u) k k := fun _ =>
  mv_eq_of_iff fun v => by simp only [mem_weightSpace₂, diagonalUnit_eq_zero_iff]

def swp (p m a b : ℕ) : FinitaryGLZModPow p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), ((eventually_ne_atTop a).and (eventually_ne_atTop b)).mono fun l hl => by
    rw [Finsupp.domLCongr_single, Equiv.swap_apply_of_ne_of_ne hl.1 hl.2]⟩
theorem swap_basis (a b l : ℕ) : (swp p m a b).1 (eA l) = eA (Equiv.swap a b l) := Finsupp.domLCongr_single ..

theorem exists_fr_pair (h : a ≠ b) : ∃ g : FinitaryGLZModPow p m, JetTheory.fr g 0 = eA a ∧ JetTheory.fr g 1 = eA b := by
  refine ⟨swp p m 0 a * swp p m 1 (Equiv.swap 0 a b), ?_, ?_⟩
  · have : Equiv.swap 0 a b ≠ 0 := fun e => h (by simpa using (Equiv.swap_apply_eq_iff.1 e).symm)
    rw [JetTheory.fr, FinitaryGeneralLinear.mul_apply, swap_basis, Equiv.swap_apply_of_ne_of_ne zero_ne_one this.symm, swap_basis,
      Equiv.swap_apply_left]
  · rw [JetTheory.fr, FinitaryGeneralLinear.mul_apply, swap_basis, Equiv.swap_apply_left, swap_basis, Equiv.swap_apply_self]

end AbcFoundations.WittJets
