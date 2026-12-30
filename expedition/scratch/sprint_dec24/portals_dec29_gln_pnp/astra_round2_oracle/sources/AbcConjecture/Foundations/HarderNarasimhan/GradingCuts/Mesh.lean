module

public import AbcConjecture.Foundations.HarderNarasimhan.DirectSum

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone
namespace HarderNarasimhan.GradingCuts
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

def mesh (δ θ : ℝ) (R : ℕ) (a : ℝ) : ℝ := (⌊max (-R : ℝ) (min R (a / δ + θ))⌋ : ℤ)

variable {δ θ : ℝ} {R : ℕ}

theorem le_mesh (hδ : 0 < δ) {m : ℤ} {a : ℝ} : m ≤ mesh δ θ R a ↔ m ≤ -(R : ℤ) ∨ (m ≤ R ∧ (m - θ) * δ ≤ a) := by
  rw [mesh, Int.cast_le, Int.le_floor, le_max_iff, le_min_iff, ← sub_le_iff_le_add, le_div_iff₀ hδ]
  norm_cast

theorem mesh_mono (hδ : 0 < δ) : Monotone (mesh δ θ R) := fun a b h => by
  unfold mesh
  gcongr

theorem abs_mesh_le (a : ℝ) : |mesh δ θ R a| ≤ R := by
  have hR : (-R : ℝ) ≤ R := neg_le_self R.cast_nonneg
  refine abs_le.2 ⟨?_, (Int.floor_le _).trans (max_le hR (min_le_left _ _))⟩
  have : -(R : ℤ) ≤ ⌊max (-R : ℝ) (min R (a / δ + θ))⌋ := Int.le_floor.2 (by push_cast; exact le_max_left _ _)
  rw [mesh]
  exact_mod_cast this

theorem lev_mesh (hδ : 0 < δ) : Fil.Lev (mesh δ θ R) :=
  ⟨mesh_mono hδ, R, fun a => (abs_mesh_le a).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem lev_mesh' (hδ : 0 < δ) : Fil.Lev fun a => -mesh δ θ R (-a) :=
  ⟨fun _ _ h => neg_le_neg (mesh_mono hδ (neg_le_neg h)), R, fun a => by
    rw [abs_neg]
    exact (abs_mesh_le _).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem comp_mesh {δ : ℝ≥0} (hδ : (0 : ℝ) < δ) (n : M.F) :
    Fil.comp (mesh δ θ R) (lev_mesh hδ) n = intPart R ((δ⁻¹ • n).addConst θ) := by
  ext1
  funext a
  have ceil : ∀ b, a ≤ mesh δ θ R b ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ mesh δ θ R b := fun b => by
    rw [mesh, Int.cast_le, Int.ceil_le]
  have ne : δ⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_pos.1 hδ).ne'
  simp only [Fil.comp_step, intPart, Fil.round_step, Fil.step_clip_eq_ite, Fil.addConst_step, Fil.smul_step ne, sub_zero,
    div_one, one_mul, zero_add, Set.mem_ofPred_eq, ceil, le_mesh hδ, NNReal.coe_natCast, NNReal.coe_inv,
    div_inv_eq_mul]
  norm_cast
  split_ifs with low high
  · simp only [low, true_or, iSup_pos, n.top]
  · simp only [low, high, false_or, true_and]
    exact le_antisymm (iSup₂_le fun _ hb => n.anti hb) (le_iSup₂_of_le _ le_rfl le_rfl)
  · simp only [low, high, false_and, or_false, iSup_false, iSup_bot]

theorem comp_mesh'_step (hδ : 0 < δ) (n' : M.F) {m : ℤ} (low : -(R : ℤ) < m) (high : m ≤ R) :
    (Fil.comp _ (lev_mesh' (θ := θ) (R := R) hδ) n').step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have cut : ∀ b : ℝ, 1 - (m : ℝ) ≤ -mesh δ θ R (-b) ↔ b > -((m - θ) * δ) := fun b => by
    have lt : 1 - (m : ℝ) ≤ -mesh δ θ R (-b) ↔ ¬ m ≤ mesh δ θ R (-b) := by
      rw [mesh]
      norm_cast
      omega
    rw [lt, le_mesh hδ, or_iff_right low.not_ge, and_iff_right high, not_le, gt_iff_lt, neg_lt]
  simp only [Fil.comp_step, Set.mem_ofPred_eq, cut]

end HarderNarasimhan.GradingCuts
end AbcFoundations
