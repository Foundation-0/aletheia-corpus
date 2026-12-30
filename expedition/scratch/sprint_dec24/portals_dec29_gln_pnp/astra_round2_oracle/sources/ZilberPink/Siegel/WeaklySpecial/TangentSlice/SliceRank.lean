import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.RationalSubspaces
import ZilberPink.Siegel.WeaklySpecial.TangentSlice.HodgeFrame

noncomputable section
namespace SiegelZilberPink.SliceRank
open Matrix Complex SiegelZilberPink.HodgeFrame
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem isSymplecticLie_of_mem_rs₂ {𝔩 : Lie g} (h : InSymplecticLieAlgebra₂ 𝔩) {Y : Mat g ℝ} (hY : Y ∈ rs 𝔩) : IsSymplecticLie Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hJ : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply, apply_ite]
    have h0 : (Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A).map (Rat.castHom ℝ) = 0 := by
      rw [h A hA]; simp
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at h0
    unfold IsSymplecticLie
    simpa [hJ, toR] using h0
  | zero => simp [IsSymplecticLie]
  | add x y _ _ hx hy =>
    unfold IsSymplecticLie at *
    rw [transpose_add, add_mul, mul_add]
    calc xᵀ * J (Fin g) ℝ + yᵀ * J (Fin g) ℝ + (J (Fin g) ℝ * x + J (Fin g) ℝ * y)
        = (xᵀ * J (Fin g) ℝ + J (Fin g) ℝ * x) + (yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * y) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  | smul c x _ hx =>
    unfold IsSymplecticLie at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

theorem cx_commutator_mem_rs_of_mem {𝔩 : Lie g} {τ : Pt g} (h : Nor 𝔩 τ) {Y : Mat g ℝ} (hY : Y ∈ rs 𝔩) :
    cx τ * Y - Y * cx τ ∈ rs 𝔩 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    have : cx τ * (x + y) - (x + y) * cx τ = (cx τ * x - x * cx τ) + (cx τ * y - y * cx τ) := by
      rw [mul_add, add_mul]; abel
    rw [this]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ c hx

theorem toC_smul (c : ℝ) (A : Mat g ℝ) : toC (c • A) = (c : ℂ) • toC A := by
  ext i j; simp [toC]

theorem map_conj_toC_mul (A : Mat g ℝ) (M : Mat g ℂ) :
    (toC A * M).map (starRingEnd ℂ) = toC A * M.map (starRingEnd ℂ) := by
  rw [Matrix.map_mul, map_conj_toC]

theorem map_conj_mul_toC (A : Mat g ℝ) (M : Mat g ℂ) :
    (M * toC A).map (starRingEnd ℂ) = M.map (starRingEnd ℂ) * toC A := by
  rw [Matrix.map_mul, map_conj_toC]

theorem map_conj_smul (c : ℂ) (M : Mat g ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j; simp

theorem sliceRealPart_mem_anti {τ : Pt g} (h : τ ∈ siegel g) (s : Pt g) : sliceRealPart τ s ∈ anti τ := by
  have e1 := toC_cx_mul_xi h s
  have e2 := xi_mul_toC_cx h s
  have e3 := congrArg (fun M : Mat g ℂ => M.map (starRingEnd ℂ)) e1
  have e4 := congrArg (fun M : Mat g ℂ => M.map (starRingEnd ℂ)) e2
  simp only [map_conj_toC_mul, map_conj_mul_toC, map_conj_smul, map_neg, conj_I, neg_neg] at e3 e4
  simp only [anti, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  apply toC_injective
  rw [toC_add, toC_mul, toC_mul, toC_sliceRealPart, mul_add, add_mul, e1, e3, e2, e4]
  have : (toC (0 : Mat g ℝ)) = 0 := by ext i j; simp [toC]
  rw [this]
  module

theorem xi_eq {τ : Pt g} (h : τ ∈ siegel g) (s : Pt g) :
    xi τ s = toC ((1 / 2 : ℝ) • sliceRealPart τ s) + I • toC ((1 / 2 : ℝ) • (cx τ * sliceRealPart τ s)) := by
  have e1 := toC_cx_mul_xi h s
  have e3 := congrArg (fun M : Mat g ℂ => M.map (starRingEnd ℂ)) e1
  simp only [map_conj_toC_mul, map_conj_smul, map_neg, conj_I, neg_neg] at e3
  rw [toC_smul, toC_smul, toC_mul, toC_sliceRealPart, mul_add, e1, e3]
  push_cast
  match_scalars <;> ring_nf <;> simp only [I_sq] <;> ring


theorem complexStructure_mul_mem_realSpan {𝔩 : Lie g} {τ : Pt g} (h : Nor 𝔩 τ) {Y : Mat g ℝ} (hY : Y ∈ rs 𝔩)
    (hA : Y ∈ anti τ) : cx τ * Y ∈ rs 𝔩 := by
  have hz : cx τ * Y + Y * cx τ = 0 := by
    simpa [anti, LinearMap.mem_ker] using hA
  have e : cx τ * Y = (1 / 2 : ℝ) • (cx τ * Y - Y * cx τ) := by
    rw [eq_neg_of_add_eq_zero_right hz]; module
  rw [e]; exact Submodule.smul_mem _ _ (cx_commutator_mem_rs_of_mem h hY)

theorem xi_mem_cs_iff {𝔩 : Lie g} {τ : Pt g} (h : Nor 𝔩 τ) (s : Pt g) :
    xi τ s ∈ cs 𝔩 ↔ sliceRealPart τ s ∈ rs 𝔩 := by
  rw [xi_eq h.1 s, ((L3_holds g).2.2 𝔩).1]
  constructor
  · rintro ⟨h1, -⟩
    have h2 := Submodule.smul_mem (rs 𝔩) (2 : ℝ) h1
    rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h2
  · intro hY
    exact ⟨Submodule.smul_mem _ _ hY,
      Submodule.smul_mem _ _ (complexStructure_mul_mem_realSpan h hY (sliceRealPart_mem_anti h.1 s))⟩

def symmSlice (𝔩 : Lie g) (τ : Pt g) : Submodule ℂ (Pt g) where
  carrier := {s | s.IsSymm ∧ xi τ s ∈ cs 𝔩}
  add_mem' := by
    rintro s t ⟨hs, hs'⟩ ⟨ht, ht'⟩
    exact ⟨hs.add ht, by rw [xi_add]; exact add_mem hs' ht'⟩
  zero_mem' := ⟨isSymm_zero, by simp [xi]⟩
  smul_mem' := by
    rintro c s ⟨hs, hs'⟩
    exact ⟨hs.smul c, by rw [xi_smul]; exact Submodule.smul_mem _ c hs'⟩

theorem slice_eq (𝔩 : Lie g) (τ : Pt g) : slice 𝔩 τ = symmSlice 𝔩 τ :=
  Submodule.span_eq (symmSlice 𝔩 τ)

theorem sliceRealPart_ofReal_smul₂ (τ s : Pt g) (c : ℝ) : sliceRealPart τ ((c : ℂ) • s) = c • sliceRealPart τ s := by
  unfold sliceRealPart
  rw [xi_smul]
  ext i j
  simp
  ring

theorem sliceRealPart_add (τ s t : Pt g) : sliceRealPart τ (s + t) = sliceRealPart τ s + sliceRealPart τ t := by
  ext i j
  simp [sliceRealPart, xi_add]
  ring

theorem sliceRealPart_injective {τ : Pt g} (h : τ ∈ siegel g) {s t : Pt g} (hst : sliceRealPart τ s = sliceRealPart τ t) :
    s = t := by
  have e := sandwich τ s
  rw [hst, sandwich τ t] at e
  have hy : IsUnit ((τ.map im).map ofReal) := by
    exact h.2.isUnit.map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin g) (Fin g) ℝ →+* Matrix (Fin g) (Fin g) ℂ)
  have e2 := smul_right_injective (Pt g) (by norm_num : (4 : ℂ) ≠ 0) e
  exact (hy.mul_left_cancel (hy.mul_right_cancel e2)).symm

theorem finrank_anti {𝔩 : Lie g} {τ : Pt g} (h : Nor 𝔩 τ)
    (hex : ∀ Y ∈ anti τ, IsSymplecticLie Y → ∃ s : Pt g, s.IsSymm ∧ sliceRealPart τ s = Y) :
    Module.finrank ℝ ↥(rs 𝔩 ⊓ anti τ) = 2 * Module.finrank ℂ ↥(symmSlice 𝔩 τ) := by
  rw [← finrank_real_of_complex]
  let f : ↥(symmSlice 𝔩 τ) →ₗ[ℝ] ↥(rs 𝔩 ⊓ anti τ) :=
    { toFun := fun s => ⟨sliceRealPart τ s.1, (xi_mem_cs_iff h s.1).1 s.2.2, sliceRealPart_mem_anti h.1 s.1⟩
      map_add' := fun s t => Subtype.ext (sliceRealPart_add τ s.1 t.1)
      map_smul' := fun c s => Subtype.ext (sliceRealPart_ofReal_smul₂ τ s.1 c) }
  have hf : Function.Bijective f := by
    refine ⟨fun s t hst => Subtype.ext (sliceRealPart_injective h.1 (congrArg Subtype.val hst)), ?_⟩
    rintro ⟨Y, hY1, hY2⟩
    obtain ⟨s, hs, rfl⟩ := hex Y hY2 (isSymplecticLie_of_mem_rs₂ h.2.1 hY1)
    exact ⟨⟨s, hs, (xi_mem_cs_iff h s).2 hY1⟩, rfl⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq.symm

theorem slice_facts {τ₀ : Pt g} (𝔩 : Lie g) (h : Nor 𝔩 τ₀)
    (hex : ∀ Y ∈ anti τ₀, IsSymplecticLie Y → ∃ s : Pt g, s.IsSymm ∧ sliceRealPart τ₀ s = Y) :
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ sliceRealPart τ₀ s ∈ rs 𝔩) ∧
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ xi τ₀ s ∈ cs 𝔩) ∧
    Module.finrank ℂ (slice 𝔩 τ₀) = md 𝔩 τ₀ ∧
      Module.finrank ℝ ↥(rs 𝔩 ⊓ anti τ₀) = 2 * md 𝔩 τ₀ := by
  have hr := finrank_anti h hex
  refine ⟨fun s => ?_, fun s => ?_, ?_, ?_⟩
  · rw [slice_eq]; exact and_congr_right fun _ => xi_mem_cs_iff h s
  · rw [slice_eq]; exact Iff.rfl
  · rw [slice_eq]; unfold md; omega
  · unfold md; omega

end SiegelZilberPink.SliceRank
