module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.Defs
public import AbcConjecture.Foundations.HarderNarasimhan.SteinbergRelations.Blocks

@[expose] public section

noncomputable section
namespace AbcFoundations.JetTheory
open HCone Matrix
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem coe_lineMatrix_infty : (lineTransportMatrix (K := K) OnePoint.infty).1 = !![0, -1; 1, 0] := rfl

theorem coe_lineMatrix_coe (a : K) : (lineTransportMatrix (a : OnePoint K)).1 = !![1, 0; a, 1] := rfl

theorem lineMatrix_infty : lineTransportMatrix (K := K) OnePoint.infty = weyl lowerM upperM 1 := by
  refine Subtype.ext ?_
  simp only [coe_lineMatrix_infty, weyl, Matrix.SpecialLinearGroup.coe_mul]
  simp [lowerM, upperM]

theorem lineMatrix_inv_mul_apply_eq_zero (g : SpecialLinearGroup (Fin 2) K) : ((lineTransportMatrix (ratio (g 0 0) (g 1 0)))⁻¹ * g) 1 0 = 0 := by
  unfold ratio
  split_ifs with h <;>
    simp [coe_lineMatrix_infty, coe_lineMatrix_coe, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h]

theorem exists_two_lines {s s' : OnePoint K} (h : s ≠ s') :
    ∃ g : SpecialLinearGroup (Fin 2) K, ratio (g 0 0) (g 1 0) = s ∧ ratio (g 0 1) (g 1 1) = s' := by
  induction s using OnePoint.rec with
  | infty =>
    induction s' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => exact ⟨⟨!![0, -1; 1, -b], by simp [det_fin_two]⟩, by simp [ratio], by simp [ratio]⟩
  | coe a =>
    induction s' using OnePoint.rec with
    | infty => exact ⟨lowerM a, by simp [ratio, lowerM], by simp [ratio, lowerM]⟩
    | coe b =>
      have hab : b - a ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      refine ⟨⟨!![1, (b - a)⁻¹; a, (b - a)⁻¹ * b], ?_⟩, by simp [ratio], ?_⟩
      · rw [det_fin_two_of]
        field_simp
      · simp [ratio, hab, mul_right_comm _ b]

theorem automorphism_apply_zero (u : M.toPP.defEndˣ) : autFiltration u (0 : M.F) = 0 := autFiltration_eq_of_stable fun a => by
  rw [Fil.zero_step]
  split_ifs
  exacts [Stab.top _, Stab.bot _]

theorem automorphism_ind_of_stab {u : M.toPP.defEndˣ} {T : M.Sub Unit} (h : Stab u.1 T) : autFiltration u (Fil.ind T) = Fil.ind T :=
  autFiltration_eq_of_stable fun a => by
    rw [Fil.ind_step]
    split_ifs
    exacts [Stab.top _, h, Stab.bot _]

theorem opp_automorphism (u : M.toPP.defEndˣ) {x x' : M.F} (h : Fil.Opp x x') : Fil.Opp (autFiltration u x) (autFiltration u x') := by
  rw [Fil.Opp, ← autFiltration_box, h, automorphism_apply_zero]

theorem keepsSub_automorphism {u : M.toPP.defEndˣ} {x x' : M.F} {T : M.Sub Unit} (hT : Stab u.1 T)
    (h : Fil.KeepsSub x x' T) : Fil.KeepsSub (autFiltration u x) (autFiltration u x') T := by
  rwa [Fil.KeepsSub, ← automorphism_ind_of_stab hT, inner_autF_autF, inner_autF_autF]
end AbcFoundations.JetTheory
