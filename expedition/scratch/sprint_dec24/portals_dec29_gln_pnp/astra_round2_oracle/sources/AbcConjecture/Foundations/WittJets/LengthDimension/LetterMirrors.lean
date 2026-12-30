module

public import AbcConjecture.Foundations.WittJets.LengthDimension.PsiMap
import AbcConjecture.Foundations.WittJets.LengthDimension.MirrorLengths.CountsVolumes

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace BlockActionData
variable (S : BlockActionData dep)
theorem letterT_mem (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.X.O S.P ≤ S.letterT z T θ ∧ S.letterT z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.O_le_M⟩
theorem letterC_mem (ω : ι → ℝ≥0) (γ : ℝ) : S.X.O S.P ≤ S.letterC ω γ ∧ S.letterC ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.O_le_M⟩
theorem col_le_circ {t C₀} (h : S.Gen t C₀) (φ : WittPolynomials.O (PrimeFieldClosure₂ S.p) dep) {Z : S.Ω.Sub Unit} (hZ : S.X.O S.P ≤ Z)
    (hφ : (S.cell t).mapEnd (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.cell t).col (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.circ t Z := by
  set v := S.h.bas.equivFun (S.h.π S.P.N φ)
  have same : S.h.π S.P.N (∑ a, v a • MvPolynomial.monomial a.1 1) = S.h.π S.P.N φ := by
    simp only [map_sum, map_smul, ← S.h.bas_eq]
    exact S.h.bas.sum_equivFun _
  have far : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ MirrorLengths.into S t (S.m.lift (S.X.O S.P)) := by
    refine MirrorLengths.far_le_into h ((S.h.dist.ker _ S.N_le_p).le ?_)
    rw [LinearMap.mem_ker, map_sub, same, sub_self]
  have far' : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ MirrorLengths.into S t (S.m.lift Z) := le_trans far (S.m.mono hZ)
  exact MirrorLengths.col_le_circ_of_mem (((MirrorLengths.into S t (S.m.lift Z)).sub_mem_iff_right hφ).1 far')
private theorem tensorGeneratorCell_map_le_circ {t C₀} (h : S.Gen t C₀) {U : Submodule (PrimeFieldClosure₂ S.p) (WittPolynomials.O (PrimeFieldClosure₂ S.p) dep)}
    {Z : S.Ω.Sub Unit} (hZ : S.X.O S.P ≤ Z) (hU : U ≤ MirrorLengths.into S t (S.m.lift Z)) :
    S.mt t (U.map (S.h.π S.P.N)) ≤ S.circ t Z := by
  refine tens_le.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.col_le_circ h φ hZ (hU hφ)
theorem tensorGeneratorCell_mirrorT_le_circ_letterT {t C₀} (h : S.Gen t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.mt t (S.mirrorT z T (θ - 3 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ)) ≤ S.circ t (S.letterT z T θ) := by
  rw [mirrorT, ← S.h.dist.fat _ S.N_le_p]
  exact S.tensorGeneratorCell_map_le_circ h (S.letterT_mem z T θ).1 (MirrorLengths.map_mulLeft_le_into_letterT h z T θ)
theorem tensorGeneratorCell_mirrorC_le_circ_letterC {t C₀} (h : S.Gen t C₀) (ω : ι → ℝ≥0) (γ : ℝ) : S.mt t (S.mirrorC ω γ) ≤ S.circ t (S.letterC ω γ) := by
  rw [mirrorC, ← S.h.dist.far _ S.N_le_p _ fun l => (ω l).coe_nonneg]
  exact S.tensorGeneratorCell_map_le_circ h (S.letterC_mem ω γ).1 (MirrorLengths.farC_le_into_lift h ω γ)
theorem length_letterT_sub_le (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : lg (S.letterT z T θ) - lg (S.X.O S.P) ≤ (gl (blockOrder₂ dep) S.κ).real
    (S.P.cylinderX₂ (Reg (fun β => chi (above dep T) β) (θ + Fintype.card (WittPolynomials.Var dep) * S.P.Δ) S.P.N)) :=
  MirrorLengths.length_letterT_sub_le_measure_levelCylinder S.X S.P (by linarith [S.Δ_ge]) _ _ θ
theorem length_letterC_sub_le (ω : ι → ℝ≥0) (γ : ℝ) : lg (S.letterC ω γ) - lg (S.X.O S.P) ≤
    S.X.l0 S.P - (gl (blockOrder₂ dep) S.κ).real (S.P.cylinderX₂ (Reg (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  MirrorLengths.length_letterC_sub_le_l0_sub_measure S.X S.P _ γ
end BlockActionData
theorem letter_t (dep : ι → ℕ) (C₀ : ℝ) : HoldsUniformly dep fun S C => ∀ t, S.Gen t C₀ → ∀ z T θ, (above dep T).Nonempty →
    ValLat.d1 (S.circ t (S.letterT z T θ)) (S.mt t (S.mirrorT z T θ)) ≤ C * S.P.ε * S.X.l0 S.P := by
  obtain ⟨C₁, ε₀, hC₁, hε₀, circ⟩ := abs_length_circ_sub_le dep C₀
  obtain ⟨C₂, hC₂, layer⟩ := MirrorLengths.exists_layer dep
  obtain ⟨C₃, hC₃, count⟩ := MirrorLengths.exists_cnt_le dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WittPolynomials.Var dep) + C₂ + C₃ + 4 * |C₀|, ε₀, by positivity, hε₀,
    fun S hε t h z T θ hT => ?_⟩
  have hτ := MirrorLengths.wt_chi hT
  have wide : (Fintype.card (WittPolynomials.Var dep) : ℝ) * 1 ≤ Fintype.card (WittPolynomials.Var dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.Δ_ge]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WittPolynomials.Var dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ with hθ'
  have below := S.tensorGeneratorCell_mirrorT_le_circ_letterT h z T θ
  have below' := MirrorLengths.tensorGeneratorCell_mono S t (MirrorLengths.mirrorT_mono S z T (show θ' ≤ θ by linarith))
  have tri := ValLat.d1_triangle (S.circ t (S.letterT z T θ)) (S.mt t (S.mirrorT z T θ')) (S.mt t (S.mirrorT z T θ))
  rw [ValLat.d1_comm _ (S.mt t (S.mirrorT z T θ')), ValLat.d1_of_le below, ValLat.d1_of_le below'] at tri
  simp only [val_eq_length, MirrorLengths.length_mt_eq_finrank_mul_cell, MirrorLengths.finrank_mirrorT] at tri
  have len := (abs_le.1 (circ S hε t h _ (S.letterT_mem z T θ).1 (S.letterT_mem z T θ).2)).2
  have letter := S.length_letterT_sub_le z T θ
  have flat := (abs_le.1 (MirrorLengths.gl_near S (fun β => chi (above dep T) β) (θ + Fintype.card (WittPolynomials.Var dep) * S.P.Δ))).2
  have cut := (MirrorLengths.regionVolume_mono S _ (c := θ + Fintype.card (WittPolynomials.Var dep) * S.P.Δ) (N₁ := S.P.N) (by linarith)
    (by linarith)).trans (layer S _ θ' hτ)
  have low := MirrorLengths.regionVolume_le_count_mul_length h hτ θ'
  have high := count S t h _ θ θ' hτ (by linarith)
  linarith
theorem letter_c (dep : ι → ℕ) (C₀ : ℝ) : HoldsUniformly dep fun S C => ∀ t, S.Gen t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WittPolynomials.Var dep, 1 / 2 ≤ ω β.1.1) →
    ValLat.d1 (S.circ t (S.letterC ω γ)) (S.mt t (S.mirrorC ω γ)) ≤ C * S.P.ε * S.X.l0 S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, circ⟩ := abs_length_circ_sub_le dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, all⟩ := total dep C₀
  obtain ⟨C₃, hC₃, count⟩ := MirrorLengths.exists_cnt_le dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WittPolynomials.Var dep) + C₂ + C₃, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂,
    fun S hε t h ω γ hω half => ?_⟩
  have hτ : MirrorLengths.IsAdmissibleWeight₂ fun β : WittPolynomials.Var dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, half.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (WittPolynomials.Var dep) : ℝ) * 1 ≤ Fintype.card (WittPolynomials.Var dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.Δ_ge]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (WittPolynomials.Var dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨half.choose⟩)
  rw [ValLat.d1_comm, ValLat.d1_of_le (S.tensorGeneratorCell_mirrorC_le_circ_letterC h ω γ), val_eq_length, val_eq_length, MirrorLengths.length_mt_eq_finrank_mul_cell]
  have len := (abs_le.1 (circ S (hε.trans (min_le_left _ _)) t h _ (S.letterC_mem ω γ).1 (S.letterC_mem ω γ).2)).2
  have letter := S.length_letterC_sub_le ω γ
  have flat := (abs_le.1 (MirrorLengths.gl_near S (fun β => ω β.1.1) (γ - 1))).1
  have whole := (abs_le.1 (all S (hε.trans (min_le_right _ _)) t h)).1
  have dim := mul_le_mul_of_nonneg_right (MirrorLengths.card_le_finrank_mirrorC S ω γ) (RkLat.val_nonneg (S.cell t))
  have high := count S t h _ γ (γ - 1) hτ (by linarith)
  rw [val_eq_length] at dim
  linarith

end AbcFoundations.WittJets.AutomorphicFormDictionary
