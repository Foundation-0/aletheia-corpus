/- Reading edition
Collects modular lattice inequalities, additivity and subtraction rules for subobject
relations, exponential shift identities, an approximation criterion, and nonnegativity and
right-continuity of the Gaussian tail function.
-/

module

public import P.Auxiliary.G.GaussianTensorRankFormulasPart2
public import P.Auxiliary.A.AsymptoticRelationalDefect

@[expose] public section

open Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GaussianRayModels
open ProbabilityTheory MeasureTheory

section lattice
variable {L : Type*} [Lattice L] [IsModularLattice L] {U V K T : L}

theorem sup_inf_inter_le_inf_sup : (U ⊔ K ⊓ T) ⊓ T ≤ U ⊓ T ⊔ K := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right]
  exact sup_le (le_sup_of_le_right inf_le_left) le_sup_left

theorem inf_sup_le_inf_sup_of_inf_le (h : K ⊓ (U ⊔ V) ≤ T) : (U ⊔ K) ⊓ (V ⊓ T ⊔ K) ≤ U ⊓ T ⊔ K := by
  rw [inf_comm, sup_comm (V ⊓ T), sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_sup_right (le_trans ?_ (sup_le_sup_left (inf_le_left (b := U ⊔ V)) _))
  calc V ⊓ T ⊓ (U ⊔ K) ≤ (U ⊔ K) ⊓ (U ⊔ V) ⊓ T :=
        le_inf (le_inf inf_le_right (inf_le_left.trans (inf_le_left.trans le_sup_right)))
          (inf_le_left.trans inf_le_right)
    _ = U ⊓ T ⊔ K ⊓ (U ⊔ V) := by
        rw [sup_inf_assoc_of_le _ le_sup_left, sup_comm U]
        exact (sup_inf_assoc_of_le _ h).trans (sup_comm _ _)
end lattice

section len
variable (M : MeasuredSystem.{0} ℚ) {X Y K T : M.toSubmoduleModel.Sub Unit}

theorem rel_le_sub_of_chain (hK : K ≤ X) (hX : X ≤ Y) {s t : ℝ} (hY : M.rel Y K ≤ ENNReal.ofReal s)
    (ht : 0 ≤ t) (hX' : M.rel X K = ENNReal.ofReal t) :
    M.rel Y X ≤ ENNReal.ofReal (s - t) := by
  have e := M.rel_add hK hX
  rw [hX'] at e
  rw [ENNReal.ofReal_sub _ ht]
  exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top (by rwa [← e])

theorem rel_eq_add_rel_inf (h : K ⊓ X ≤ T) : M.rel X K = M.rel X T + M.rel (X ⊓ T) K := by
  rw [← M.rel_refl X K, M.rel_add (le_inf inf_le_left ((inf_comm X K).trans_le h)) inf_le_left,
    M.rel_refl, M.rel_eq_of_inf_eq (by simp [inf_left_comm, inf_comm] : X ⊓ T ⊓ (X ⊓ K) = X ⊓ T ⊓ K)]
end len

theorem one_nonneg {C R : Type} (r : TaggedMatrixRank C R) (τ : Tag R) (u : Tag C) : 0 ≤ r.one2 τ u :=
  NNReal.coe_nonneg _

theorem one_eq_exp_mul_of_eigen {C R : Type} {r : TaggedMatrixRank C R} (hs : r.IsEigen) (τ : R) (u : C) (c d : ℝ) :
    r.one2 ⟨τ, d⟩ ⟨u, c⟩ = Real.exp (c - d) * r.one2 ⟨τ, 0⟩ ⟨u, 0⟩ := by
  have e : ∀ {D : Type} (w : D) (x : ℝ),
      (fun _ : Unit => (⟨w, x⟩ : Tag D)) = Tag.up x ∘ fun _ => ⟨w, 0⟩ :=
    fun _ x => funext fun _ => Tag.ext rfl (zero_add x).symm
  simp only [OrderedMatrixRank.one2]
  rw [e u c, hs.col, e τ d, hs.row, sub_eq_add_neg, Real.exp_add]
  ring

theorem controlled_approx_of_exp_decay {C R : Type} {r : TaggedMatrixRank C R} (ρ : RankRealization r) {u : ℝ → Tag C}
    {τ : ℝ → Tag R} {c δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y ≥ (0 : ℝ), r.one2 (τ y) (u y) ≤ Real.exp (c - y * δ)) :
    ρ.M.ControlledApprox atTop (fun y => ρ.U (u y)) fun y => ρ.K (τ y) := by
  have hf : Tendsto (fun y : ℝ => c - y * δ) atTop atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left _ c
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hδ))
  refine MeasuredSystem.ControlledApprox.of_eventually_le_tendsto_zero (f := fun y => ENNReal.ofReal (Real.exp (c - y * δ))) ?_ ?_
  · simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hf)
  · filter_upwards [eventually_ge_atTop 0] with y hy
    exact (ρ.rel_U_K_eq_one _ _).trans_le (ENNReal.ofReal_le_ofReal (h y hy))

theorem gaussian_tail_nonneg (σ b : ℝ) : 0 ≤ gaussianTail σ b :=
  measureReal_nonneg

theorem tendsto_gaussian_tail_right {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (gaussianTail σ) (𝓝[>] b) (𝓝 (gaussianTail σ b)) := by
  have hc : gaussianTail σ = fun x => 1 - cdf (gaussianReal 0 1) (x / σ) := by
    ext x
    have hs : {z : ℝ | x ≤ σ * z} = (Iio (x / σ))ᶜ := by
      ext z; simp [div_le_iff₀ hσ, mul_comm]
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    rw [gaussianTail, hs, probReal_compl_eq_one_sub measurableSet_Iio, cdf_eq_real,
      measureReal_congr Iio_ae_eq_Iic]
  have := ((cdf (gaussianReal 0 1)).right_continuous (b / σ)).comp (x := b) (s := Ioi b)
    (continuous_id.div_const σ).continuousWithinAt
    fun x (hx : b < x) => div_le_div_of_nonneg_right hx.le hσ.le
  rw [hc]
  exact tendsto_const_nhds.sub this.tendsto

end AuxiliaryTheory.PlanarValuation.GaussianRayModels
