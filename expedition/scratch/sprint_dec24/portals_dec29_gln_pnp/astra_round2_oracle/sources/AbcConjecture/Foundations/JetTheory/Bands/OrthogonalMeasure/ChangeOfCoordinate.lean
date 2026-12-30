module

public import AbcConjecture.Foundations.JetTheory.Bands.OrthogonalMeasure.InverseIntegral
public import AbcConjecture.Foundations.JetTheory.Bands.BandSystem

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.OrthogonalMeasure
open HCone Hadamard Member IntervalCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M}

def wrap (p : ℕ) (x : ℝ) : ℝ := if x < p then x else x / p
omit [Fact p.Prime] in
theorem measurable_wrap_coordinate : Measurable (wrap p) :=
  Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)
omit [Fact p.Prime] in
theorem wrap_mem {lo x : ℝ} (h₁ : 1 < lo) (h₂ : lo < p) (hx : x ∈ Icc lo (p * lo)) : wrap p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold wrap
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), ((div_le_iff₀' hp).2 hx.2).trans_lt h₂⟩
def pull (γ : BoundedBorelProfile (p := p)) (x : ℝ) : ℝ := γ.1 (wrap p x) * x⁻¹

namespace Spec
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : Member a} {lo : ℝ} (S : Spec X lo)
def m : Measure ℝ := (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal).map (wrap p)
theorem integral_m (γ γ' : BoundedBorelProfile (p := p)) :
    ∫ x, pull γ x * pull γ' x ∂S.n = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂S.m := by
  have hm : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [m, integral_map measurable_wrap_coordinate.aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (by fun_prop)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [pull, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring
theorem unstable_ind [IsAlgClosed K] (hM : M.mass = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).Unstable := by
  have a₁ : Adm S.n fun _ => 1 := .const zero_le_one
  refine Unstable.part hM (S.J.isSum (a₁.indicator hA) (a₁.indicator hA.compl) a₁
    (.of_forall fun x => (indicator_self_add_compl_apply A (fun _ => 1) x).symm)) ?_ S.unstable₂
  rw [S.J.ip (a₁.indicator hA) (a₁.indicator hA.compl)]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem adm_pull (γ : BoundedBorelProfile (p := p)) : Adm S.n (pull γ) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine .of_bound ((γ.2.1.comp measurable_wrap_coordinate).coe_nnreal_real.mul measurable_inv) C (S.supp.mono fun x hx => ?_)
  have hx1 : 1 ≤ x := h₁.le.trans hx.1
  have hx0 : 0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx1)
  have hγ : (γ.1 (wrap p x) : ℝ) ≤ C := hC ⟨_, wrap_mem h₁ h₂ hx, rfl⟩
  exact ⟨mul_nonneg (γ.1 _).2 hx0, (mul_le_of_le_one_right (γ.1 _).2 (inv_le_one_of_one_le₀ hx1)).trans hγ⟩

theorem unstable_pull [IsAlgClosed K] (hM : M.mass = 1) (I : Set ℝ) (γ : BoundedBorelProfile (p := p))
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) : (S.J.I (pull γ)).Unstable := by
  have hp : (0 : ℝ) < p := by linarith
  have a₁ : Adm S.n fun _ => 1 := .const zero_le_one
  let T := {x | γ.1 (wrap p x) ≠ 0}
  have hT : MeasurableSet T := (γ.2.1.comp measurable_wrap_coordinate) (measurableSet_singleton 0).compl
  have hA : MeasurableSet (T ∩ Iio (p : ℝ)) := hT.inter measurableSet_Iio
  have hB : MeasurableSet (T ∩ Ici (p : ℝ)) := hT.inter measurableSet_Ici
  have aB := (a₁.indicator hB).smul ((p : ℝ≥0) ^ (-1 : ℤ))
  refine Unstable.sum hM (S.J.isSum (a₁.indicator hA) aB (S.adm_pull h₁ h₂ γ) ?_) ?_ (S.unstable_ind hM hA)
    (((S.unstable_ind hM hB).zpow_smul hM (-1)).congr hM
      (eqv_symm (S.J.eqv_smul _ (a₁.indicator hB) aB (.of_forall fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    by_cases hxT : x ∈ T
    · have hw : (γ.1 (wrap p x) : ℝ) = wrap p x := by
        have hI : wrap p x ∈ I := mem_of_indicator_ne_zero (h _ ▸ show γ.1 (wrap p x) ≠ 0 from hxT)
        rw [h, indicator_of_mem hI, Real.coe_toNNReal _ (zero_le_one.trans (wrap_mem h₁ h₂ hx).1)]
      rw [pull, hw, wrap]
      by_cases hxp : x < p
      · simp [hxT, hxp, hx0]
      · simp only [hxp, ite_false, mem_inter_iff, hxT, mem_Iio, and_false, not_false_eq_true, indicator_of_notMem,
          mem_Ici, not_lt.1 hxp, and_self, indicator_of_mem, zpow_neg, zpow_one, NNReal.coe_inv, NNReal.coe_natCast]
        field_simp
        ring
    · have h0 : γ.1 (wrap p x) = 0 := not_not.1 hxT
      simp [pull, hxT, h0]
  · rw [S.J.ip (a₁.indicator hA) aB]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    by_cases hx : x < p <;> simp [hx]

include S in
theorem bands [IsAlgClosed K] (hM : M.mass = 1) : Nonempty (BandSystem X) := by
  have hlo : 0 < lo := zero_lt_one.trans h₁
  have hz := S.adm_inv hlo
  have hγ := S.adm_pull h₁ h₂
  have hfin : IsFiniteMeasure (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal) :=
    isFiniteMeasure_withDensity_ofReal (hz.integrable_mul hz).hasFiniteIntegral
  refine ⟨{ m := S.m
            fin := by unfold m; infer_instance
            supp := ?_
            prof := fun γ => S.J.I (pull γ)
            add := fun γ γ' γ'' h => S.J.isSum (hγ _) (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, add_mul])
            smul := fun c γ γ' h => S.J.eqv_smul c (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, mul_assoc])
            ip_eq := fun γ γ' => (S.J.ip (hγ _) (hγ _)).trans (S.integral_m γ γ')
            one := eqv_trans (S.J.eqv hz (hγ _) (.of_forall fun x => by simp [pull, BoundedBorelProfile.const])) (S.inv_eqv hlo)
            unstable := S.unstable_pull h₁ h₂ hM }⟩
  rw [m, Measure.map_apply measurable_wrap_coordinate measurableSet_Ico.compl]
  exact withDensity_absolutelyContinuous _ _ (S.supp.mono fun x hx => wrap_mem h₁ h₂ hx)
end Spec

end AbcFoundations.JetTheory.OrthogonalMeasure
