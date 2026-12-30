module

public import AbcConjecture.Foundations.HadamardValuedLattices.LovaszExtension.MonotoneJointLaws
public import AbcConjecture.Foundations.HadamardValuedLattices.LovaszExtension.ChoquetSuperadditivity
public import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Inequalities

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.Fil.LovaszExtension
variable {L : Type*} [RkLat L]

def filtrationProduct (x y : Fil L) : ℝ := ∫ p, p.1 * p.2 ∂law2 x y

private theorem integrable_fst (x y : Fil L) : Integrable (fun p : ℝ × ℝ => p.1) (law2 x y) :=
  (memLp_fst x y).integrable one_le_two

private theorem integrable_mul (x y : Fil L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (law2 x y) :=
  (memLp_fst x y).integrable_mul (memLp_snd x y)

theorem lawProduct_ind_iSup (z x : Fil L) {U : Set ℝ} (hU : IsUpperSet U) :
    filtrationProduct z (ind (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂law2 z x := by
  have law := jointLaw_comp _ _ lev_id (lev_indicator hU) z x
  rw [comp_id] at law
  have meas : Measurable fun p : ℝ × ℝ => (id p.1, U.indicator (1 : ℝ → ℝ) p.2) :=
    measurable_fst.prodMk ((lev_indicator hU).mono.measurable.comp measurable_snd)
  rw [filtrationProduct, ind_iSup x hU, law, integral_map meas.aemeasurable (by fun_prop)]
  rfl

theorem lawProduct_ind_step (z x : Fil L) (a : ℝ) :
    filtrationProduct z (ind (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂law2 z x := by
  rw [← iSup_step_Ici, lawProduct_ind_iSup z x (isUpperSet_Ici a)]
  simp only [indicator_apply, mem_Ici, Pi.one_apply]

theorem lawProduct_ind_top (z x : Fil L) : filtrationProduct z (ind ⊤) = ∫ p, p.1 ∂law2 z x := by
  simpa [x.top] using lawProduct_ind_iSup z x isUpperSet_univ

theorem lawProduct_eq_choquet (z x : Fil L) : filtrationProduct z x = choquet (fun S => filtrationProduct z (ind S)) x := by
  simp only [choquet, lawProduct_ind_step, lawProduct_ind_top z x]
  rw [integral_Ioi_add_Iic (integrable_layer measurable_snd measurable_fst (integrable_fst z x) (integrable_mul z x)),
    integral_layer measurable_snd measurable_fst (integrable_fst z x) (integrable_mul z x), filtrationProduct]

private theorem layer_ind (z : Fil L) (S : L) (a : ℝ) :
    ((∫ p, (if 1 ≤ p.2 then 1 else 0) * (if a ≤ p.1 then 1 else 0) ∂law2 z (ind S)) -
      if a ≤ 0 then ∫ p, (if 1 ≤ p.2 then 1 else 0) ∂law2 z (ind S) else 0) =
    val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
  have one : (ind S).step 1 = S := ind_step_of_mem S one_pos le_rfl
  congr 1
  · rw [← one, ← jointLaw_Ici_prod_Ici, one, ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h : a ≤ p.1 <;> by_cases h' : 1 ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]
  · congr 1
    rw [← one, ← jointLaw_univ_prod_Ici z, one, ← integral_indicator_one (MeasurableSet.univ.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h' : 1 ≤ p.2 <;> simp [indicator, h']

theorem lawProduct_ind_eq_integral_val (z : Fil L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      filtrationProduct z (ind S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have meas : Measurable fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0 :=
    Measurable.ite hs measurable_const measurable_const
  have int : Integrable (fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0) (law2 z (ind S)) :=
    (integrable_const (1 : ℝ)).indicator hs
  have int' : Integrable (fun p : ℝ × ℝ => (if 1 ≤ p.2 then (1 : ℝ) else 0) * p.1) (law2 z (ind S)) :=
    ((integrable_fst z (ind S)).indicator hs).congr (.of_forall fun p => by simp [indicator])
  simp only [← layer_ind]
  refine ⟨integrable_layer measurable_fst meas int int', ?_⟩
  rw [integral_layer measurable_fst meas int int']
  simpa only [ind_step_of_mem S one_pos le_rfl, mul_comm] using lawProduct_ind_step z (ind S) 1

theorem lawProduct_ind_bot (z : Fil L) : filtrationProduct z (ind ⊥) = 0 := by
  simp [(lawProduct_ind_eq_integral_val z ⊥).2, RkLat.val_bot]

theorem lawProduct_ind_supermodular (z : Fil L) (S T : L) :
    filtrationProduct z (ind S) + filtrationProduct z (ind T) ≤ filtrationProduct z (ind (S ⊔ T)) + filtrationProduct z (ind (S ⊓ T)) := by
  simp only [(lawProduct_ind_eq_integral_val z _).2]
  rw [← integral_add (lawProduct_ind_eq_integral_val z _).1 (lawProduct_ind_eq_integral_val z _).1,
    ← integral_add (lawProduct_ind_eq_integral_val z _).1 (lawProduct_ind_eq_integral_val z _).1]
  refine integral_mono ((lawProduct_ind_eq_integral_val z _).1.add (lawProduct_ind_eq_integral_val z _).1)
    ((lawProduct_ind_eq_integral_val z _).1.add (lawProduct_ind_eq_integral_val z _).1) fun a => ?_
  have h₁ := ValLat.val_inf_supermodular (z.step a) S T
  have h₂ := ValLat.modular S T
  dsimp only
  split_ifs <;> linarith

theorem lawProduct_add_le_sum (z : Fil L) {x y : Fil L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    filtrationProduct z x + filtrationProduct z y ≤ filtrationProduct z (sum x y) := by
  rw [lawProduct_eq_choquet z x, lawProduct_eq_choquet z y, lawProduct_eq_choquet z (sum x y)]
  exact choquet_sum _ ⊤ (lawProduct_ind_bot z) (fun S _ T _ => lawProduct_ind_supermodular z S T) hx hy (fun _ => trivial)
    fun _ => trivial

end AbcFoundations.Fil.LovaszExtension
