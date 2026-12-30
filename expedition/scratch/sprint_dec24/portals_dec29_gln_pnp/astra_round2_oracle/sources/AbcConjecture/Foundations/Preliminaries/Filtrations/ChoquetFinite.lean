module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.StepIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Fil
variable {L : Type*} [RkLat L] {x : Fil L}

theorem choquet_ind {χ : L → ℝ} (h₀ : χ ⊥ = 0) (S : L) : choquet χ (ind S) = χ S := by
  have pos : ∫ a in Ioi (0 : ℝ), χ ((ind S).step a) = ∫ _ in Ioc (0 : ℝ) 1, χ S := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun a ha => ?_).trans (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_)
    · rw [ind_step_of_one_lt S (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]
    · rw [ind_step_of_mem S ha.1 ha.2]
  have neg : ∫ a in Iic (0 : ℝ), (χ ((ind S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [ind_step_of_nonpos S ha, sub_self]
  rw [choquet, pos, neg]
  simp

theorem choquet_mapVal {L' : Type*} [RkLat L'] (f : L →o L') (hv : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (χ : L' → ℝ) (x : Fil L) : choquet χ (mapVal f hv ht x) = choquet (fun S => χ (f S)) x := by
  simp only [choquet, mapVal_step, ht]

theorem finite_mapVal {L' : Type*} [RkLat L'] (f : L →o L') (hv : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (hx : (range x.step).Finite) : (range (mapVal f hv ht x).step).Finite :=
  (hx.image f).subset (range_subset_iff.2 fun a => mem_image_of_mem f (mem_range_self a))

variable (hx : (range x.step).Finite)
include hx

theorem integrableOn_comp_step (χ : L → ℝ) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun a => χ (x.step a)) s := by
  classical
  have split : (fun a => χ (x.step a)) = fun a => ∑ S ∈ hx.toFinset, (x.step ⁻¹' {S}).indicator (fun _ => χ S) a := by
    funext a
    rw [Finset.sum_eq_single (x.step a) (fun S _ hS => indicator_of_notMem (fun h => hS h.symm) _) (by simp),
      indicator_of_mem (by exact rfl)]
  rw [split]
  exact integrable_finsetSum _ fun S _ => (integrableOn_const hs).indicator
    (ordConnected_singleton.preimage_anti x.anti).measurableSet

theorem integrableOn_step_Ioi {χ : L → ℝ} (h₀ : χ ⊥ = 0) : IntegrableOn (fun a => χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := exists_within hx
  refine (integrableOn_comp_step hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero
    measurableSet_Ioi fun a ha => ?_
  rw [hR.high a (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]

theorem integrableOn_step_Iic (χ : L → ℝ) : IntegrableOn (fun a => χ (x.step a) - χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := exists_within hx
  refine (integrableOn_comp_step hx (fun S => χ S - χ ⊤) (s := Ioc (-(R : ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ha => ?_
  rw [hR.low a (not_lt.1 fun h => ha.2 ⟨h, ha.1⟩), sub_self]

theorem choquet_sub {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    choquet (fun S => χ S - ψ S) x = choquet χ x - choquet ψ x := by
  simp only [choquet, sub_sub_sub_comm (χ _) (ψ _) (χ ⊤)]
  rw [integral_sub (integrableOn_step_Ioi hx h₀) (integrableOn_step_Ioi hx h₀'),
    integral_sub (integrableOn_step_Iic hx χ) (integrableOn_step_Iic hx ψ)]
  ring

theorem choquet_finsetSum {ι : Type*} (s : Finset ι) {χ : ι → L → ℝ} (h₀ : ∀ i, χ i ⊥ = 0) :
    choquet (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, choquet (χ i) x := by
  simp only [choquet, ← Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [integral_finsetSum _ fun i _ => integrableOn_step_Ioi hx (h₀ i),
    integral_finsetSum _ fun i _ => integrableOn_step_Iic hx (χ i)]

theorem choquet_of_top {χ : L → ℝ} (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) : choquet χ x = ∫ a, χ (x.step a) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) (integrable_comp_step hx χ h₀ h₁), compl_Ioi, choquet]
  simp only [h₁, sub_zero]

theorem choquet_le_choquet {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : choquet χ x ≤ choquet ψ x := by
  rw [← sub_nonneg, ← choquet_sub hx h₀' h₀, choquet_of_top hx (by rw [h₀, h₀', sub_zero]) (by rw [h₁, sub_self])]
  exact integral_nonneg fun a => sub_nonneg.2 (le a)

end Fil
end AbcFoundations
