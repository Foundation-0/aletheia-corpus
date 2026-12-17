/- Reading edition
Expands the logarithm of a cyclic product weight into power, node-gap and coordinate
terms, then bounds a weighted lower term by a ρ-scaled logarithm plus a τ error.
-/

module

public import P.Zeta.F.FiniteDistributionNodeBasics
public import P.Zeta.R.RowTorsionTelescopingIdentity
public import P.Zeta.L.LocalPairingSumsAndTranslatedGramBounds
public import P.Zeta.C.CoprimeFiberWeightBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.LogBound

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone ZetaTheory.Probabilistic

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem log_cyclicWeight_eq {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : ℕ) :
    Real.log (F.pivotScale a c n) = ((2 * n + 1 - n / k : ℕ) : ℝ) * Real.log a +
      ∑ m ∈ (Finset.range n).filter (fun m => F.cyclicNodeIndex c m ≠ F.cyclicNodeIndex c n),
        Real.log |((F.node (F.cyclicNodeIndex c n) - F.node (F.cyclicNodeIndex c m) : ℤ) : ℝ)| -
      ((2 * F.radius8 : ℕ) : ℝ) * ∑ v, Real.log |((F.u a (F.cyclicNodeIndex c n) v : ℤ) : ℝ)| := by
  have hne1 : ∀ m ∈ (Finset.range n).filter (fun m => F.cyclicNodeIndex c m ≠ F.cyclicNodeIndex c n),
      |((F.node (F.cyclicNodeIndex c n) - F.node (F.cyclicNodeIndex c m) : ℤ) : ℝ)| ≠ 0 := fun m hm => by
    have h := (Finset.mem_filter.1 hm).2
    have : F.node (F.cyclicNodeIndex c n) ≠ F.node (F.cyclicNodeIndex c m) := fun e => h (F.inj e).symm
    exact abs_ne_zero.2 (Int.cast_ne_zero.2 (sub_ne_zero.2 this))
  have hne2 : ∀ v, |((F.u a (F.cyclicNodeIndex c n) v : ℤ) : ℝ)| ≠ 0 := fun v =>
    abs_ne_zero.2 (Int.cast_ne_zero.2 (hu _ v))
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold UniformNodeData.pivotScale
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ ha0) (Finset.prod_ne_zero_iff.2 hne1))
      (Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (hne2 v)),
    Real.log_mul (pow_ne_zero _ ha0) (Finset.prod_ne_zero_iff.2 hne1), Real.log_pow,
    Real.log_prod hne1, Real.log_prod (fun v _ => zpow_ne_zero _ (hne2 v))]
  simp only [Real.log_zpow, Finset.mul_sum]
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem weighted_log_weight_le (d : DegreeTheory A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.radius8))) :
    ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho2 (k * (2 * F.radius8) - n) * Real.log a +
        F.E.rho2 (k * (2 * F.radius8) - n) * ∑ m ∈ (Finset.range n).filter (fun m => F.cyclicNodeIndex c m ≠ F.cyclicNodeIndex c n),
          Real.log |((F.node (F.cyclicNodeIndex c n) - F.node (F.cyclicNodeIndex c m) : ℤ) : ℝ)| -
        ∑ v, Real.log |((F.u a (F.cyclicNodeIndex c n) v : ℤ) : ℝ)| * F.nodeContribution v n ≤
      F.E.rho2 (k * (2 * F.radius8) - n) * Real.log (F.pivotScale a c n) +
        A.tau2 (evalRow (F.point2 a (F.cyclicNodeIndex c n)) (k * (2 * F.radius8) - n)) (F.E.sectionSubmodule (k * (2 * F.radius8) - n)) := by
  have he1 : 1 ≤ k * (2 * F.radius8) - (n : ℕ) := by have := n.2; omega
  have hIndexLe : k * (2 * F.radius8) - (n : ℕ) ≤ 2 * F.E.degree2 :=
    calc k * (2 * F.radius8) - (n : ℕ) ≤ k * (2 * F.radius8) := Nat.sub_le _ _
      _ = 2 * F.E.degree2 := by rw [total_radius_eq_card_mul_radius]; ring
  obtain ⟨cc, hc1, -, hc3⟩ := exists_weights_local_bounds d F.E (pointToModel_isCoprime F a (F.cyclicNodeIndex c n))
    (isAdapted_scaled_node F ha hu (F.cyclicNodeIndex c n)) he1 hIndexLe
  have hρ : (F.E.generatedFamily (k * (2 * F.radius8) - n)).growthRate = F.E.rho2 (k * (2 * F.radius8) - n) :=
    F.E.toData2.growthRate_generatedFamily _
  have hlu : ∀ v, 0 ≤ Real.log |((F.u a (F.cyclicNodeIndex c n) v : ℤ) : ℝ)| := fun v =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (hu _ v))
  have hCcLower : ∀ v, ((2 * F.radius8 : ℕ) : ℝ) * F.E.rho2 (k * (2 * F.radius8) - n) - F.nodeContribution v n ≤ cc v := fun v => by
    have h := hc1 v
    rw [F.radius_eq v, hρ] at h
    simp only [UniformNodeData.nodeContribution]
    rw [hρ]
    push_cast
    linarith
  have hsum : ∑ v, Real.log |((F.u a (F.cyclicNodeIndex c n) v : ℤ) : ℝ)| *
      (((2 * F.radius8 : ℕ) : ℝ) * F.E.rho2 (k * (2 * F.radius8) - n) - F.nodeContribution v n) ≤
      A.tau2 (evalRow (F.point2 a (F.cyclicNodeIndex c n)) (k * (2 * F.radius8) - n)) (F.E.sectionSubmodule (k * (2 * F.radius8) - n)) := by
    refine le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hCcLower v) (hlu v)) ?_
    simpa only [model_u_pointToModel_eq] using hc3
  have hsplit : ∑ v, Real.log |((F.u a (F.cyclicNodeIndex c n) v : ℤ) : ℝ)| *
      (((2 * F.radius8 : ℕ) : ℝ) * F.E.rho2 (k * (2 * F.radius8) - n) - F.nodeContribution v n) =
      ((2 * F.radius8 : ℕ) : ℝ) * F.E.rho2 (k * (2 * F.radius8) - n) * ∑ v, Real.log |((F.u a (F.cyclicNodeIndex c n) v : ℤ) : ℝ)| -
        ∑ v, Real.log |((F.u a (F.cyclicNodeIndex c n) v : ℤ) : ℝ)| * F.nodeContribution v n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [log_cyclicWeight_eq F ha hu c n]
  rw [hsplit] at hsum
  linarith

def cyclicLowerTerm (a n : ℕ) (w : Fin k) : ℝ :=
  ((2 * n + 1 - n / k : ℕ) : ℝ) * F.E.rho2 (k * (2 * F.radius8) - n) * Real.log a +
    ((n : ℝ) / k - 1) * F.E.rho2 (k * (2 * F.radius8) - n) * F.localNodeWeight w -
    ∑ v ∈ Finset.univ.erase w, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
      1 / |((F.node w - F.node v : ℤ) : ℝ)|) * F.nodeContribution v n

theorem cyclicLowerTerm_le (d : DegreeTheory A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.radius8))) :
    cyclicLowerTerm F a n (F.cyclicNodeIndex c n) ≤
      F.E.rho2 (k * (2 * F.radius8) - n) * Real.log (F.pivotScale a c n) +
        A.tau2 (evalRow (F.point2 a (F.cyclicNodeIndex c n)) (k * (2 * F.radius8) - n)) (F.E.sectionSubmodule (k * (2 * F.radius8) - n)) := by
  have hFProp := weighted_log_weight_le F d ha hu c n
  set w := F.cyclicNodeIndex c n with hw
  have hRhoNonneg : 0 ≤ F.E.rho2 (k * (2 * F.radius8) - n) := rho_nonneg F (isAdapted_scaled_node F ha hu w) _
  have hi : ((n : ℝ) / k - 1) * F.localNodeWeight w ≤ ∑ m ∈ (Finset.range n).filter (fun m => F.cyclicNodeIndex c m ≠ w),
      Real.log |((F.node w - F.node (F.cyclicNodeIndex c m) : ℤ) : ℝ)| := by
    rw [logBalancedWordCount_eq_sum, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.erase w)
      (g := fun m => F.cyclicNodeIndex c m) (fun m hm => Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hm).2, Finset.mem_univ _⟩)]
    refine Finset.sum_le_sum fun y hy => ?_
    have hyw : y ≠ w := Finset.ne_of_mem_erase hy
    have hNodeNe : F.node w ≠ F.node y := fun h => hyw (F.inj h).symm
    have hl : 0 ≤ Real.log |((F.node w - F.node y : ℤ) : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hNodeNe))
    rw [Finset.sum_congr rfl (g := fun _ => Real.log |((F.node w - F.node y : ℤ) : ℝ)|)
      (fun m hm => by rw [(Finset.mem_filter.1 hm).2]), Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.range n).filter (fun m => F.cyclicNodeIndex c m ≠ w)).filter (fun m => F.cyclicNodeIndex c m = y)).card =
        ((Finset.range n).filter (fun m => F.cyclicNodeIndex c m = y)).card := by
      congr 1
      ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, fun e => hyw (h3.symm.trans e)⟩, h3⟩
    rw [hcard]
    exact mul_le_mul_of_nonneg_right (F.card_rotate_filter_ge c n y) hl
  have hii : ∑ v, Real.log |((F.u a w v : ℤ) : ℝ)| * F.nodeContribution v n ≤
      ∑ v ∈ Finset.univ.erase w, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|) * F.nodeContribution v n := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h1 : F.u a w w = 1 := by simp [UniformNodeData.u]
    rw [h1]
    simp only [Int.cast_one, abs_one, Real.log_one, zero_mul, zero_add]
    exact Finset.sum_le_sum fun v hvMem =>
      mul_le_mul_of_nonneg_right (F.log_abs_u_le ha (Finset.ne_of_mem_erase hvMem).symm) (F.node_contribution_nonneg v n)
  have hi' := mul_le_mul_of_nonneg_left hi hRhoNonneg
  unfold cyclicLowerTerm
  linarith

end ZetaTheory.Probabilistic.LogBound
