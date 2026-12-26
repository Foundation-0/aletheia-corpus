/- Reading edition
Combines controlled-function closure lemmas and level constant estimates to prove a tail
bound statement for theta-type series on the fundamental domain.
-/

import P.AdditionalResults.B.BlockMatrixInverseEstimate
import P.AdditionalResults.P.PrefixPartitionDeterminantNonvanishing
import P.Siegel.T.ThetaTranslationOperatorBasics

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.P
open Siegel2 Matrix Complex
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords heightSubmodule)
open EuclideanPlane

theorem tail_bound_proof : NormalizedEstimatesFromInputs := fun hHyp tm hTm g M hM => by
  obtain ⟨Λ₁, Λ₂⟩ := cellsFromWires hM
  have N := (bound_constants g).2
  have hInvLe : (((M / 2 : ℕ) : ℝ))⁻¹ ≤ (levelBoundConstant g : ℝ) ^ (-16 : ℤ) := by
    rw [_root_.zpow_neg, zpow_ofNat]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Λ₂)
  have hZpowLeHalf : (levelBoundConstant g : ℝ) ^ (-16 : ℤ) ≤ 1 / 2 := (zpow_le_zpow_right₀ (by linarith) (show -16 ≤ -1 by norm_num)).trans (by
    rw [_root_.zpow_neg_one, one_div]
    exact inv_anti₀ two_pos (by linarith))
  have ke : ∀ (i i' : Option (Fin g)) j, (0 : ℝ) ≤ (hIdem4 i + hIdem4 i') j ∧ ((hIdem4 i + hIdem4 i') j : ℝ) ≤ 2 := fun i i' j => by
    have : ∀ i : Option (Fin g), 0 ≤ hIdem4 i j ∧ hIdem4 i j ≤ 1 := fun i => by
      cases i
      exacts [⟨le_rfl, zero_le_one⟩, by rw [hIdem4, Option.elim, Pi.single_apply]; split_ifs <;> omega]
    have a := this i
    have b := this i'
    rw [Pi.add_apply]
    exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩
  have ne : ∀ v ∈ LevelFunction g, ∀ i j c, thetaChar M (hIdem4 i + hIdem4 j) c 1 v ≠ 0 := fun v hWitness i j c z => by
    have a := (hTm g _ (fun l => (hIdem4 i + hIdem4 j) l - (c (.inr l) % 2 : ℕ) / M) (fun l => (c (.inl l) % 2 : ℕ) / M) [] Λ₁
      (fun l => by
        have : ((c (.inr l) % 2 : ℕ) : ℝ) / M ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 (by
          have := (Nat.two_pow_pos _).trans_le Λ₁
          omega)) M.cast_nonneg
        have : 0 ≤ ((c (.inr l) % 2 : ℕ) : ℝ) / M := by positivity
        exact abs_le.2 ⟨by linarith [ke i j l], by linarith [ke i j l]⟩) (by simp) v hWitness).2.1
    simp only [if_true, List.map_nil, List.prod_nil, one_div] at a
    rw [show scaleChain _ _ _ (fun _ => 1) v = 0 from z, zero_div, zero_sub, norm_neg, norm_one] at a
    linarith
  obtain ⟨L, hL⟩ : ∃ L : (Fin g → ℤ) → Point3 g → ℂ, ∀ k v,
    ex ((fun j => (k j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (k j : ℂ)) / 2) = L k v := ⟨_, fun _ _ => rfl⟩
  have hLNe : ∀ k v, L k v ≠ 0 := fun k v => hL k v ▸ GaloisActionOnDomainPoints.ex_ne_zero _
  have e : ∀ i i' (l : List (Fin g)), l.length ≤ 2 → AdmissibleSubspaceSequence (fun v => (levelBoundConstant g : ℝ) ^ (-16 : ℤ) * (l.map fun j =>
      (coordFunction v j j ^ 2)⁻¹).prod) fun v => thetaChar M (hIdem4 i + hIdem4 i') 0 (fun u => (l.map fun j => u j - (hIdem4 i + hIdem4 i') j).prod) v /
        L (hIdem4 i + hIdem4 i') v - if l = [] then 1 else 0 := fun i i' l hl => by
    have a := hTm g _ (fun j => (hIdem4 i + hIdem4 i') j) 0 l Λ₁ (fun j => abs_le.2 ⟨by linarith [ke i i' j], by
      linarith [ke i i' j]⟩) hl
    generalize hIdem4 i + hIdem4 i' = k at a
    refine congr tm (mono tm a fun v _ => ?_) fun v _ => by simp [thetaChar, ← hL, Pi.zero_def]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hInvLe (List.prod_nonneg fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      positivity)
  have e₀ := fun i i' => ((tm g _ 0 _ 0).2.2.1 (e i i' [] (by simp))).2.2.2 fun _ _ => (mul_one _).trans_le hZpowLeHalf
  simp only [if_true, add_sub_cancel, List.map_nil, List.prod_nil, mul_one] at e₀
  have pencilGeneratorSet : ∀ i i', AdmissibleSubspaceSequence (fun _ => 4 * (levelBoundConstant g : ℝ) ^ (-16 : ℤ)) (size2 M (hIdem4 i + hIdem4 i')) := fun i i' =>
    congr tm (mono tm (mul tm (e₀ i i').2 (const tm (2 * Real.pi * I)⁻¹)) fun v _ => by
      have : ‖(2 * Real.pi * I : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three])
      have := mul_le_of_le_one_right (show 0 ≤ (levelBoundConstant g : ℝ) ^ (-16 : ℤ) by positivity) this
      simp only [Pi.mul_apply, Pi.ofNat_apply]
      linarith) fun v _ => by rw [size2, hL, div_eq_mul_inv (log _)]; rfl
  have z : hIdem4 (none : Option (Fin g)) = 0 := rfl
  have ψ : ∀ p, AdmissibleSubspaceSequence (fun _ => 16 * (levelBoundConstant g : ℝ) ^ (-16 : ℤ)) fun v : Point3 g => energy M v p := fun p =>
    congr tm (mono tm (add tm (add tm (add tm (pencilGeneratorSet (some p.1.1) (some p.1.2)) (neg2 (pencilGeneratorSet (some p.1.1) none)))
      (neg2 (pencilGeneratorSet (some p.1.2) none))) (pencilGeneratorSet none none)) fun _ _ => by linarith) fun v _ => by
        simp only [energy, z, add_zero, sub_eq_add_neg]
  have Ψ : EntrywiseScaledBound (-15) 0 0 fun v : Point3 g => sym (energy M v) := .of_const_mul_le tm (n := -16) N fun i j => by
    simp only [sym, of_apply, zpow_zero, mul_one]
    split_ifs <;> exact ψ _
  have ψ' : ∀ p, AdmissibleSubspaceSequence (fun _ => 1 / (levelBoundConstant g : ℝ) ^ 4) fun v : Point3 g => energy M v p := fun p => by
    simpa [sym, p.2, zpow_ofNat] using (Ψ.le tm : EntrywiseScaledBound (-4) 0 0 _) p.1.1 p.1.2
  have D : EntrywiseScaledBound (-15) 0 (-1) fun v : Point3 g => firstMomentMatrix M v - 1 := .of_const_mul_le tm (n := -16) (κ := 4) (by linarith) fun i j =>
    congr tm (mono tm (mul tm (e (some i) none [j] (by simp)) (e₀ (some i) none).1) fun v _ => by
      simp only [List.map, List.prod_cons, List.prod_nil, Pi.ofNat_apply, zpow_zero, _root_.zpow_neg_one]
      linarith) fun v hWitness => by
      have a := (indexed_moment_properties hHyp hM (hIdem4 (some i)) 0).sub' hHyp (mem_analytic_domain_of_mem_level_set hHyp hWitness) (exp_growth_coord hHyp j) (exp_growth_const hHyp (hIdem4 (some i) j))
      have b := (indexed_moment_properties hHyp hM (hIdem4 (some i)) 0).computable_nat_mul (v := v) (hIdem4 (some i) j) fun _ => 1
      have n := ne v hWitness (some i) none 0
      have l := hLNe (hIdem4 (some i)) v
      simp only [z, add_zero, List.map, List.prod_cons, List.prod_nil, mul_one, Pi.one_def] at b n ⊢
      rw [a, b, if_neg (by simp), Matrix.sub_apply, show (1 : CoordinateFamily g) i j = hIdem4 (some i) j by
        simp [hIdem4, one_apply, Pi.single_apply, eq_comm], firstMomentMatrix, of_apply, Pi.one_def]
      field
  have m : EntrywiseScaledBound (-15) (-1) (-1) (mul_supported (g := g) M) := .of_const_mul_le tm (n := -16) (κ := 4) (by linarith) fun i j =>
    congr tm (mono tm (mul tm (e none none [i, j] (by simp)) (e₀ none none).1) fun v _ => by
      simp only [List.map, List.prod_cons, List.prod_nil, Pi.ofNat_apply, _root_.zpow_neg_one]
      linarith) fun v hWitness => by
      have l := hLNe 0 v
      simp only [z, add_zero, List.map, List.prod_cons, List.prod_nil, mul_one, Pi.zero_apply, Int.cast_zero, sub_zero]
      rw [if_neg (by simp), mul_supported, of_apply, zeroCharTheta, Pi.one_def]
      field
  obtain ⟨d, G⟩ := block_product_bounds tm D (H := fun v => (2 * Real.pi * I : ℂ) • mul_supported M v) (.of_const_mul_le tm (n := -15)
    (κ := 2 * ‖(2 * Real.pi * I : ℂ)‖) (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_lt_four]) fun i j =>
      mono tm (mul tm (const tm _) (m i j)) fun _ _ => (mul_assoc _ _ _).ge) Ψ
  simp only [add_sub_cancel] at d G
  refine ⟨ψ', fun i j => congr tm (G i j) fun v _ => by rw [periodDeterminant, show sym (v + _) = _ from symLinearMap.map_add _ _]; rfl,
    fun v hWitness => ⟨ne v hWitness, d v hWitness, det_prefix_partition_sum_ne_zero hWitness (d v hWitness) ψ', fun p => ?_⟩⟩
  have x : ∀ i i', thetaChar M (hIdem4 i + hIdem4 i') 0 1 v = ex (size2 M (hIdem4 i + hIdem4 i') v) * L (hIdem4 i + hIdem4 i') v := fun i i' => by
    rw [size2, hL, ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (div_ne_zero (ne v hWitness _ _ _) (hLNe _ _)),
      div_mul_cancel₀ _ (hLNe _ _)]
  have x₁ := fun i => x i none
  have n := fun i => ne v hWitness i none 0
  simp only [z, add_zero] at x₁ n
  have s : ∀ i : Fin g, (fun j => (hIdem4 (some i) j : ℂ)) = Pi.single i 1 := fun i => funext fun j => by
    simp [hIdem4, Pi.single_apply]
  rw [eq_div_iff (mul_ne_zero (n _) (n _)), zeroCharTheta, ← z, x, x₁, x₁, x₁]
  simp only [← hL, ← GaloisActionOnDomainPoints.ex_add, Pi.add_apply, Int.cast_add]
  rw [show (fun j => (hIdem4 (some p.1.1) j : ℂ) + hIdem4 (some p.1.2) j) = _ from congrArg₂ (· + ·) (s _) (s _), s, s, energy,
    show v p = sym v p.1.1 p.1.2 by simp [sym, p.2]]
  refine congrArg _ ?_
  simp [z, mulVec_add, sym_apply_comm2 v p.1.1 p.1.2, ← Pi.zero_def]
  ring

end GrowthBounds.P
