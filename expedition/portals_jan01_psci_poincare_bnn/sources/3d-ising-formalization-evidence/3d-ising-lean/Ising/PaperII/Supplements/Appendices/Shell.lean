import Ising.PaperII.Arithmetic.Supports.Main
import Ising.PaperII.Arithmetic.SpinReversal.Reduce

set_option autoImplicit false

/-!
# Paper II, appendices A and I: steps of the finite-shell formula

Short assertions of the running text and steps of proofs. Statements and proofs by the independent
auditor of 2026-12-16, who compared every sentence of the appendices with the library. Each
docstring names the passage.
-/

namespace Ising3D

open Filter Topology

section A
variable {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- Restricting the fugacities to `D` keeps exactly the coefficients with support in `D`. -/
theorem p2X_aux_rescale_coeff (D : Finset W) (f : MvPowerSeries W (Polynomial ℚ)) (e : W →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.rescale (fun v ↦ if v ∈ D then 1 else 0) f) =
      if e.support ⊆ D then MvPowerSeries.coeff e f else 0 := by
  rw [MvPowerSeries.coeff_rescale]
  split_ifs with h
  · rw [Finsupp.prod, Finset.prod_eq_one, one_mul]
    intro v hv
    simp [h hv]
  · obtain ⟨v, hv, hvD⟩ := Finset.not_subset.mp h
    rw [Finsupp.prod, Finset.prod_eq_zero hv, zero_mul]
    simp [hvD, Finsupp.mem_support_iff.1 hv]

/-- The restriction to `D` turns the polynomial of `Λ` into that of `D`. -/
theorem p2X_aux_rescale_QDser (Λ D : Finset W) (hD : D ⊆ Λ) :
    MvPowerSeries.rescale (fun v ↦ if v ∈ D then 1 else 0) (p2J_QDser G Λ) = p2J_QDser G D := by
  have h : p2J_restr (Polynomial ℤ) D (p2B_QD G Λ) = p2B_QD G D := by
    rw [← p2B_QD_induced G D, ← p2B_QD_restrict G Λ D hD]
    rfl
  ext1 e
  rw [p2X_aux_rescale_coeff, p2J_QDser, p2J_QDser, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe,
    MvPolynomial.coeff_map, MvPolynomial.coeff_map, ← h, p2J_coeff_restr]
  split_ifs <;> simp

/-- The restriction to `D` commutes with the formal logarithm. -/
theorem p2X_aux_logQ_rescale (Λ D : Finset W) (hD : D ⊆ Λ) :
    MvPowerSeries.rescale (fun v ↦ if v ∈ D then 1 else 0) (p2J_logQ G Λ) = p2J_logQ G D := by
  have h1 : PowerSeries.HasSubst (p2J_QDser G Λ - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [map_sub, p2J_QDser_constantCoeff, map_one, sub_self])
  set a : W → Polynomial ℚ := fun v ↦ if v ∈ D then 1 else 0
  have ha : MvPowerSeries.HasSubst (a • (MvPowerSeries.X : W → MvPowerSeries W (Polynomial ℚ))) :=
    MvPowerSeries.HasSubst.smul_X a
  rw [p2J_logQ, p2J_logQ, ← p2X_aux_rescale_QDser G Λ D hD, MvPowerSeries.rescale_eq_subst]
  simp only [PowerSeries.subst]
  rw [MvPowerSeries.subst_comp_subst_apply h1.const ha]
  congr 1
  funext _
  rw [← MvPowerSeries.rescale_eq_subst, map_sub, map_one]

/-- (Appendix A, l.81-88) "Setting fugacities to zero commutes with the formal logarithm. A monomial
of support `U` survives the restriction to `D` precisely when `U ⊆ D`. Its coefficient in
(eq:mobius) is thus multiplied by `1_{U=A}`." -/
theorem p2X_fugacity_restriction (Λ : Finset W) :
    (∀ D ⊆ Λ, p2J_logQ G D =
      MvPowerSeries.subst (fun v ↦ if v ∈ D then (MvPowerSeries.X v : MvPowerSeries W _) else 0)
        (p2J_logQ G Λ)) ∧
    (∀ D ⊆ Λ, ∀ e : W →₀ ℕ, MvPowerSeries.coeff e (p2J_logQ G D) =
      if e.support ⊆ D then MvPowerSeries.coeff e (p2J_logQ G Λ) else 0) ∧
    ∀ A ⊆ Λ, ∀ e : W →₀ ℕ, MvPowerSeries.coeff e (p2J_L G A) =
      if e.support = A then MvPowerSeries.coeff e (p2J_logQ G Λ) else 0 := by
  have h2 : ∀ D ⊆ Λ, ∀ e : W →₀ ℕ, MvPowerSeries.coeff e (p2J_logQ G D) =
      if e.support ⊆ D then MvPowerSeries.coeff e (p2J_logQ G Λ) else 0 := by
    intro D hD e
    rw [← p2X_aux_logQ_rescale G Λ D hD, p2X_aux_rescale_coeff]
  refine ⟨fun D hD ↦ ?_, h2, fun A hA e ↦ ?_⟩
  · rw [← p2X_aux_logQ_rescale G Λ D hD, MvPowerSeries.rescale_eq_subst]
    congr 1
    funext v
    by_cases h : v ∈ D <;> simp [h]
  · rw [p2J_L, map_sum]
    have h3 : ∀ D ∈ A.powerset, MvPowerSeries.coeff e ((-1 : ℤ) ^ (A \ D).card • p2J_logQ G D) =
        if e.support ⊆ D then (-1 : ℤ) ^ (A \ D).card • MvPowerSeries.coeff e (p2J_logQ G Λ)
          else 0 := by
      intro D hD
      rw [map_zsmul, h2 D ((Finset.mem_powerset.1 hD).trans hA)]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h3, ← Finset.sum_filter, ← Finset.sum_smul]
    by_cases hs : e.support ⊆ A
    · have h4 : A.powerset.filter (fun D ↦ e.support ⊆ D) = Finset.Icc e.support A := by
        ext D
        simp [and_comm]
      rw [h4, p2J_sum_Icc_neg_one_compl hs]
      split_ifs <;> simp
    · rw [Finset.filter_false_of_mem, Finset.sum_empty, zero_smul, ite_eq_right]
      · exact fun h ↦ hs h.subset
      · exact fun D hD h ↦ hs (h.trans (Finset.mem_powerset.1 hD))

/-- (Appendix A, l.90-92) "Its logarithm has no monomial involving both parts." -/
theorem p2X_log_no_mixed_monomial (hG : ∀ S : Finset W, p2B_edgesIn G S ≤ 3 * S.card)
    (A₁ A₂ : Finset W)
    (hd : Disjoint A₁ A₂) (hsep : ∀ a ∈ A₁, ∀ b ∈ A₂, ¬G.Adj a b) (e : W →₀ ℕ)
    (he : MvPowerSeries.coeff e (p2J_logQ G (A₁ ∪ A₂)) ≠ 0) :
    e.support ⊆ A₁ ∨ e.support ⊆ A₂ := by
  by_contra h
  push Not at h
  apply he
  rw [p2J_logQ_union G hG hd hsep, map_add, (p2X_fugacity_restriction G A₁).2.1 A₁ subset_rfl,
    ite_eq_right h.1, (p2X_fugacity_restriction G A₂).2.1 A₂ subset_rfl, ite_eq_right h.2, add_zero]

end A

/-- (Appendix A, l.117-119; Appendix H, l.81-82) "A spanning tree of `A` must cross all `r_i(A) - 1`
coordinate cuts between its extreme vertices along axis `i`. Each nearest-neighbour edge crosses
just one such cut." The cut `(i, k)` separates `{v_i ≤ k}` from `{v_i ≥ k + 1}`; `T` is any
connected spanning subgraph on `A` of the lattice graph. -/
theorem p2X_tree_crosses_cuts {d : ℕ} :
    (∀ (A : Finset (Fin d → ℤ)) (T : SimpleGraph (Fin d → ℤ)), T ≤ p2J_lat d → p2J_conn T A →
      ∀ (i : Fin d) (k : ℤ), p2J_lo A i ≤ k → k < p2J_hi A i →
        ∃ u ∈ A, ∃ v ∈ A, T.Adj u v ∧ u i = k ∧ v i = k + 1) ∧
    (∀ (A : Finset (Fin d → ℤ)) (i : Fin d),
      ((Finset.Ico (p2J_lo A i) (p2J_hi A i)).card : ℤ) = max (p2J_side A i - 1) 0) ∧
    ∀ u v : Fin d → ℤ, (p2J_lat d).Adj u v → ∃! c : Fin d × ℤ,
      (u c.1 = c.2 ∧ v c.1 = c.2 + 1) ∨ (v c.1 = c.2 ∧ u c.1 = c.2 + 1) := by
  have key : ∀ u v : Fin d → ℤ, (p2J_lat d).Adj u v → ∃ i, (∀ j, j ≠ i → v j = u j) ∧
      (v i = u i + 1 ∨ u i = v i + 1) := by
    rintro u v ⟨i, h⟩
    refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · rcases h with h | h <;> simp [h, hj]
    · rcases h with h | h <;> simp [h]
  refine ⟨fun A T hT hA i k h1 h2 ↦ ?_, fun A i ↦ ?_, fun u v huv ↦ ?_⟩
  · classical
    have hne := p2J_conn_nonempty hA
    obtain ⟨a, ha, hae⟩ := p2J_exists_lo hne i
    obtain ⟨b, hb, hbe⟩ := p2J_exists_hi hne i
    obtain ⟨u, hu, v, hv, hvB, huv⟩ := p2J_exists_edge_out T A (A.filter fun w ↦ w i ≤ k) hA
      (Finset.filter_subset _ _) ⟨a, by simp [ha, hae, h1]⟩ (fun h ↦ by
        have : b ∈ A.filter fun w ↦ w i ≤ k := by rw [h]; exact hb
        rw [Finset.mem_filter] at this
        omega)
    rw [Finset.mem_filter] at hu hvB
    have hvk : k < v i := by
      by_contra h
      exact hvB ⟨hv, not_lt.1 h⟩
    obtain ⟨j, hj, hj'⟩ := key u v (hT huv)
    have hji : j = i := by
      by_contra h
      have := hj i (Ne.symm h)
      omega
    subst hji
    exact ⟨u, hu.1, v, hv, huv, by omega, by omega⟩
  · rw [Int.card_Ico, Int.toNat_eq_max, p2J_side]
    congr 1
    ring
  · obtain ⟨i, hi, hi'⟩ := key u v huv
    have hother : ∀ c : Fin d × ℤ, ((u c.1 = c.2 ∧ v c.1 = c.2 + 1) ∨
        (v c.1 = c.2 ∧ u c.1 = c.2 + 1)) → c.1 = i := by
      intro c hc
      by_contra h
      have := hi c.1 h
      omega
    rcases hi' with h | h
    · refine ⟨(i, u i), Or.inl ⟨rfl, h⟩, fun c hc ↦ ?_⟩
      have hci := hother c hc
      obtain ⟨j, k⟩ := c
      simp only at hci hc
      subst hci
      simp only [Prod.mk.injEq, true_and]
      omega
    · refine ⟨(i, v i), Or.inr ⟨rfl, h⟩, fun c hc ↦ ?_⟩
      have hci := hother c hc
      obtain ⟨j, k⟩ := c
      simp only at hci hc
      subst hci
      simp only [Prod.mk.injEq, true_and]
      omega

/-- (Appendix A, l.168-171; Appendix I, l.22-25) "Dividing (eq:placement) by `L³` gives the same
limit term by term, since there are finitely many classes and `L^{-3} ∏_i (L - r_i + 1)₊ → 1`":
the limit of the factors, and `L^{-3} H_m[Q_{LLL}] → -G_m` after any additive map `φ : ℤ[y] → ℝ`
(a coefficient, or the value at a real `y`). -/
theorem p2X_placement_limit :
    (∀ r : Fin 3 → ℤ, Tendsto (fun L : ℕ ↦
      ((∏ i, max ((L : ℤ) - r i + 1) 0 : ℤ) : ℝ) / (L : ℝ) ^ 3) atTop (𝓝 1)) ∧
    ∀ m : ℕ, 1 ≤ m → ∀ φ : Polynomial ℤ →+ ℝ,
      Tendsto (fun L : ℕ ↦ φ (p2B_H (p2J_Qbox L L L) m) / (L : ℝ) ^ 3) atTop
        (𝓝 (-φ (exAE_q m))) := by
  have h1 : ∀ r : ℤ, Tendsto (fun L : ℕ ↦ ((max ((L : ℤ) - r + 1) 0 : ℤ) : ℝ) / (L : ℝ)) atTop
      (𝓝 1) := by
    intro r
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 - r : ℝ)).const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (r.toNat + 1)] with L hL
    have h0 : (0 : ℤ) ≤ (L : ℤ) - r + 1 := by omega
    have hL0 : (L : ℝ) ≠ 0 := by
      have : 0 < L := by omega
      positivity
    rw [max_eq_left h0]
    push_cast
    field_simp
    ring
  have h2 : ∀ r : Fin 3 → ℤ, Tendsto (fun L : ℕ ↦
      ((∏ i, max ((L : ℤ) - r i + 1) 0 : ℤ) : ℝ) / (L : ℝ) ^ 3) atTop (𝓝 1) := by
    intro r
    have h := tendsto_finsetProd (Finset.univ : Finset (Fin 3)) fun i _ ↦ h1 (r i)
    rw [Finset.prod_const_one] at h
    refine h.congr fun L ↦ ?_
    rw [Finset.prod_div_distrib, Finset.prod_const]
    push_cast
    simp
  refine ⟨h2, fun m hm φ ↦ ?_⟩
  have h3 : -φ (exAE_q m) =
      ∑ A ∈ p2J_classes 3 m, 1 * φ (p2J_U (p2J_wt (p2J_lat 3)) m A) := by
    rw [← map_neg, p2J_stable m hm, map_sum]
    simp
  rw [h3]
  refine (tendsto_finsetSum _ fun A _ ↦ (h2 fun i ↦ p2J_side A i).mul_const _).congr fun L ↦ ?_
  rw [p2J_placement_box, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [map_zsmul, zsmul_eq_mul, Fin.prod_univ_three]
  ring

/-- (Appendix A, l.219-226) the generating function: "Cumulative summation up to `r` multiplies it
by `(1 - z)^{-1}`", `Σ_{i+j+k ≤ r} d_i d_j d_k = [z^r] (1 - 2z + z²)³/(1 - z) = [z^r] (1 - z)^5
= (-1)^r binom(5, r)`; `1/(1 - z)` is the series `Σ z^n`. -/
theorem p2X_tail_generating_function (r : ℕ) :
    ((1 - PowerSeries.X) * PowerSeries.mk (fun _ ↦ 1) = (1 : PowerSeries ℤ)) ∧
    p2J_tail 3 r = PowerSeries.coeff r
      ((1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℤ) ^ 3 *
        PowerSeries.mk fun _ ↦ 1) ∧
    PowerSeries.coeff r ((1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℤ) ^ 3 *
        PowerSeries.mk fun _ ↦ 1) = PowerSeries.coeff r ((1 - PowerSeries.X : PowerSeries ℤ) ^ 5) ∧
    PowerSeries.coeff r ((1 - PowerSeries.X : PowerSeries ℤ) ^ 5) =
      (-1) ^ r * ((Nat.choose 5 r : ℕ) : ℤ) := by
  have h1 : (1 - PowerSeries.X) * PowerSeries.mk (fun _ ↦ 1) = (1 : PowerSeries ℤ) := by
    rw [mul_comm]
    exact PowerSeries.mk_one_mul_one_sub_eq_one ℤ
  have h2 : (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℤ) ^ 3 *
      PowerSeries.mk (fun _ ↦ 1) = (1 - PowerSeries.X) ^ 5 := by
    linear_combination (1 - PowerSeries.X : PowerSeries ℤ) ^ 5 * h1
  refine ⟨h1, ?_, by rw [h2], p2N_coeff_one_sub_pow 5 r⟩
  rw [h2, p2N_coeff_one_sub_pow, p2J_tail_eq 3 (by norm_num)]

end Ising3D
