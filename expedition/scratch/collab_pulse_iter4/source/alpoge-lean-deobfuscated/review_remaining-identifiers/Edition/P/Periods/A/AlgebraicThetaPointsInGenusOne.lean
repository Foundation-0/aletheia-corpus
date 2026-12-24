/- Reading edition
The genus-one Jacobi quartic identity and density of algebraic numbers
give algebraic theta points at every nonzero even level. In positive
genus, their coordinate ratios take infinitely many values.
-/

import P.Periods.A.AlgebraicityFromThetaFourthPowers
import P.Periods.T.ThetaJetAnalyticityAndDerivatives

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix Complex Topology

def AlgebraicThetaPointsAbundant : Prop := ∀ g M, M ≠ 0 → 2 ∣ M →
  (∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (AlgebraicThetaPoint g M L)) ∧ (g ≠ 0 → Set.Infinite
    {u | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : AlgebraicThetaPoint g M L), ∃ b b', u = z.i (z.y b / z.y b')})

def cellsFromWires (s t : Fin 2) : LayeredIndex Unit 2 := (fun _ => s, fun _ => t)

noncomputable def jacobiThetaChar (s t : Fin 2) (τ : ℂ) : ℂ := thetaChar (diagonal fun _ : Unit => τ) (point2 (cellsFromWires s t))

variable {τ : ℂ}

theorem theta_odd_char_neg {Ω : Matrix Unit Unit ℂ} (h : CellAssignment Ω) (x : V Unit) :
    trivialAbelianVariety 2 Ω (-x) (cellsFromWires 1 1) = -trivialAbelianVariety 2 Ω x (cellsFromWires 1 1) := by
  have e : x + point2 (cellsFromWires 1 1) = -(-x + point2 (cellsFromWires 1 1)) + localShiftPoint (1, 1) := by ext <;> simp [cellsFromWires, point2, localShiftPoint] <;> ring
  rw [theta_const_eq_translate h, theta_const_eq_translate h, translateWitt, translateWitt, e, theta_lattice_shift h, thetaChar_neg, ← ex_intCast, ← ex_add, ← mul_assoc, ← ex_add,
    ← neg_mul, ← neg_one_mul (ex _), ← zpow_one (-1 : ℂ), ← ex_intCast, ← ex_add, ex_eq_of_sub_even (-1)]
  simp [sym, cellsFromWires, point2, localShiftPoint, dotProduct]
  ring

theorem theta_odd_zero_and_jacobi_quartic (h : 0 < τ.im) : jacobiThetaChar 1 1 τ = 0 ∧ jacobiThetaChar 0 0 τ ^ 4 = jacobiThetaChar 1 0 τ ^ 4 + jacobiThetaChar 0 1 τ ^ 4 := by
  have h₁ := siegel_scalar_diagonal (ν := Unit) h
  have e : jacobiThetaChar 1 1 τ = 0 := by
    have := theta_odd_char_neg h₁ 0
    rw [neg_zero, theta_const_eq_translate h₁, translateWitt, zero_add, CharZero.eq_neg_self_iff, mul_eq_zero_iff_left (ex_ne_zero _)] at this
    exact this
  obtain ⟨c, -, hc⟩ := exists_theta_fourth_power_expansion h₁
  have e₁ := hc (cellsFromWires 1 1)
  rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
    Fintype.sum_prod_type] at e₁
  change c _ * jacobiThetaChar 1 1 τ = ∑ s, ∑ t, ex (-2 * sym (point2 (cellsFromWires 1 1)) (localShiftPoint (up (cellsFromWires s t)))) *
    (ex ((up (cellsFromWires s t)).1 ⬝ᵥ (up (cellsFromWires s t)).2 : ℤ) * jacobiThetaChar s t τ ^ 4) at e₁
  have p : ex 1 = -1 := by simpa using ex_intCast 1
  have m : ex (-1) = -1 := by simpa using ex_intCast (-1)
  simp [e, sym, cellsFromWires, point2, localShiftPoint, up, dotProduct, ex_zero, p, m] at e₁
  exact ⟨e, by linear_combination -e₁⟩

theorem thetaChar_eq_tsum (s : Fin 2) : jacobiThetaChar s 0 τ = ∑' l : Unit → ℤ, ex ((l () + (s : ℕ) / 2) ^ 2 * τ) := by
  rw [jacobiThetaChar, ← jets_none_eq_theta (isSymm_diagonal _), jets]
  refine tsum_congr fun l => ?_
  rw [Option.elim, one_mul]
  congr 1
  simp [cellsFromWires, point2, hcLe2, dotProduct, mulVec]
  ring

theorem thetaChar_add_two (s : Fin 2) : jacobiThetaChar s 0 (τ + 2) = ex ((s : ℕ) ^ 2 / 2) * jacobiThetaChar s 0 τ := by
  rw [thetaChar_eq_tsum, thetaChar_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← ex_add]
  exact ex_eq_of_sub_even (l () ^ 2 + l () * (s : ℕ)) (by push_cast; ring)

theorem thetaChar_at_I_ne_zero (s : Fin 2) : jacobiThetaChar s 0 I ≠ 0 := by
  have h := summable_jet_term (siegel_scalar_diagonal (ν := Unit) (τ := I) (by simp)).2 (point2 (cellsFromWires s 0)) none
  simp only [Option.elim, one_mul, norm_term_eq2] at h
  refine ne_of_eq_of_ne ?_ (ofReal_ne_zero.2 (h.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne')
  rw [thetaChar_eq_tsum, ofReal_tsum]
  refine tsum_congr fun l => ?_
  rw [ex, ofReal_exp]
  congr 1
  simp [cellsFromWires, point2, dotProduct, mulVec]
  linear_combination Real.pi * (l () + (s : ℕ) / 2) ^ 2 * I_sq

theorem analyticOnNhd_thetaChar (s t : Fin 2) : AnalyticOnNhd ℂ (jacobiThetaChar s t) {τ | 0 < τ.im} := by
  have := analyticOnNhd_theta_jets (W := fun τ : ℂ => diagonal fun _ : Unit => τ) (isOpen_lt continuous_const continuous_im)
    (fun _ _ => differentiableOn_id) (fun _ h => (siegel_scalar_diagonal h).2) (point2 (cellsFromWires s t)) none
  simp only [jets_none_eq_theta (isSymm_diagonal _)] at this
  exact this

theorem theta_ratio_image_mem_nhds : (fun τ => jacobiThetaChar 1 0 τ / jacobiThetaChar 0 0 τ) '' {τ | 0 < τ.im} ∈ 𝓝 (jacobiThetaChar 1 0 I / jacobiThetaChar 0 0 I) := by
  have m : I ∈ {τ : ℂ | 0 < τ.im} := by simp
  have a := analyticOnNhd_thetaChar
  have n := thetaChar_at_I_ne_zero
  refine ((a 1 0 I m).fun_div (a 0 0 I m) (n 0)).eventually_constant_or_nhds_le_map_nhds.resolve_left (fun e => ?_)
    (Filter.image_mem_map ((isOpen_lt continuous_const continuous_im).mem_nhds m))
  have e₁ := (a 1 0).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const (v := jacobiThetaChar 1 0 I / jacobiThetaChar 0 0 I)).mul (a 0 0)) (convex_halfSpace_im_gt 0).isPreconnected m
    (by
      filter_upwards [e, (a 0 0 I m).continuousAt.eventually_ne (n 0)] with τ h h₀
      rw [← h, div_mul_cancel₀ _ h₀]) (show I + 2 ∈ _ by simp)
  simp only [thetaChar_add_two] at e₁
  obtain ⟨k, hk⟩ := exists_int_of_ex_two_mul (r := 1 / 4) (mul_right_cancel₀ (n 1) (by
    convert e₁ using 1
    · norm_num
    · simp [ex_zero, n 0]))
  have : (1 : ℝ) = 4 * k := by linarith
  have : (1 : ℤ) = 4 * k := by exact_mod_cast this
  omega

theorem dense_algebraic_complex : Dense {u : ℂ | IsAlgebraic ℚ u} := by
  have i : IsAlgebraic ℚ I := .of_pow two_pos (I_sq ▸ isAlgebraic_one.neg)
  refine (equivRealProdCLM.symm.surjective.denseRange.comp
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast) equivRealProdCLM.symm.continuous).mono ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simpa [equivRealProdCLM_symm_apply] using (isAlgebraic_ratCast ℚ a).add ((isAlgebraic_ratCast ℚ b).mul i)

theorem exists_algebraic_theta_point_of_ratio (h : 0 < τ.im) (alg : IsAlgebraic ℚ (jacobiThetaChar 1 0 τ / jacobiThetaChar 0 0 τ))
    (ne : (jacobiThetaChar 1 0 τ / jacobiThetaChar 0 0 τ) ^ 5 ≠ jacobiThetaChar 1 0 τ / jacobiThetaChar 0 0 τ) (g : ℕ) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : AlgebraicThetaPoint g M L), z.Ω = diagonal fun _ => τ := by
  have h₁ := siegel_scalar_diagonal (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := theta_odd_zero_and_jacobi_quartic h
  obtain ⟨n₁, n₀⟩ : jacobiThetaChar 1 0 τ ≠ 0 ∧ jacobiThetaChar 0 0 τ ≠ 0 := div_ne_zero_iff.1 fun e => ne (by simp [e])
  have e₃ : (jacobiThetaChar 0 1 τ / jacobiThetaChar 0 0 τ) ^ 4 = 1 - (jacobiThetaChar 1 0 τ / jacobiThetaChar 0 0 τ) ^ 4 := by
    field_simp
    linear_combination -e₂
  have all : ∀ s t, IsAlgebraic ℚ (jacobiThetaChar s t τ / jacobiThetaChar 0 0 τ) ∧ (jacobiThetaChar s t τ = 0 → cellsFromWires s t = cellsFromWires 1 1) := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨⟨div_self n₀ ▸ isAlgebraic_one, (absurd · n₀)⟩,
      .of_pow (n := 4) (by norm_num) (e₃ ▸ isAlgebraic_one.sub (alg.pow 4)), fun e => (ne (by
        rw [e] at e₃
        linear_combination jacobiThetaChar 1 0 τ / jacobiThetaChar 0 0 τ * e₃)).elim⟩,
      ⟨alg, (absurd · n₁)⟩, by simpa [e₁] using isAlgebraic_zero, fun _ => trivial⟩
  have one := algebraic_even_theta_of_level_two h₁ n₀ (fun d => (all (d.1 ()) (d.2 ())).1)
    (fun b e => (show b = cellsFromWires 1 1 from (all (b.1 ()) (b.2 ())).2 e) ▸ theta_odd_char_neg h₁) M₀ hM
  obtain ⟨c, c₀, hc⟩ := theta_diagonal_eq_const_mul_prod (ν := Fin g) h
  let y := fun b : LayeredIndex (Fin g) M => ∏ i, thetaNullValue M (diagonal fun _ => τ) (fun _ : Unit => b.1 i, fun _ => b.2 i) / jacobiThetaChar 0 0 τ
  let L := IntermediateField.adjoin ℚ (insert (ex (1 / M ^ 2)) (Set.range y))
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | ⟨b, rfl⟩)
    · simpa using (isAlgebraic_ex_rat (1 / M ^ (2 : ℕ))).isIntegral
    · exact IsIntegral.prod _ fun i _ => (one _).isIntegral)
  refine ⟨L, inferInstance, {}, ⟨_, algebraMap L ℂ, fun b => ⟨y b, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    siegel_scalar_diagonal h, ⟨⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩, rfl⟩,
    c * ∏ _ : Fin g, jacobiThetaChar 0 0 τ, mul_ne_zero c₀ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀), funext fun b => ?_⟩, rfl⟩
  change _ = _ * y b
  rw [thetaNullValue, hc, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ n₀).symm)

theorem exists_tau_avoiding_finite_set {S : Set ℂ} (hS : S.Finite) : ∃ τ, 0 < τ.im ∧ jacobiThetaChar 0 0 τ ≠ 0 ∧
    jacobiThetaChar 1 0 τ / jacobiThetaChar 0 0 τ ∉ S ∧ ∀ g M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : AlgebraicThetaPoint g M L), z.Ω = diagonal fun _ => τ := by
  have hFinRoots : {u : ℂ | u ^ 5 = u}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (p := .X ^ 5 - .X) fun e => ?_).subset fun u hu => by simpa [sub_eq_zero]
    simpa [Polynomial.coeff_X] using congrArg (·.coeff 5) e
  obtain ⟨_, ⟨⟨alg, ne⟩, hS⟩, τ, h, rfl⟩ :=
    ((dense_algebraic_complex.sdiff_finite hFinRoots).sdiff_finite hS).inter_nhds_nonempty theta_ratio_image_mem_nhds
  exact ⟨τ, h, fun e => ne (by simp [e]), hS, fun g _ => exists_algebraic_theta_point_of_ratio h alg ne g⟩

theorem algebraic_theta_points_abundant : AlgebraicThetaPointsAbundant := by
  intro g M M₀ hM
  refine ⟨?_, fun g₀ hS => ?_⟩
  · obtain ⟨_, -, -, -, key⟩ := exists_tau_avoiding_finite_set Set.finite_empty
    obtain ⟨L, _, _, z, -⟩ := key g M M₀ hM
    exact ⟨L, _, ‹_›, ⟨z⟩⟩
  obtain ⟨τ, h, n₀, hS, key⟩ := exists_tau_avoiding_finite_set hS
  obtain ⟨L, _, _, z, hz⟩ := key g M M₀ hM
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero g₀
  obtain ⟨j, rfl⟩ := hM
  have := NeZero.mk M₀
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  obtain ⟨κ, hKappaNeZero, hκ⟩ := z.hMatchesClass
  obtain ⟨c, c₀, hc⟩ := theta_diagonal_eq_const_mul_prod (ν := Fin (g + 1)) h
  have e : ∀ s : Fin 2, κ * z.i (z.y (Fin.cons ⟨s * j, by fin_cases s <;> simp <;> omega⟩ 0, 0)) =
      c * (jacobiThetaChar s 0 τ * ∏ _ : Fin g, jacobiThetaChar 0 0 τ) := fun s => by
    refine (congrFun hκ _).symm.trans ?_
    rw [hz, thetaNullValue, hc, Fin.prod_univ_succ]
    simp [jacobiThetaChar, point2, cellsFromWires, mul_div_mul_right _ _ j₀]
  have e' := congrArg₂ (· / ·) (e 1) (e 0)
  simp only [mul_div_mul_left _ _ hKappaNeZero, mul_div_mul_left _ _ c₀, ← map_div₀] at e'
  rw [mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀)] at e'
  exact hS ⟨L, _, ‹_›, z, _, _, e'.symm⟩

end PeriodLatticeRealization
