/- Reading edition
Proves approximation of prescribed residues by integral elements via a Riemann–Roch input,
plus finiteness and nonvanishing facts for f − a on components and branches.
-/

import P.Arithmetic.V.ValueContextBasicConsequences

noncomputable section
namespace ArithmeticCore.Pipeline.PlaneChartConstruction
open coordinateData.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false
open scoped WithZero

theorem exists_exp_neg_lt {w : ℤᵐ⁰} (h : w ≠ 0) : ∃ n : ℕ, WithZero.exp (-(n : ℤ)) < w := by
  refine ⟨(WithZero.log w).natAbs + 1, ?_⟩
  conv_rhs => rw [← WithZero.exp_log h]
  rw [WithZero.exp_lt_exp]
  omega

theorem exists_integral_approximation (h : LargeDegreeDimensionAndApproximation) {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [hasGraphSizeBound k F]
    {t : F} (ht : Transcendental k t) {S : Set (Place2 k F)} (hS : S.Finite) (α : Place2 k F → F) (w : Place2 k F → ℤᵐ⁰)
    (hα : ∀ P ∈ S, P.1 t ≤ 1 ∧ P.1 (α P) ≤ 1 ∧ w P ≠ 0) :
    ∃ y, (∀ P : Place2 k F, P.1 t ≤ 1 → P.1 y ≤ 1) ∧ ∀ P ∈ S, P.1 (y - α P) < w P := by
  lift S to Finset (Place2 k F) using hS
  choose! n hn using fun P (hP : P ∈ S) => exists_exp_neg_lt (hα P hP).2.2
  set M : Divisor3 k F := ∑ P ∈ S, Finsupp.single P (n P : ℤ) with hM
  have M0 : 0 ≤ M := Finset.sum_nonneg fun P _ => Finsupp.single_nonneg.2 (Int.natCast_nonneg _)
  have hMEqN (P) (hP : P ∈ S) : M P = n P := by
    simp [hM, Finsupp.finset_sum_apply, Finsupp.single_apply, hP]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 2 * (genus2 k F : ℤ) + M.degree ≤ r := ⟨_, Int.le_natAbs⟩
  have hNegZero (P : Place2 k F) (hP : P.1 t ≤ 1) : (r • (principalDivisorOfFunction k t)⁻) P = 0 := by
    have : (principalDivisorOfFunction k t)⁻ P = 0 := by
      change (-principalDivisorOfFunction k t ⊔ 0) P = 0
      simpa [principal_divisor_apply] using (P.order_nonneg_iff_valuation_le_one2 t).2 hP
    simp [this]
  have := finite_dimensional_over_parameter ht
  have p : (1 : ℤ) ≤ finrank k⟮t⟯ F := Int.ofNat_le.2 finrank_pos
  obtain ⟨y, h1, h2⟩ := (h k F).2 (r • (principalDivisorOfFunction k t)⁻) (r • (principalDivisorOfFunction k t)⁻ - M) (sub_le_self _ M0) (by
    rw [map_sub, map_nsmul, degree_pole_divisor_eq_finrank ht, nsmul_eq_mul]; nlinarith) (fun P => if P ∈ S then α P else 0) (fun P => by
    by_cases hP : P ∈ S
    · simpa [hP, hNegZero P (hα P hP).1, -Finsupp.coe_nsmul] using (hα P hP).2.1
    · simp [hP])
  refine ⟨y, fun P hP => by simpa [hNegZero P hP, -Finsupp.coe_nsmul] using mem_riemann_roch_iff_valuation_le.1 h1 P, fun P hP => ?_⟩
  have hP' : P ∈ S := hP
  have := h2 P
  rw [Finsupp.sub_apply, hNegZero P (hα P hP).1, hMEqN P hP, zero_sub, Pi.sub_apply, if_pos hP', P.1.map_sub_swap] at this
  exact this.trans_lt (hn P hP)

theorem ev_eq_of_valuation_sub_lt_one {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F] (P : Place2 k F) {x y : F}
    (hy : P.1 y ≤ 1) (h : P.1 (x - y) < 1) : P.ev x = P.ev y := P.ev_eq_of_residue (by
  simpa using P.1.map_add_lt h (P.valuation_sub_ev_lt_one hy))

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]
  {W : ValuationSubring K} [H : ResidueFieldHypotheses W] {f x y z : L} {U U' : ValuationSubring L} {b b' : GoodReductionData L W} {V : ResidualTranscendentalValuation L W}
  {m : ℕ} {Q : Fin m → Place2 K L} (ν : MarkedReductionData W f Q)

theorem exists_integral_closure_approximation {S : Set (GoodReductionData L W)} (hS : S.Finite) (α : ∀ b : GoodReductionData L W, b.1.residueField4) (w : GoodReductionData L W → ℤᵐ⁰)
    (hα : ∀ b, b.1 ∈ residualTranscendenceLocus W f → f ∈ b.ring → b.2.1 (α b) ≤ 1 ∧ w b ≠ 0)
    (glue : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring → b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f → b.2.ev (α b) = b'.2.ev (α b')) :
    ∃ x ∈ hScaleBound10 W.toSubring f, ∀ b ∈ S, b.1 ∈ residualTranscendenceLocus W f → f ∈ b.ring → b.2.1 (b.1.reduce2 x - α b) < w b := by
  have key (V : ResidualTranscendentalValuation L W) : ∃ y : V.residueField4, V ∈ residualTranscendenceLocus W f → (∀ P : Place2 (ResidueField W) V.residueField4, P.1 (V.reduce2 f) ≤ 1 → P.1 y ≤ 1) ∧
      ∀ P, (⟨V, P⟩ : GoodReductionData L W) ∈ S ∪ ν.N → f ∈ GoodReductionData.ring ⟨V, P⟩ → P.1 (y - α ⟨V, P⟩) < min (w ⟨V, P⟩) 1 := by
    by_cases hV : V ∈ residualTranscendenceLocus W f
    · obtain ⟨y, h1, h2⟩ := exists_integral_approximation H.h.hCombination4 (transcendental_residue_of_label_symmetry hV)
        (S := {P | (⟨V, P⟩ : GoodReductionData L W) ∈ S ∪ ν.N ∧ f ∈ GoodReductionData.ring ⟨V, P⟩})
        (((hS.union ν.N.finite_toSet).preimage sigma_mk_injective.injOn).subset fun _ h => h.1) (fun P => α ⟨V, P⟩)
        (fun P => min (w ⟨V, P⟩) 1) fun P hP => ⟨(mem_ring_iff_mem_and_residue_le_one.1 hP.2).2, (hα ⟨V, P⟩ hV hP.2).1,
          (lt_min (zero_lt_iff.2 (hα ⟨V, P⟩ hV hP.2).2) zero_lt_one).ne'⟩
      exact ⟨y, fun _ => ⟨h1, fun P a b => h2 P ⟨a, b⟩⟩⟩
    · exact ⟨0, fun c => (hV c).elim⟩
  choose y hy using key
  have ev (b) (hb : b ∈ ν.N) (h : f ∈ b.ring) : b.2.ev (y b.1) = b.2.ev (α b) := ev_eq_of_valuation_sub_lt_one _ (hα b (ν.on b hb) h).1
    (((hy b.1 (ν.on b hb)).2 b.2 (.inr hb) h).trans_le (min_le_right _ _))
  obtain ⟨x, hx, e⟩ := (H.h.residueGluingAndLifting K L W H.rat f m Q ν).1 y (fun b hb h => (hy b.1 hb).1 _ (mem_ring_iff_mem_and_residue_le_one.1 h).2)
    fun b hb b' hb' h e => by
      rw [ev b hb h, ev b' hb' (mem_of_same_localRing ν.tr (branch_ring_above b) (branch_ring_above b') e h), glue b hb b' hb' h e]
  exact ⟨x, hx, fun b hb hc h => e _ hc ▸ ((hy b.1 hc).2 b.2 (.inl hb) h).trans_le (min_le_left _ _)⟩

theorem f_sub_const_mem_closure (a : W) : f - algebraMap K L a ∈ hScaleBound10 W.toSubring f := sub_mem generator_mem_integral_closure (algebra_map_mem_integral_closure2 a.2)

theorem reduce_f_sub_const_ne_zero (hV : V ∈ residualTranscendenceLocus W f) (a : W) : V.reduce2 (f - algebraMap K L a) ≠ 0 :=
  V.reduce_ne_zero_iff.2 ((valuation_le_one_iff_mem.2 (sub_mem hV.1 ((V.above _).2 a.2))).antisymm (hV.2 a))

theorem mem_ring_of_sub_lt_one {a : W} (h : b.ring.valuation (f - algebraMap K L a) < 1) : f ∈ b.ring := by
  simpa using add_mem (valuation_le_one_iff_mem.1 h.le) (((branch_ring_above b) _).2 a.2)

theorem branches_near_const_finite (hf : Transcendental K f) (a : W) :
    {b : GoodReductionData L W | b.1 ∈ residualTranscendenceLocus W f ∧ b.ring.valuation (f - algebraMap K L a) < 1}.Finite := by
  refine ((components_finite (W := W) hf).biUnion fun V hV => (finite_valuation_ne_one3 (k := ResidueField W) (reduce_f_sub_const_ne_zero hV a)).image
    (Sigma.mk V)).subset fun b hb => Set.mem_biUnion hb.1 ⟨b.2, (branch_val_lt_one_iff.1 hb.2).2.ne, rfl⟩

include ν in
theorem exists_division_mod_maximal_ideal (a : W) (hy : y ∈ hScaleBound10 W.toSubring f) (h : ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f →
    b.ring.valuation (f - algebraMap K L a) < 1 → b.2.1 (b.1.reduce2 y) < b.2.1 (b.1.reduce2 (f - algebraMap K L a))) :
    ∃ u ∈ hScaleBound10 W.toSubring f, ∃ μ : W, W.valuation (μ : K) < 1 ∧ ∃ r ∈ hScaleBound10 W.toSubring f,
      y = (f - algebraMap K L a) * u + algebraMap K L μ * r := by
  have ht := f_sub_const_mem_closure (f := f) a
  set t := f - algebraMap K L a
  have lt (b : GoodReductionData L W) (hb : b.1 ∈ residualTranscendenceLocus W f) (c : b.ring.valuation t < 1) :
      b.2.1 (b.1.reduce2 y / b.1.reduce2 t) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_le.trans_lt (h b hb c))]; exact h b hb c
  have eq (b : GoodReductionData L W) (hb : b.1 ∈ residualTranscendenceLocus W f) (hr : f ∈ b.ring) (c : ¬ b.ring.valuation t < 1) :
      b.2.1 (b.1.reduce2 t) = 1 := (branch_residue_le_one ν.tr hr ht).antisymm (not_lt.1 fun e => c (branch_val_lt_one_iff.2 ⟨mem_component_of_mem_integral_closure ν.tr hb ht, e⟩))
  obtain ⟨u, hu, e⟩ := (H.h.residueGluingAndLifting K L W H.rat f m Q ν).1 (fun V => V.reduce2 y / V.reduce2 t) (fun b hb hr => by
    by_cases c : b.ring.valuation t < 1
    · exact (lt b hb c).le
    · rw [map_div₀, eq b hb hr c, div_one]; exact branch_residue_le_one ν.tr hr hy) fun b hb b' hb' hr e => by
    by_cases c : b.ring.valuation t < 1
    · have h1 := lt b (ν.on b hb) c
      have h2 := lt b' (ν.on b' hb') (val_lt_one_of_same_localRing ν.tr (branch_ring_above b) (branch_ring_above b') e
        (closure_le_localRing ν.tr (branch_ring_above b) hr ht) c)
      rw [(b.2.ev_eq_zero_iff_lt_one h1.le).2 h1, (b'.2.ev_eq_zero_iff_lt_one h2.le).2 h2]
    · exact residue_ratio_eq_of_same ν.tr hr e hy ht (eq b (ν.on b hb) hr c)
  obtain ⟨μ, hμ, r, hr, e'⟩ := lambda_lt_size ν.tr (sub_mem hy (mul_mem ht hu)) fun V hV => by
    rw [V.reduce_sub5 (mem_component_of_mem_integral_closure ν.tr hV hy) (mem_component_of_mem_integral_closure ν.tr hV (mul_mem ht hu)), V.residue_mul2 (mem_component_of_mem_integral_closure ν.tr hV ht) (mem_component_of_mem_integral_closure ν.tr hV hu),
      e V hV, mul_div_cancel₀ _ (reduce_f_sub_const_ne_zero hV a), sub_self]
  exact ⟨u, hu, μ, hμ, r, hr, by rw [← e']; ring⟩

end ArithmeticCore.Pipeline.PlaneChartConstruction
