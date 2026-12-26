/- Reading edition
Proves that powers below p of a p‑th root outside a field are linearly independent. Shows
nearby points share a chart with congruent expansions and that finitely many residue
elements have a common denominator.
-/

import P.PureShimura.R.ResidueReductionOfAlgebraicSeries

set_option autoImplicit false
noncomputable section
namespace PureShimura2.keyEstimate
open PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.ModPFrobenius.P PureShimura2.Lattice3 MvPowerSeries IsLocalRing Matrix
open scoped Classical
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {y y' : T.X} {p : ℕ}

theorem inseparable_powers_independent {F κ : Type} [Field F] [Field κ] (φ : F →+* κ) (q : p.Prime) [CharP κ p] {y : κ} (a : y ^ p ∈ φ.range) (n : y ∉ φ.range)
    (c : Fin p → F) (e : ∑ i, φ (c i) * y ^ i.1 = 0) (i : Fin p) : c i = 0 := by
  let _ := φ.toAlgebra
  have := Fact.mk q
  obtain ⟨b, a⟩ := a
  have d := minpoly.eq_of_irreducible_of_monic (x := y) (X_pow_sub_C_irreducible_of_prime q (a := b) fun z o => n ⟨z, frobenius_inj κ p
    ((map_pow φ z p).symm.trans ((congrArg φ o).trans a))⟩) (by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]; exact a.symm) (Polynomial.monic_X_pow_sub_C b q.ne_zero)
  have l := linearIndependent_pow (K := F) y
  rw [← d, Polynomial.natDegree_X_pow_sub_C] at l
  exact Fintype.linearIndependent_iff.1 l c e i
theorem common_chart_of_close_points (hInjective28 : GoodPointStatement) (G : TaggedIndex m V p) (h : m.CoordinateFamily V y) (h' : m.CoordinateFamily V y') (e : ∀ a ∈ m.A V ⊤, V.valuation (T.ev y a - T.ev y' a) < 1) :
    ∃ I τ τ', IsGoodPoint4 m V y I τ ∧ IsGoodPoint4 m V y' I τ' ∧ ∀ a ∈ m.A V ⊤, Condition V (τ a - τ' a) := by
  obtain ⟨I, τ, hTauSpec⟩ := (hInjective28 T m V p G y).1 h
  obtain ⟨c, d, u⟩ := hTauSpec.2.1
  have u' := (V.valuation.map_eq_of_sub_lt (((Valuation.map_sub_swap _ _ _).trans_lt (e _ (monomial_mem3 G c I))).trans_eq u.symm)).trans u
  obtain ⟨Θ, t⟩ := exceptionRateNNReal T m V p G c d I (hNonzero u).2
  obtain ⟨τ', k, k'⟩ := t.ev y' (hNonzero u').1
  have hWitnessPrime2 : IsGoodPoint4 m V y' I τ' := ⟨h', ⟨c, d, u'⟩, k⟩
  refine ⟨I, τ, τ', hTauSpec, hWitnessPrime2, fun a q μ => ?_⟩
  obtain ⟨N, g, r, s⟩ := t.reg a μ
  have := V.valuation.map_sub_lt (e g (s q)) (valuation_mul_lt_one9 (e _ (pow_mem (monomial_mem3 G c I) N)) (((hInjective28 T m V p G y').2 I τ' hWitnessPrime2 ⟨a, q⟩).1 μ))
  rwa [← ev_mul_coeff_eq_of_relation G d (hNonzero u).1 t hTauSpec.2.2 a μ _ g r, ← k' a μ _ g r, sub_mul, sub_sub_sub_cancel_right, ← mul_sub, map_mul, map_pow, map_pow,
    u, one_pow, one_mul, ← map_sub] at this
theorem exists_common_denominator42 {κ ι : Type} [Field κ] [Fintype ι] {r : m.A V ⊤ →+* κ} (h : LevelFunction r) (b : ι → κ) :
    ∃ d, r d ≠ 0 ∧ ∀ i, ∃ a, b i * r d = r a := by
  choose a d z e using fun i => rescaleUnit h (b i)
  exact ⟨∏ i, d i, (map_prod r _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => z i), fun i =>
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i)).elim fun c q => ⟨a i * c, by rw [q, map_mul, ← mul_assoc, e, map_mul]⟩⟩
theorem sum5 {σ ι : Type} {s : Finset ι} {F : ι → MvPowerSeries σ ℂ} (h : ∀ i ∈ s, Condition V (F i)) : Condition V (∑ i ∈ s, F i) := fun μ => by
  rw [map_sum]; exact V.valuation.map_sum_lt one_ne_zero fun i q => h i q μ

theorem dyadicScale (hInjective28 : GoodPointStatement) (intervalProjection2 : integral_expansion_and_rigid_ring_maps) (gp : exists_adapted_valuation_of_chart) (cn : FrameChartExistence) : hKDLeW := by
  intro T m _ V p κ _ _ _ r _ G _ R _ cp s g Φ φ A y y' pf hPointPair l e hAuxCondition r1 _ cg h1 h2
  have hAProperty := m.A_top_le_B (V := V) l.2.1
  have l' : m.logT A := ⟨l.1, l.2.1, l.2.2⟩
  obtain ⟨I, τ, τ', c1, c2, u⟩ := common_chart_of_close_points hInjective28 G cg.1 cg.2.1 fun a q => cg.2.2 a (hAProperty q)
  obtain ⟨e1, e2⟩ := intervalProjection2 T m V p G A l.1 l.2.1 e
  have m1 := valuation_map_eq_one2 pf c1 h1
  have hPointCondition := valuation_map_eq_one2 pf c2 h2
  have hYProperty := (hInjective28 T m V p G y).2 I τ c1
  have hTauPhiProperty : ∀ {y τ}, IsGoodPoint4 m V y I τ → m.CoordinateFamily V (s • g • y) → ∀ f ∈ m.B V A, rescaleRange V (τ (Φ f)) := fun {y τ} c h f q =>
    ((hInjective28 T m V p G _).1 h).elim fun I' ⟨τ', c'⟩ => (chain_of_normal G pf.pb c.2.2.1 c' (fun j => (valuation_map_eq_one2 pf c h (intCastMatrixHom m V j)).1) f).1 (e1 _ _ _ c' f q)
  have hTauSubBlock : ∀ f ∈ m.B V A, Condition V (τ f - τ' f) := fun f q => by
    let a := fun y τ (c : IsGoodPoint4 m V y I τ) => ((τ : T.R →+* productCoeff T ℂ).comp (m.B V A).subtype).codRestrict (integralPowerSeries V _)
      fun f => integral_iff_mem.1 (e1 y I τ c f.1 f.2)
    have k : ∀ F : integralPowerSeries V (Fin (T.n + 1)), IsUnit (residueReduction V F) ↔ ¬ V.valuation (constantCoeff F.1) < 1 := by
      rintro ⟨_, F, rfl⟩
      rw [residueReduction_map_subtype, isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      exact ((residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)).not
    have := e2 _ (maximalIdeal _) ((residueReduction V).comp (a y τ c1)) ((residueReduction V).comp (a y' τ' c2)) (maximalIdeal.isMaximal _).ne_top
      (fun f q => sub_eq_zero.1 ((map_sub (residueReduction V) (a y τ c1 f) (a y' τ' c2 f)).symm.trans
        ((small_iff_reduction_eq_zero (a y τ c1 f - a y' τ' c2 f)).1 (u f.1 q)))) (cg.1.2.imp fun c o => ⟨o.1, fun f z =>
        (k (a y τ c1 f)).2 ((congrArg V.valuation ((c1.2.2.1 f.1).trans (congrArg (T.ev y) z))).trans o.2).not_lt⟩) fun f o => (k (a y τ c1 f - a y' τ' c2 f)).1
          ((congrArg IsUnit (map_sub (residueReduction V) _ _)).mpr o) ((congrArg V.valuation ((map_sub constantCoeff (τ f.1) (τ' f.1)).trans
            (congrArg₂ (· - ·) (c1.2.2.1 _) (c2.2.2.1 _)))).trans_lt (cg.2.2 _ f.2))
    exact (small_iff_reduction_eq_zero (a y τ c1 ⟨f, q⟩ - a y' τ' c2 ⟨f, q⟩)).2 ((map_sub _ _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun this _)))
  have hDiffBlock : ∀ c : m.A V ⊤, Condition V (τ (Φ c.1) - τ' (Φ c.1)) := fun c => by
    obtain ⟨a, b, z, q⟩ := rescaleUnit R (φ (r c))
    refine ((small_mul_iff_of_integral (integral_sub6 (m1 c).1 (hPointCondition c).1) (hYProperty b).1).1 ?_).resolve_right fun o => z ((R.1 b).2 ((hYProperty b).2.1 o))
    convert small_sub (small_add2 (small_sub ((m1 c).2 a b q) ((hPointCondition c).2 a b q)) (u _ a.2)) (small_mul_integral (u _ b.2) (hPointCondition c).1) using 1
    simp only [map_sub, map_mul]
    ring
  obtain ⟨K, π, t, hProjectionSpec, hWeightBound⟩ := G.2
  obtain ⟨w, hWidthBound, hBlockCriterion⟩ := gp T m V p G y I τ c1
  have st : ∀ f ∈ m.B V A, Condition V (τ f) → ∀ γ ∈ m.Γ, Condition V (τ (T.ρ γ f)) := fun f q o γ a => (hBlockCriterion _ (e1 _ _ _ c1 _ (l'.diagonal_equalizer_stable V a q))).2.1
    (ext_iota (T.ρ γ).toRingEquiv f ▸ (AsympMonotone.T.valuation_comap_lt_one_iff2 w _ _).1 (cn T m V K π t p G.1 hProjectionSpec hWeightBound cp A l.1 l.2.1 e w _ hWidthBound (hWidthBound.comap2 a) f q
      ((hBlockCriterion f (e1 _ _ _ c1 f q)).2.2 o)))
  have := m.levelQuotient_finite l.1
  have := Fintype.ofFinite (m.IsCompatible7 A)
  have := (CharP.charP_iff_prime_eq_zero G.1).2 ((map_natCast r p).symm.trans ((R.1 _).2 hWeightBound.natCast_p_mem_maxIdeal))
  obtain ⟨ε, s1, s2, hEpsilonCondition⟩ := exists_separating_function4 G l e cg.1 r1
  obtain ⟨a₀, n⟩ : ∃ a, r a ∉ φ.range := not_forall.1 fun o => pf.ins.2 fun b => (R.2 b).elim fun a ⟨a', q⟩ =>
    q ▸ φ.fieldRange.div_mem (o a) (o a')
  obtain ⟨x, hx⟩ : ∃ x : m.IsCompatible7 A × Fin p → T.R, ∀ j, x j = a₀.1 ^ j.2.1 * T.ρ j.1.out.1 ε := ⟨_, fun _ => rfl⟩
  have hXMem : ∀ j, x j ∈ m.B V A := fun j => hx j ▸ mul_mem (pow_mem (hAProperty a₀.2) _) (l'.diagonal_equalizer_stable V j.1.out.2 s1)
  have ind : ∀ c : m.IsCompatible7 A × Fin p → m.A V ⊤, Condition V (τ (∑ j, Φ (c j).1 * x j)) → ∀ j, c j ∈ m.toFamily2 V ⊤ := fun c o j => by
    obtain ⟨b, z, q⟩ := exists_common_denominator42 R fun j => φ (r (c j))
    choose a q using q
    have o : Condition V (τ (∑ j, (a j).1 * x j)) := by
      convert small_sub (small_mul_integral o (hYProperty b).1) (sum5 fun j (_ : j ∈ Finset.univ) => small_mul_integral ((m1 _).2 _ b (q j)) (e1 _ _ _ c1 _ (hXMem j))) using 1
      simp only [map_sum, map_mul, map_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    let M : Matrix (m.IsCompatible7 A) (m.IsCompatible7 A) (integralPowerSeries V _) := fun i j => ⟨_, integral_iff_mem.1 (e1 _ _ _ c1 _ (l'.diagonal_equalizer_stable V (i.out⁻¹ * j.out).2 s1))⟩
    let d : m.IsCompatible7 A → integralPowerSeries V _ := fun j => ⟨_, integral_iff_mem.1 (hYProperty (∑ i, a (j, i) * a₀ ^ i.1)).1⟩
    have k : ∀ F : integralPowerSeries V (Fin (T.n + 1)), constantCoeff (residueReduction V F) = 0 ↔ V.valuation (constantCoeff F.1) < 1 := by
      rintro ⟨_, F, rfl⟩
      rw [residueReduction_map_subtype]
      exact (residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
    have := congrFun (eq_zero_of_mulVec_eq_zero (M := M.map (residueReduction V)) (v := residueReduction V ∘ d) (fun z => by
      have := congrArg constantCoeff z
      rw [RingHom.map_det, ← IsDiag.diagonal_diag (A := RingHom.mapMatrix _ _) fun i j n => (k (M i j)).2 (c1.2.2.1 _ ▸ hEpsilonCondition _
        (i.out⁻¹ * j.out).2 fun o => n (Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 o))), det_diagonal, map_zero] at this
      obtain ⟨i, -, o⟩ := Finset.prod_eq_zero_iff.1 this
      exact ((k (M i i)).1 o).ne (by simpa [M, c1.2.2.1] using s2)) (funext fun i => ((residueReduction V).map_mulVec M d i).symm.trans ((small_iff_reduction_eq_zero _).1 (by
        convert st _ (sum_mem fun j _ => mul_mem (hAProperty (a j).2) (hXMem j)) o _ i.out⁻¹.2 using 1
        simp only [mulVec, dotProduct, M, d, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow, Fintype.sum_prod_type,
          map_sum, map_mul, map_pow, hx, m.mem_invariants_of_mem_A (a _).2 _ i.out⁻¹.2, m.mem_invariants_of_mem_A a₀.2 _ i.out⁻¹.2, Finset.mul_sum, AlgEquiv.mul_apply]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j _ => by ring)))) j.1
    have := (R.1 _).2 ((hYProperty _).2.1 ((small_iff_reduction_eq_zero (d j.1)).2 this))
    simp only [map_sum, map_mul, map_pow, ← q, mul_right_comm _ (r b), ← Finset.sum_mul] at this
    exact (R.1 _).1 (inseparable_powers_independent φ G.1 (pf.ins.1 _) n (fun i => r (c (j.1, i))) ((mul_eq_zero.1 this).resolve_right z) j.2)
  refine ⟨h1, h2, fun f q => by_contra fun ne => ?_⟩
  have fx : ∀ j, Φ.symm (x j) ∈ T.fixedPoints (m.Γ ⊓ powAct g⁻¹ A) := fun j a o => Φ.injective (by
    rw [automorph_action_conj pf.pb, Φ.apply_symm_apply, (m.mem_integral_iff.1 (hXMem j)).1 _ (by simpa using o.2)])
  have n0 := m.op.2 A l.1
  obtain ⟨c, z, j, o⟩ := exists_nontrivial_relation G ((T.up _ m.op.1).2.1 _ ((T.up _ ((T.up _ l.1).2.2 g)).1 (powAct g⁻¹ A) (by
    rintro _ ⟨a, o, rfl⟩; simpa [mul_assoc] using o))) (Sum.elim (fun j => Φ.symm (x j)) fun j => Φ.symm (x j) * f)
    (Sum.rec fx fun j => (IsTrivialOn _).mul_mem (fx j) fun a o => (m.mem_integral_iff.1 q).1 a (by
      simpa [mul_assoc] using hAuxCondition _ o.2 (by simpa [mul_assoc] using o.1))) (by
    have k : (powAct g⁻¹ A).relIndex (powAct g⁻¹ m.Γ) = A.relIndex m.Γ := by
      rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective (MulEquiv.surjective _)]
    rw [Subgroup.inf_relIndex_left, ← inf_of_le_left (show powAct g⁻¹ A ≤ powAct g⁻¹ m.Γ from Subgroup.comap_mono l.2.1), ← Subgroup.relIndex_inf_mul_relIndex,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, ← mul_add]
    exact (Nat.mul_le_mul ((Subgroup.relIndex_le_of_le_right inf_le_left (k.trans_ne n0)).trans k.le) hPointPair).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left G.1.one_lt p) (Nat.pos_of_ne_zero n0)))
  have z := congrArg Φ z
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_mul, Φ.apply_symm_apply, map_zero, ← mul_assoc,
    ← Finset.sum_mul] at z
  have k : ∀ c : m.IsCompatible7 A × Fin p → m.A V ⊤, rescaleRange V (τ (∑ j, Φ (c j).1 * x j)) ∧ Condition V (τ (∑ j, Φ (c j).1 * x j) - τ' (∑ j, Φ (c j).1 * x j)) :=
    fun c => by
      simp only [map_sum, map_mul, ← Finset.sum_sub_distrib]
      exact ⟨integral_iff_mem.2 (sum_mem fun j _ => integral_iff_mem.1 (integral_mul3 (m1 _).1 (e1 _ _ _ c1 _ (hXMem j)))), sum5 fun j _ => by
        convert small_add2 (small_mul_integral (hDiffBlock (c j)) (e1 _ _ _ c1 _ (hXMem j))) (small_mul_integral (hTauSubBlock _ (hXMem j)) (hPointCondition (c j)).1) using 1
        ring⟩
  obtain ⟨-, hLeftConclusion⟩ := k fun j => c (.inl j)
  obtain ⟨hRightProperty, hRightConclusion⟩ := k fun j => c (.inr j)
  have hLeftInduction := ind fun j => c (.inl j)
  have hRightInduction := ind fun j => c (.inr j)
  rw [eq_neg_of_add_eq_zero_left z, ← mul_neg, ← map_neg] at hLeftConclusion hLeftInduction
  generalize ∑ j, Φ (c (.inr j)).1 * x j = Q at hLeftConclusion hRightProperty hRightConclusion hLeftInduction hRightInduction
  have := ((small_mul_iff_of_integral hRightProperty (integral_sub6 (hTauPhiProperty c2 h2 f q) (hTauPhiProperty c1 h1 f q))).1 (by
    convert small_add2 hLeftConclusion (small_mul_integral hRightConclusion (hTauPhiProperty c2 h2 f q)) using 1
    simp only [map_mul, map_neg]
    ring)).resolve_right fun o => ne (by
      rw [Valuation.map_sub_swap, ← pf.pb, ← pf.pb, ← c1.2.2.1, ← c2.2.2.1]; exact o 0)
  exact o (Sum.rec (hLeftInduction ((map_mul τ _ _).symm ▸ small_mul_integral this (hTauPhiProperty c1 h1 _ (neg_mem q)))) (hRightInduction this) j)

end PureShimura2.keyEstimate
