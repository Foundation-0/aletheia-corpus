/- Reading edition
Proves good reduction facts for almost all primes, including integrality of invariant
functions, translates under group elements, and spans over algebraic numbers deduced from
evaluation spans.
-/

import P.PureShimura.G.GoodReductionDehomogenization
import P.PureShimura.G.GoodReductionIntermediateStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.isBoundedMeasurable2
open PureShimura2.AsympMonotone.T PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.ModPFrobenius MvPolynomial

theorem intervalGrading : GoodReductionBound2 := fun T => ⟨fun _ => eq_zero_of_ev, exists_torus_coaction T, fun s g h => by
  have k : ∀ s : ℂˣ, s.1 ∈ AlgNumbers → ∃ Φ : T.R →ₐ[AlgNumbers] T.R, ∀ x f, T.ev x (Φ f) = T.ev (s • x) f := fun s h =>
    ⟨((Polynomial.aeval (algebraMap AlgNumbers T.R ⟨s, h⟩)).restrictScalars AlgNumbers).comp T.indicatorWeight, fun x f => by
      simpa [torusCoaction_eval] using (Polynomial.eval₂_at_apply (p := T.indicatorWeight f) (T.ev x : T.R →+* ℂ) (algebraMap AlgNumbers T.R ⟨s, h⟩)).symm⟩
  obtain ⟨Φ, a⟩ := k s h
  obtain ⟨Ψ, b⟩ := k s⁻¹ (by simpa using h)
  exact ⟨(AlgEquiv.ofAlgHom Φ Ψ (AlgHom.ext fun f => eq_of_agree_on_eigenvectors fun x => by simp [a, b]) (AlgHom.ext fun f => eq_of_agree_on_eigenvectors fun x => by
    simp [a, b])).trans (T.ρ g⁻¹), fun x f => (ev_rho _ _ _).trans (by rw [inv_inv]; exact a _ _)⟩⟩
theorem binaryEncode : totalVGram := fun T m V p ⟨hp, K, π, s, _, h⟩ => ⟨h.exists_adapted_valuation, fun f => ⟨h.den hp f, h.binaryEncode, fun i => by
  classical
  by_cases hAtZero3 : f = 0
  · exact ⟨1, fun w _ _ => by simp [hAtZero3]⟩
  obtain ⟨P, a, b, c⟩ := m.exists_polynomial_simple_root f
  have hClosureSpec := fun n => h.inv2 (c n).1 ((c n).2 (integralClosure (m.A V ⊤) T.R).toSubring fun g r => m.isIntegral_rho r i)
  have top : (⟨_, hClosureSpec P.natDegree⟩ : m.A V ⊤) ∉ m.toFamily2 V ⊤ := fun z => (Ideal.ne_top_iff_one _).1 h.paired_common_condition_proof.ne_top
    ((Subtype.ext a.coeff_natDegree : (⟨_, hClosureSpec P.natDegree⟩ : m.A V ⊤) = 1) ▸ z)
  have ex : ∃ n, (⟨_, hClosureSpec n⟩ : m.A V ⊤) ∉ m.toFamily2 V ⊤ := ⟨_, top⟩
  obtain ⟨j, hJNotMem, hMemBeforeJ⟩ : ∃ j, (⟨_, hClosureSpec j⟩ : m.A V ⊤) ∉ m.toFamily2 V ⊤ ∧ ∀ n < j, (⟨_, hClosureSpec n⟩ : m.A V ⊤) ∈ m.toFamily2 V ⊤ :=
    ⟨_, Nat.find_spec ex, fun _ l => not_not.1 (Nat.find_min ex l)⟩
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (not_lt.1 (mt (hMemBeforeJ _) top))
  rw [Polynomial.eval_eq_sum_range, e, add_assoc, Finset.sum_range_add, add_eq_zero_iff_eq_neg] at b
  choose N hN using fun n : Fin j => show (⟨_, hClosureSpec n⟩ : m.A V ⊤) ∈ (Ideal.span {(p : m.A V ⊤)}).radical by
    rw [Ideal.radical_eq_sInf]
    exact Ideal.mem_sInf.2 fun {q} ⟨l, _⟩ => h.le_of_p_mem_prime hp q (l (Ideal.subset_span rfl)) (hMemBeforeJ n n.2)
  refine ⟨j * ∑ n, N n, fun w u l => ?_⟩
  have z : 0 < w.valuation (T.ι f) := by simpa [zero_lt_iff] using hAtZero3
  have le := fun a => (w.valuation_le_one_iff _).2 (u a).1
  have u1 : w.valuation (T.ι (P.coeff (j + 0) * f ^ (j + 0))) = w.valuation (T.ι f) ^ j := by
    rw [add_zero, map_mul, map_mul, u.eq_one_of_unit hJNotMem, one_mul, map_pow, map_pow]
  have e2 := congrArg (fun y => w.valuation (T.ι y)) b
  simp only [map_neg, Valuation.map_neg, map_sum] at e2
  rw [Valuation.map_sum_eq_of_lt _ (Finset.mem_range.2 k.succ_pos) fun n r => by
    rw [u1, map_mul, map_mul, map_pow, map_pow]
    exact (mul_le_of_le_one_left' (le ⟨_, hClosureSpec _⟩)).trans_lt (pow_lt_pow_right_of_lt_one₀ z l (by simp at r; omega)), u1] at e2
  by_contra! q
  refine (Valuation.map_sum_lt _ (pow_pos z j).ne' fun n r => lt_of_pow_lt_pow_left₀ (∑ n, N n) zero_le ?_).ne e2
  obtain ⟨d, t⟩ := Ideal.mem_span_singleton.1 (hN ⟨n, Finset.mem_range.1 r⟩)
  replace t : P.coeff n ^ _ = p * d.1 := congrArg Subtype.val t
  rw [← pow_mul, map_mul, map_mul, map_pow, map_pow]
  refine ((pow_le_pow_left₀ zero_le (mul_le_of_le_one_right' (pow_le_one' l.le _)) _).trans ((pow_le_pow_of_le_one zero_le (le ⟨_, hClosureSpec n⟩)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨n, Finset.mem_range.1 r⟩))).trans ?_)).trans_lt q
  rw [← map_pow, ← map_pow, t, map_mul, map_mul, map_natCast]
  exact mul_le_of_le_one_right' (le d)⟩, fun w u => h.val u⟩
theorem linear_combination_not_torsion : explicitStabilizerConstants := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ => ⟨fun o l e _ a _ => h.linear_combination_not_torsion hp o l e a, fun l _ _ => h.exists_translate_close_in_subgroup l⟩
theorem pairModel_property : KummerInertiaRootGeneration := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ => h.pairModel_property hp
theorem star : vanishingCriterion := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ _ _ _ l e a b c d i j k _ => h.star hp l e a b c d i j k
theorem scaled_translate_of_good_reduction : ReductionTransferUnderTranslation := fun T m m' V p g ⟨hp, _, _, _, _, h⟩ k => ⟨fun x c => exists_smul_goodReduction_iff.2 (by
    simpa only [RingHom.coe_coe, ev_rho, inv_inv] using h.lieCenter hp k (T.ev x : T.R →+* ℂ) V (fun c => by simp) c.1 c.2),
  fun w u => h.lieCenter hp k T.ι w u.constantLift (fun i => (u ⟨_, m.z_mem2 V i⟩).1) (h.exists_monomial_valuation_one u)⟩
theorem hkBound6 : LevelTransport := fun T m m' V p g A A' can d d' le le' intervalProjection2 et' c c' k => by
  have hSmulForward : ∀ x, m.CoordinateFamily V x → ∃ s : ℂˣ, m'.CoordinateFamily V (s • g • x) := fun x a => (k x).1 ⟨1, by simpa using a⟩
  have hSmulInverse : ∀ x, m'.CoordinateFamily V x → ∃ s : ℂˣ, m.CoordinateFamily V (s • g⁻¹ • x) := fun x a => (k _).2 ⟨1, by simpa using a⟩
  have hForwardConclusion := (scaled_translate_of_good_reduction T m m' V p g d fun x _ => hSmulForward x).2
  have hInverseConclusion := (scaled_translate_of_good_reduction T m' m V p g⁻¹ d' fun x _ => hSmulInverse x).2
  obtain ⟨-, _, _, _, -, h⟩ := d
  obtain ⟨-, _, _, _, -, h'⟩ := d'
  have a := h.hkBound5 can h' le intervalProjection2 c hForwardConclusion
  have b := h'.hkBound5 can h le' et' (by simpa using c') hInverseConclusion
  exact of_integral4 a (by simpa using b) (fun x t => goodReduction_of_smul_integral a (by simpa using b) t (hSmulForward x t).choose_spec)
    fun x t => goodReduction_of_smul_integral b a t (hSmulInverse x t).choose_spec
theorem exists_lift_over : ConjugateChartsEquivariant := fun T m m' V K π s π' s' p g can hp d d' h h' A _ le le' intervalProjection2 et' =>
  hkBound6 T m m' V p g A _ can ⟨hp, K, π, s, d, h⟩ ⟨hp, K, π', s', d', h'⟩ le le' intervalProjection2 et' (fun a r => le' ⟨a, r, rfl⟩) (by
    rintro _ ⟨a, r, rfl⟩; simpa [mul_assoc] using le r)

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem large_primes_mono_imp (h : ForAlmostAllPrimes P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : ForAlmostAllPrimes Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem large_primes_of_forall (k : ∀ p V, P p V) : ForAlmostAllPrimes P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem large_primes_and_max (h : ForAlmostAllPrimes P) (k : ForAlmostAllPrimes Q) : ForAlmostAllPrimes fun p V => P p V ∧ Q p V :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l => ⟨b p i (mt (·.mul_right N) j) V l, d p i (mt (·.mul_left M) j) V l⟩⟩
theorem large_primes_forall_index {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, ForAlmostAllPrimes (P i)) : ForAlmostAllPrimes fun p V => ∀ i, P i p V := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l⟩
theorem large_primes_mem_valuation {c : ℂ} (h : IsAlgebraic ℚ c) : ForAlmostAllPrimes fun _ V => c ∈ V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V l => ?_⟩
  have := (V.valuation_le_one_iff _).2 (Siegel2.ValuationGaloisDescent.integers_mem_valuationSubring V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, valuation_natCast_eq_one7 V a l b, one_mul,
    V.valuation_le_one_iff] at this
variable {T : AuxiliaryBounds} (m : T.termModel)
theorem large_primes_mem_of_invariant {f : T.R} (h : f ∈ T.fixedPoints m.Γ) : ForAlmostAllPrimes fun _ V => f ∈ m.A V ⊤ := by
  replace h := (m.full f).1 h
  induction h using Algebra.adjoin_induction with
  | mem x a => exact large_primes_of_forall fun _ _ => Subring.subset_closure (.inr a)
  | algebraMap c => exact large_primes_mono_imp (large_primes_mem_valuation (mem_algebraicClosure_iff.1 c.2)) fun _ _ _ _ => m.algebraMap_mem5
  | add a b _ _ i j => exact large_primes_mono_imp (large_primes_and_max i j) fun _ _ _ _ k => add_mem k.1 k.2
  | mul a b _ _ i j => exact large_primes_mono_imp (large_primes_and_max i j) fun _ _ _ _ k => mul_mem k.1 k.2
theorem large_primes_isIntegral (f : T.R) : ForAlmostAllPrimes fun _ V => IsIntegral (m.A V ⊤) f :=
  let ⟨P, a, b, c⟩ := m.exists_polynomial_simple_root f
  large_primes_mono_imp (large_primes_forall_index fun n : P.support => large_primes_mem_of_invariant m (c n).1) fun _ _ _ _ k => isIntegral_of_monic_coeffs_mem2 _ a (fun n => by
    by_cases q : n ∈ P.support
    exacts [k ⟨n, q⟩, Polynomial.notMem_support_iff.1 q ▸ zero_mem _]) b
theorem large_primes_translate_integral (m' : T.termModel) (g : T.G) : ForAlmostAllPrimes fun _ V => (∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) ∧ ∀ x, m.CoordinateFamily V x → m'.CoordinateFamily V (g • x) := by
  obtain ⟨A, l, fx⟩ := m.level_bound fun c : m'.χ => T.ρ g⁻¹ (m'.generatorMonomial c)
  choose N hN using fun c : m.χ => m.radius2 l.op _ (Set.range_subset_iff.2 fx) (IsTrivialOn A).one_mem (fun x q => by
    obtain ⟨c, k, n⟩ := ((m'.periodPoints2 _).1 ⟨g • x, rfl⟩).1
    exact absurd (by simpa only [RingHom.coe_coe, ev_rho, inv_inv] using q _ ⟨⟨c, k⟩, rfl⟩) ((m'.map_monomial_ne_zero_iff (T.ev (g • x) : T.R →+* ℂ)).2 n)) c.2
  choose a ha using fun c => Ideal.mem_span_range_iff_exists_fun.1 (hN c)
  refine large_primes_mono_imp (large_primes_and_max (large_primes_forall_index fun j => large_primes_isIntegral m _) (large_primes_forall_index fun c => large_primes_forall_index fun c' => large_primes_isIntegral m (a c c'))) fun p V _ _ ⟨i, j⟩ =>
    ⟨i, fun x ⟨z, c, k, u⟩ => ?_⟩
  have v := fun f => m.mem_of_isIntegral (f := f) (K := ⊤) (T.ev x : T.R →+* ℂ) V (m.ev_mem_of_coords_mem z)
  have z' : ∀ j, T.ev (g • x) (m'.z j) ∈ V := fun j => by simpa only [RingHom.coe_coe, ev_rho, inv_inv] using v _ (i j)
  refine ⟨z', by_contra fun n => ?_⟩
  have := congrArg (fun y => V.valuation (T.ev x y)) (ha ⟨c, k⟩)
  simp only [mul_one, map_pow, u, one_pow, map_sum, map_mul (T.ev x), ev_rho, inv_inv] at this
  exact (Valuation.map_sum_lt _ one_ne_zero fun c' _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right
    ((V.valuation_le_one_iff _).2 (v _ (j _ c'))) zero_le (lt_of_le_of_ne ((V.valuation_le_one_iff _).2
      (m'.ev_mem_of_coords_mem (K := ⊤) z' _ (m'.monomial_mem2 V _))) fun e => n ⟨_, c'.2, e⟩))).ne this
theorem mem_span_algebraic_of_eval_span {S : Set T.R} {f : T.R} (h : (T.ev · f) ∈ Submodule.span ℂ ((fun f x => T.ev x f) '' S)) : f ∈ Submodule.span AlgNumbers S := by
  obtain ⟨b, -, e, i⟩ := exists_linearIndependent AlgNumbers S
  rw [← e]
  by_contra n
  refine (T.ind _ (LinearIndepOn.id_insert i n)).notMem_span_of_insert (mt (Submodule.subset_span ·) n) (Submodule.span_le.2 ?_ h)
  rintro _ ⟨a, r, rfl⟩
  exact (Submodule.span_le (p := ((Submodule.span ℂ ((fun f x => T.ev x f) '' b)).restrictScalars AlgNumbers).comap (LinearMap.pi fun x => (T.ev x).toLinearMap))).2
    (fun y t => Submodule.subset_span ⟨y, t, rfl⟩) (e.ge (Submodule.subset_span r))
end
theorem exists_bounded_algebraic_lift : ModelTransitionBounds := fun T m m' => ⟨fun g => large_primes_mono_imp (large_primes_and_max (large_primes_translate_integral m m' g) (large_primes_translate_integral m' m g⁻¹)) fun _ _ _ _ ⟨a, b⟩ =>
  of_integral4 a.1 (by simpa using b.1) a.2 b.2, fun x r => by
  obtain ⟨c, k, n⟩ := ((m.periodPoints2 _).1 ⟨x, rfl⟩).1
  exact large_primes_mono_imp (large_primes_forall_index fun i => large_primes_and_max (large_primes_mem_valuation (isAlgebraic_ev r (m.z i))) (large_primes_mem_valuation (isAlgebraic_ev r (m.z i)).inv)) fun _ V _ _ h =>
    membership_iff.2 ⟨fun i => (h i).1, c, k, fun i q => (valuation_eq_one_iff6 V (h i).1).2 fun z => ((valuation_lt_one_iff5 V).1 z).elim (n i q) fun z => z (h i).2⟩⟩

theorem pow_bound_le_counting_bound (p1 : Siegel2.F.hMulBound6) (hFrob5 : Siegel2.F.GenericPointOverCountable) (ib : BoundedQuotientIntegralOver) : BoundedPolynomialForIntegrality := by
  intro T m ι _ _ j f u C hJCondition f1 u1 hC
  classical
  let r : m.κ ⊕ Option ι → T.R := Sum.elim m.z fun o => o.elim f u
  obtain ⟨A, l, fx⟩ := m.level_bound r
  have hEvalMapEqAeval : ∀ x P, eval (fun a => T.ev x (r a)) (map (algebraMap AlgNumbers ℂ) P) = T.ev x (aeval r P) := fun x P => by
    rw [eval_map, ← aeval_def, comp_aeval_apply]
  haveI := RingHom.ker_isPrime (aeval (R := AlgNumbers) r)
  obtain ⟨P₀, a0, hComapEqKer⟩ := (Ideal.comap_map_eq_self_iff_of_isPrime (f := map (algebraMap AlgNumbers ℂ)) (RingHom.ker (aeval (R := AlgNumbers) r))).1
    (le_antisymm (fun Q q => eq_zero_of_ev fun x => (hEvalMapEqAeval x Q).symm.trans ((Ideal.map_le_iff_le_comap (K := RingHom.ker
      (eval fun a => T.ev x (r a)))).2 (fun R z => (hEvalMapEqAeval x R).trans (by rw [show aeval r R = 0 from z, map_zero])) q)) Ideal.le_comap_map)
  obtain ⟨η, hEtaCondition, hEtaSpec⟩ := hFrob5 _ P₀ Siegel2.F.AlgNumbers a0 ((Algebraic.countable ℚ ℂ).mono fun x a => mem_algebraicClosure_iff.1 a)
  have pt : ∀ x, (fun a => T.ev x (r a)) ∈ zeroLocus ℂ (Siegel2.F.definingIdealOver Siegel2.F.AlgNumbers η) := fun x =>
    (Ideal.span_le (I := RingHom.ker (eval _))).2 fun Q ⟨q, e⟩ => by
      obtain ⟨R, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap AlgNumbers ℂ)).2 fun a k =>
        let ⟨d, _, k⟩ := mem_coeffs_iff.1 k; ⟨⟨_, q d⟩, k.symm⟩
      exact (hEvalMapEqAeval x R).trans (by rw [show aeval r R = 0 from hComapEqKer.le (hEtaSpec _ q e), map_zero])
  obtain ⟨x₀⟩ : Nonempty T.X := by_contra fun n => one_ne_zero (eq_zero_of_ev (f := 1) fun x => (n ⟨x⟩).elim)
  obtain ⟨c, k, n⟩ := ((m.periodPoints2 _).1 ⟨x₀, rfl⟩).1
  replace n := (m.map_monomial_ne_zero_iff (T.ev x₀ : T.R →+* ℂ)).2 n
  let b : MvPolynomial (m.κ ⊕ Option ι) ℂ := ∏ i ∈ c.support, X (.inl i) ^ c i
  have hEvalB : ∀ x, eval (fun a => T.ev x (r a)) b = T.ev x (m.generatorMonomial c) := fun x => by simp [b, r, termModel.generatorMonomial, Finsupp.prod]
  obtain ⟨Q, hQCondition, hQSpec⟩ := ib _ (Siegel2.F.definingIdealOver Siegel2.F.AlgNumbers η) (X (.inr none) * b) b (Set.range fun i => .inr (some i))
    ((p1 _ _ η).1 (inferInstanceAs (IsAlgClosed AlgNumbers))) (fun z => n ((hEvalB x₀).symm.trans (pt x₀ b z))) fun B => ⟨|C| * |B|, fun y hYCondition y2 hYBound => by
      obtain ⟨x, e⟩ := m.exists_point4 (aeval r) (aeval y) l.op (fun P => (Algebra.adjoin_le (S := IsTrivialOn A) (Set.range_subset_iff.2 fx))
        ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩)) (fun P z => (aeval_map_algebraMap ℂ y P).symm.trans (hYCondition _
          (Ideal.subset_span ⟨fun d => by rw [coeff_map]; exact Subtype.property _, hEtaCondition _ (hComapEqKer.ge z)⟩))) (fun i => X (.inl i))
        (fun i => aeval_X _ _) ⟨c, k, fun i q z => y2 (by
          rw [map_prod]
          exact Finset.prod_eq_zero q (by simp [show y (.inl i) = 0 by simpa using z, Finsupp.mem_support_iff.1 q]))⟩
      replace e : ∀ a, y a = T.ev x (r a) := fun a => by simpa using e (X a)
      rw [map_mul, mul_div_cancel_right₀ _ y2, eval_X, e]
      exact (hC x).trans (mul_le_mul (le_abs_self C) ((pi_norm_le_iff_of_nonneg (abs_nonneg B)).2 fun i =>
        ((congrArg _ (e _)).symm.trans_le (hYBound _ ⟨i, rfl⟩)).trans (le_abs_self B)) (norm_nonneg _) (abs_nonneg C))⟩
  let S := {y | ∃ a ∈ Submonoid.closure (Set.range u), ∃ i < Q.natDegree, y = m.generatorMonomial c * (a * f ^ i)}
  have s1 : ∀ i < Q.natDegree, ∀ q : MvPolynomial (Set.range fun i => (.inr (some i) : m.κ ⊕ Option ι)) ℂ,
      ∀ a ∈ Submonoid.closure (Set.range u), (fun x => eval (fun j => T.ev x (r j.1)) q * T.ev x (m.generatorMonomial c * (a * f ^ i))) ∈
        Submodule.span ℂ ((fun f x => T.ev x f) '' S) := fun i l q => by
    induction q using MvPolynomial.induction_on with
    | C d =>
      intro a t
      simp only [eval_C]; exact Submodule.smul_mem _ d (Submodule.subset_span (Set.mem_image_of_mem _ ⟨a, t, i, l, rfl⟩))
    | add a b v w => exact fun a t => by simp only [map_add, add_mul]; exact add_mem (v a t) (w a t)
    | mul_X q e v =>
      obtain ⟨_, e, rfl⟩ := e
      intro a t
      convert v _ (mul_mem t (Submonoid.subset_closure ⟨e, rfl⟩)) using 2 with x
      simp [r]; ring
  have s2 : m.generatorMonomial c * f ^ Q.natDegree ∈ Submodule.span AlgNumbers S := mem_span_algebraic_of_eval_span (by
    convert neg_mem (sum_mem fun i t => s1 i (Finset.mem_range.1 t) (Q.coeff i) 1 (one_mem _)) using 2 with x
    by_cases z : T.ev x (m.generatorMonomial c) = 0
    · simp [z]
    have := hQSpec _ (pt x) (hEvalB x ▸ z)
    rw [map_mul, mul_div_cancel_right₀ _ (hEvalB x ▸ z), eval_X, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hQCondition.coeff_natDegree,
      map_one, one_mul, add_eq_zero_iff_eq_neg'] at this
    rw [map_mul, map_pow, show T.ev x f ^ _ = _ from this]
    simp [Finset.mul_sum, mul_left_comm, r])
  have hSpanFactorization : ∀ y ∈ Submodule.span AlgNumbers S, ∃ y', y = m.generatorMonomial c * y' ∧ ForAlmostAllPrimes fun _ V => ∀ x, (∀ i, T.ev x (u i) ∈ V) → 1 < V.valuation (T.ev x f) →
      V.valuation (T.ev x y') < V.valuation (T.ev x f) ^ Q.natDegree := fun y t => by
    induction t using Submodule.span_induction with
    | mem y t =>
      obtain ⟨a, t, i, l, rfl⟩ := t
      refine ⟨_, rfl, large_primes_of_forall fun _ V x v w => ?_⟩
      rw [map_mul, map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 ((Submonoid.closure_le (S := V.toSubring.toSubmonoid.comap (T.ev x))).2
        (Set.range_subset_iff.2 v) t))).trans_lt (pow_lt_pow_right₀ w l)
    | zero => exact ⟨0, by simp, large_primes_of_forall fun _ V x _ w => by simpa using pow_pos (zero_lt_one.trans w) _⟩
    | add _ _ _ _ v w =>
      obtain ⟨a, rfl, v⟩ := v
      obtain ⟨b, rfl, w⟩ := w
      exact ⟨a + b, by ring, large_primes_mono_imp (large_primes_and_max v w) fun _ V _ _ k x s t => by
        rw [map_add]; exact Valuation.map_add_lt _ (k.1 x s t) (k.2 x s t)⟩
    | smul d _ _ v =>
      obtain ⟨a, rfl, v⟩ := v
      exact ⟨d • a, (mul_smul_comm _ _ _).symm, large_primes_mono_imp (large_primes_and_max v (large_primes_mem_valuation (mem_algebraicClosure_iff.1 d.2))) fun _ V _ _ k x s t => by
        rw [map_smul, Algebra.smul_def, map_mul]
        exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 k.2)).trans_lt (k.1 x s t)⟩
  obtain ⟨y, e, hFactorSpec⟩ := hSpanFactorization _ s2
  obtain rfl := mul_left_cancel₀ (fun z => n (by simp [z])) e
  refine large_primes_mono_imp hFactorSpec fun _ V _ _ h x => ?_
  obtain ⟨i, -, hValuationMax⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (T.ev x (u i))) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  by_cases z : T.ev x (u i) = 0
  · have : (fun i => T.ev x (u i)) = 0 := funext fun a => by simpa [z] using hValuationMax a (Finset.mem_univ a)
    simp [show T.ev x f = 0 by simpa [this] using hC x]
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (T.ev x (u i))⁻¹ hJCondition
  have t0 : t ≠ 0 := fun e => inv_ne_zero z (by rw [← ht, e, zero_pow hJCondition.ne'])
  have sc : ∀ a, T.extendedDegree j a → (V.valuation (T.ev (Units.mk0 t t0 • x) a) ≤ 1 ↔ V.valuation (T.ev x a) ≤ V.valuation (T.ev x (u i))) :=
    fun a d => by
      rw [show T.ev _ a = _ from d _ x, Units.val_mk0, ht, map_mul, map_inv₀, inv_mul_le_one₀ (by simpa [zero_lt_iff] using z)]
  exact (sc f f1).1 (not_lt.1 fun w => (h _ (fun a => (V.valuation_le_one_iff _).1 ((sc _ (u1 a)).2 (hValuationMax a (Finset.mem_univ a)))) w).ne
    (by rw [map_pow, map_pow]))

end PureShimura2.isBoundedMeasurable2
