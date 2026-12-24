/- Reading edition
Relates valuations of evaluated functions to integrality of power series images,
constructs adapted valuations detecting divisibility, and transports chart witnesses and
integrality along group actions and scalings.
-/

import P.PureShimura.V.ValuationSeparationForInvariantFunctions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hwLe
open MvPowerSeries IsLocalRing PureShimura2.MatrixGroup PureShimura2.ModPFrobenius PureShimura2.ModPFrobenius.P PureShimura2.Lattice3
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext
open SquareMatrix3 (IsoData IsAdmissibleData2)
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {p j : ℕ} {e f : T.R} {w : ValuationSubring T.Ω} {A : Subgroup T.G}
  {g β γ η η' : T.G} {s t : ℂˣ} {Φ Φ' : IsIntegralAutomorph T} {x y : T.X} {I I' : LayeredIndex m} {τ τ' : ExponentVector T}

theorem not_block_of_unit_constantCoeff {σ : Type} {F : MvPowerSeries σ ℂ} (h : V.valuation (constantCoeff F) = 1) : ¬ Condition V F := fun k => (k 0).ne h
theorem valuation_eq_one_of_unit_constantCoeff (W : LaurentPoly m V τ w) (h : rescaleRange V (τ f)) (u : V.valuation (constantCoeff (τ f)) = 1) : w.valuation (T.ι f) = 1 :=
  modular_uniform_below_budget (W.2 f h).1 fun k => not_block_of_unit_constantCoeff u ((W.2 f h).2.1 k)
theorem integral_of_generators_integral (Ψ : T.R →ₐ[AlgNumbers] productCoeff T ℂ) (h : ∀ i, rescaleRange V (Ψ (m.z i))) (a : f ∈ m.A V ⊤) : rescaleRange V (Ψ f) := integral_iff_mem.2 (m.aLeM
  (S := (integralPowerSeries V _).comap (Ψ : T.R →+* productCoeff T ℂ)) (fun c k => show Ψ _ ∈ integralPowerSeries V _ by rw [AlgHom.commutes]; exact integral_iff_mem.1 (integral_C k))
    (fun i => integral_iff_mem.1 (h i)) a)
theorem exists_adapted_valuation3 (hInjective28 : GoodPointStatement) (G : TaggedIndex m V p) (c : IsGoodPoint4 m V x I τ) : ∃ w, LaurentPoly m V τ w ∧ ∀ f f' u, rescaleRange V (u * τ f) → rescaleRange V (u * τ f') →
    ¬ Condition V (u * τ f') → (w.valuation (T.ι f / T.ι f') < 1 ↔ Condition V (u * τ f)) := by
  replace hInjective28 := (hInjective28 T m V p G x).2 I τ c
  have ⟨_, _, _, _, K⟩ := G.2
  have := NoZeroDivisors.to_isDomain (productCoeff T (ResidueField V))
  have := NoZeroDivisors.to_isDomain (productCoeff T ℂ)
  have : Algebra.IsIntegral (m.A ⊤ ⊤) T.R := ⟨m.isIntegral_over_A_top⟩
  have i : Function.Injective τ := (RingHom.injective_iff_ker_eq_bot (τ : T.R →+* productCoeff T ℂ)).2
    (Ideal.eq_bot_of_comap_eq_bot (R := m.A ⊤ ⊤) (eq_bot_iff.2 fun a h => by
      obtain ⟨b, d, k, l⟩ := K.exists_smul_eq2 (m.mem_invariants_of_mem_A a.2)
      have : τ (b • d.1) = 0 := l ▸ h
      rw [map_smul, smul_eq_zero] at this
      exact Subtype.ext (l.trans (by rw [this.resolve_right fun z => k ((hInjective28 d).2.1 (z ▸ block_zero)), zero_smul]; rfl))))
  let a := algebraMap (productCoeff T ℂ) (FractionRing (productCoeff T ℂ))
  have i' : Function.Injective a := IsFractionRing.injective _ _
  have := RingHom.ker_isPrime (residueReduction (σ := Fin (T.n + 1)) V)
  obtain ⟨W, k⟩ := AsympMonotone.T.exists_valuationSubring_of_prime (f := a.comp (integralPowerSeries V _).subtype) (i'.comp Subtype.val_injective) (RingHom.ker (residueReduction V))
  replace k : ∀ F, rescaleRange V F → a F ∈ W ∧ (W.valuation (a F) < 1 ↔ Condition V F) := fun F h =>
    (k ⟨F, integral_iff_mem.1 h⟩).imp_right fun e => e.trans (small_iff_reduction_eq_zero _).symm
  let l : T.Ω →+* _ := IsFractionRing.lift (g := a.comp (τ : T.R →+* productCoeff T ℂ)) (i'.comp i)
  have e : ∀ f, l (T.ι f) = a (τ f) := IsFractionRing.lift_algebraMap _
  have r : ∀ f, rescaleRange V (τ f) → T.ι f ∈ W.comap l ∧ ((W.comap l).valuation (T.ι f) < 1 ↔ Condition V (τ f)) := fun f h => by
    rw [AsympMonotone.T.valuation_comap_lt_one_iff2, ValuationSubring.mem_comap, e]; exact k _ h
  refine ⟨W.comap l, ⟨fun b => (r _ (hInjective28 b).1).imp_right fun e => e.trans (hInjective28 b).2, r⟩, fun f f' u h h' n => ?_⟩
  rw [AsympMonotone.T.valuation_comap_lt_one_iff2, map_div₀, e, e, ← mul_div_mul_left _ _ ((map_ne_zero_iff a i').2 fun z : u = 0 => n (by simpa [z] using block_zero)),
    ← map_mul, ← map_mul, map_div₀, modular_uniform_below_budget (k _ h').1 (mt (k _ h').2.1 n), div_one]
  exact (k _ h).2
theorem integral_of_frobenius_lift_mul_pow (G : TaggedIndex m V p) (b : encodedChartWitness s g Φ) (k : ∀ f, constantCoeff (τ f) = T.ev x f) {μ : productCoeff T ℂ} (u : constantCoeff μ = t)
    (c : IsGoodPoint4 m V (t • s • g • x) I' τ') (d : T.extendedDegree j f) (h : rescaleRange V (τ' f)) : ((∀ i, rescaleRange V (τ (Φ (m.z i)) * μ)) → rescaleRange V (τ (Φ f) * μ ^ j)) ∧
      ((∀ i, τ (Φ (m.z i)) * μ ∈ integralDerivationSubring V _) → τ (Φ f) * μ ^ j ∈ integralDerivationSubring V _) := by
  let ψ : T.R →+* productCoeff T ℂ := τ.comp (Φ : T.R →ₐ[AlgNumbers] T.R)
  let σ : T.R →ₐ[AlgNumbers] productCoeff T ℂ := { slotDegree ψ μ with commutes' := fun a => (slotEval_of_homogeneous ψ μ (homogeneous_algebraMap a)).trans (by simp [ψ]) }
  have e : ∀ f, constantCoeff (σ f) = T.ev (t • s • g • x) f := fun f => (Polynomial.hom_eval₂ _ ψ constantCoeff μ).trans (by
    rw [u, show constantCoeff.comp ψ = (T.ev (s • g • x) : T.R →+* ℂ) from RingHom.ext fun f => (k _).trans (b x f)]; exact torusCoaction_eval f _ t)
  obtain ⟨k, ⟨a, l, v⟩, r⟩ := c
  have z : ∀ i, σ (m.z i) = τ (Φ (m.z i)) * μ := fun i => (slotEval_of_homogeneous ψ μ (m.hOneLeZ2 i)).trans (by rw [pow_one]; rfl)
  rw [show τ (Φ f) * μ ^ j = _ from (slotEval_of_homogeneous ψ μ d).symm.trans (sub2 T m V p G a l _ I' τ' (hNonzero v).1 r _ σ e f)]
  have q := hasSubst_of_constantCoeff_zero (a := fun b => σ (m.z (I' b)) - C (T.ev (t • s • g • x) (m.z (I' b)))) fun b => by simp [e]
  exact ⟨fun y => (subst_preserves_integral_small q fun i => integral_sub6 (z _ ▸ y _) (integral_C (k.1 _))).1 h,
    fun y => subst_mem_of_integral q (fun i => sub_mem (z _ ▸ y _) (C_mem_derivSubring (k.1 _))) h⟩
theorem rho_eq_on_points (b : encodedChartWitness s g Φ) (b' : encodedChartWitness s β Φ') (l : β * γ * g⁻¹ ∈ m.Γ) (i : m.κ) : T.ρ γ (Φ (m.z i)) = Φ' (m.z i) := eq_of_agree_on_eigenvectors fun x => by
  rw [ev_rho, b, b', ← ev_smul_of_mem_invariants (m.z_mem_invariants i) l]; simp only [T.stabilizer_proj_eq_of_cond_indep, mul_smul, inv_smul_smul, smul_inv_smul]
theorem trans (ge : PrimeToPTorsionGeneration) (hInjective28 : GoodPointStatement) (G : TaggedIndex m V p) (b : encodedChartWitness s g Φ) (b' : encodedChartWitness s β Φ') (q : β * η = η' * g) (k : PrimeFieldClosure2 m V (.zpowers η))
    (k' : PrimeFieldClosure2 m V (.zpowers η')) (c : IsGoodPoint4 m V x I τ) (c' : IsGoodPoint4 m V (η • x) I' τ') (o : m.CoordinateFamily V (s • g • x)) (W : LaurentPoly m V τ w)
    (h : ∀ i, rescaleRange V (τ' (Φ' (m.z i))) ∧ ∀ l, Condition V (τ' (frobeniusCrossTerm p Φ' i l))) :
    (∀ i, rescaleRange V (τ (Φ (m.z i)))) ∧ IsResidueIndependent m V p Φ w ∧ IsFrobeniusLiftAt m V p Φ' (scaledBoxBudget (T.ρ η⁻¹) w) := by
  replace k := k _ (inv_mem (Subgroup.mem_zpowers η))
  replace k' := k' _ (Subgroup.mem_zpowers η')
  have a := chain_of_normal G (encodedChartWitness_rho_inv η) c.2.2.1 ((one_smul ℂˣ (η • x)).symm ▸ c') (k.2 x I τ c)
  let Θ := Φ'.trans (T.ρ η⁻¹)
  have hΘ : ∀ f, T.ρ η⁻¹ (Φ' f) = Θ f := fun _ => rfl
  have θ : encodedChartWitness s (η' * g) Θ := fun y f => by rw [← q, AlgEquiv.trans_apply, ev_rho, b', inv_inv, mul_smul]
  have e : ∀ f, Θ (T.ρ η' f) = Φ f := fun f => eq_of_agree_on_eigenvectors fun y => by rw [θ, b, mul_smul, ← T.stabilizer_proj_eq_of_cond_indep, T.ev_smul_action]
  have o : m.CoordinateFamily V (s • (η' * g) • x) := by rw [mul_smul, ← T.stabilizer_proj_eq_of_cond_indep]; exact (k'.1.2 _).2 o
  have a1 : ∀ i, rescaleRange V (τ (Θ (m.z i))) := fun i => (a _).1 (h i).1
  have a2 := fun i l => (a _).2 ((h i).2 l)
  have t1 : ∀ f, constantCoeff (τ (Θ f)) = _ := fun f => (c.2.2.1 _).trans (θ x f)
  have t2 : ∀ f, constantCoeff (τ (T.ρ η⁻¹ f)) = T.ev (η • x) f := fun f => (c.2.2.1 _).trans (by rw [ev_rho, inv_inv])
  obtain ⟨i, u⟩ := exists_valuation_eval_eq_one o
  have F : IsFrobeniusLiftAt m V p Φ' (scaledBoxBudget (T.ρ η⁻¹) w) := ⟨adapted_of_equivariant_transport G k.1 W.1, fun i => mem_scaledBoxBudget_iff.2 (W.2 _ (a1 i)).1, ⟨i, modular_uniform_below_budget (mem_scaledBoxBudget_iff.2 (W.2 _ (a1 i)).1) fun z =>
    (valuation_scaled_lt_one_iff.1 z).ne (valuation_eq_one_of_unit_constantCoeff W (a1 i) (t1 _ ▸ u))⟩, fun i l => valuation_scaled_lt_one_iff.2 ((W.2 _ (integral_of_small (a2 i l))).2.2 (a2 i l))⟩
  have gb : m.IsAdaptedValuation2 V (scaledBoxBudget Φ w) := fun r => by
    simpa only [mem_scaledBoxBudget_iff, valuation_scaled_lt_one_iff, hΘ, e] using adapted_of_equivariant_transport G k'.1 (F.generatorInAdjoin ge hInjective28 G b').2.1 r
  simp only [map_sub, map_mul, map_pow, hΘ] at a2
  have v : V.valuation (T.ev (η • x) (m.z i)) = 1 := by
    obtain ⟨l, v⟩ := exists_valuation_eval_eq_one c'.1
    have := a2 l i 0
    simp only [coeff_zero_eq_constantCoeff, map_sub, map_mul constantCoeff, map_pow constantCoeff, t2 (m.z _)] at this
    exact (valuation_eq_one_of_frobenius_congr G.1.ne_zero this (a1 l 0) (c'.1.1 i) (t1 _ ▸ u) v).2
  have n : τ (Θ (m.z i)) * (τ (Θ (m.z i)))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (t1 _ ▸ (valuation_eq_one_iff6.1 u).1)
  have n1 : rescaleRange V (τ (Θ (m.z i)))⁻¹ := integral_of_mul_of_unit_constantCoeff (a1 i) (t1 _ ▸ u) (n ▸ integral_iff_mem.2 (one_mem _))
  let μ := τ (T.ρ η⁻¹ (m.z i)) ^ p * (τ (Θ (m.z i)))⁻¹
  have μ1 : rescaleRange V μ := integral_mul3 (pow_prime_mem_derivSubring (valuation_prime_lt_one3 G) (k.2 x I τ c i)).1 n1
  have hValConstCoeff : V.valuation (constantCoeff μ) = 1 := by simp [μ, t1, t2, u, v, -map_inv]
  obtain ⟨J, σ, c2⟩ := (hInjective28 T m V p G _).1 (o.eq_one_of_unit (t := .mk0 _ (valuation_eq_one_iff6.1 hValConstCoeff).1) hValConstCoeff)
  have d : ∀ j, ∀ f ∈ m.A V ⊤, T.extendedDegree j f → τ (Φ f) * μ ^ j ∈ integralDerivationSubring V _ := fun j f r d => e f ▸ (integral_of_frobenius_lift_mul_pow G θ c.2.2.1 rfl c2 (homogeneous_rho d)
    (integral_of_generators_integral (σ.comp (T.ρ η')) (k'.2 _ J σ c2) r)).2 fun l => by
      convert add_mem (mem_derivSubring_of_small (small_mul_integral (a2 l i) n1)) (pow_prime_mem_derivSubring (valuation_prime_lt_one3 G) (k.2 x I τ c l)) using 1
      linear_combination (τ (T.ρ η⁻¹ (m.z l)) ^ p) * n
  have z : ∀ i, rescaleRange V (τ (Φ (m.z i))) := fun i => integral_of_mul_of_unit_constantCoeff μ1 hValConstCoeff (by simpa [mul_comm] using (d 1 _ (m.z_mem2 V i) (m.hOneLeZ2 i)).1)
  have hIntegral : ∀ r : m.A V ⊤, rescaleRange V (τ (Φ r.1)) := fun r => integral_of_generators_integral (τ.comp (Φ : T.R →ₐ[AlgNumbers] T.R)) z r.2
  refine ⟨z, ⟨W.1, gb, _, mixedMonomial I, monomial_combination_mem_and_degree, fun j r l y n => (gb _).2.1 (valuation_scaled_lt_one_iff.2 ((W.2 _ (hIntegral _)).2.2 ?_))⟩, F⟩
  have μ2 := integral_iff_mem.2 (pow_mem (integral_iff_mem.1 μ1) j)
  refine ((small_mul_iff_of_integral (hIntegral _) μ2).1 (small_coeffs_of_small_combination G c _ (fun n => d j _ (r n).2 (l n)) ?_ n)).resolve_right (not_block_of_unit_constantCoeff (by simp [hValConstCoeff]))
  convert small_mul_integral ((W.2 _ ?_).2.1 y) μ2 using 1
  · simp only [map_sum, map_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [map_sum]
    exact integral_iff_mem.2 (sum_mem fun n _ => map_mul τ _ _ ▸ integral_iff_mem.1 (integral_mul3 (hIntegral _) ((hInjective28 T m V p G x).2 I τ c ⟨_, (monomial_combination_mem_and_degree n).1⟩).1))
theorem integral_of_bounded_degree_mem (hInjective28 : GoodPointStatement) (exists_bezout_on_zero_locus : integral_of_bounded_denominator_powers) (exists_theta_specialSet : expansion_coeff_algebraic_and_equivariant) (G : TaggedIndex m V p) (n : finiteIndex m m g⁻¹ < 2 * p ^ T.n) (b : encodedChartWitness s g Φ) (c : IsGoodPoint4 m V x I τ)
    (r : m.CoordinatesIn AlgNumbers x) (z : ∀ i, rescaleRange V (τ (Φ (m.z i)))) (W : LaurentPoly m V τ w) (h : IsResidueIndependent m V p Φ w) (a : f ∈ m.B V (m.Γ ⊓ powAct g m.Γ))
    (d : T.extendedDegree j f) : rescaleRange V (τ f) := by
  replace hInjective28 := fun a h => integral_iff_mem.1 ((hInjective28 T m V p G x).2 I τ c ⟨a, h⟩).1
  obtain ⟨u, v, _, μ, l, h⟩ := h
  obtain ⟨i, o⟩ := exists_coordinate_valuation_eq_one G u
  obtain ⟨e, k, k', d1, d2, q, y⟩ := mul_sum_eq_neg_of_tagged G n l l (m.mem_integral_iff.1 a).1 ((IsTrivialOn _).pow_mem (mem_invariants_of_le2 inf_le_left (m.z_mem_invariants i)) j) d (isHomogeneous_coord_pow i j) rfl
  replace y := y s Φ b
  have hSumMem : ∀ k : _ → m.A V ⊤, τ (∑ a, Φ (k a).1 * μ a) ∈ integralPowerSeries V _ := fun k => map_sum τ _ _ ▸ sum_mem fun a _ => map_mul τ _ _ ▸
    mul_mem (integral_iff_mem.1 (integral_of_generators_integral (τ.comp (Φ : T.R →ₐ[AlgNumbers] T.R)) z (k a).2)) (hInjective28 _ (l a).1)
  set D := ∑ a, Φ (k a).1 * μ a
  have hTauDNe : τ D ≠ 0 := fun t => have t := (W.2 D (integral_iff_mem.2 (hSumMem k))).2.2 (t ▸ block_zero); q (h e k d1 t) (h e k' d2 (by
    simpa only [y, Valuation.map_neg, map_mul w.valuation, map_pow, o, one_pow, one_mul] using valuation_mul_lt_one_right (mem_of_integral3 u a) t))
  have D1 : τ f * τ D ∈ integralPowerSeries V _ := by
    rw [← map_mul, ← map_mul, ← map_neg] at y
    rw [← map_mul, iota_injective y, map_neg, map_mul]; exact neg_mem (mul_mem (hInjective28 _ (pow_mem (m.z_mem2 V i) j)) (hSumMem k'))
  obtain ⟨P, hPSpec, hPEval⟩ := (m.mem_integral_iff.1 a).2
  have := NoZeroDivisors.to_isDomain (productCoeff T ℂ)
  refine exists_bezout_on_zero_locus V _ _ (τ (D ^ P.natDegree)) (by simp [hTauDNe]) (fun a => ⟨(exists_theta_specialSet T m V p G x I τ c).1 r _ a, (exists_theta_specialSet T m V p G x I τ c).1 r _ a⟩) fun N => ?_
  rw [← map_pow, ← Polynomial.aeval_X_pow (R := m.A V ⊤) f, ← Polynomial.aeval_modByMonic_eq_self_of_root (q := P) hPEval,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hPSpec)), map_sum, Finset.mul_sum]
  refine integral_iff_mem.2 (sum_mem fun a t => ?_)
  obtain ⟨a', t⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 t)
  convert mul_mem (mul_mem (hInjective28 _ ((Polynomial.X ^ N %ₘ P).coeff a).2) (pow_mem D1 a)) (pow_mem (hSumMem k) a') using 1
  rw [t, Subring.smul_def, smul_eq_mul]; simp only [map_mul, map_pow]; ring
theorem frobenius_minor_valuation_lt_one (p0 : p ≠ 0) (b : encodedChartWitness s g Φ) (h : IsAdmissibleData2 m V p x (g • x)) (k : ∀ i, T.ev x (e * Φ (m.z i)) ∈ V) (i l : m.κ) :
    V.valuation (T.ev x (e * frobeniusCrossTerm p Φ i l)) < 1 := by
  obtain ⟨-, u, h⟩ := h
  convert V.valuation.map_sub_lt (valuation_mul_lt_one_right (k l) (h i)) (valuation_mul_lt_one_right (k i) (h l)) using 2
  simp only [map_mul, map_sub, map_pow, b _ _, termModel.ev_smul_z]; ring
theorem SeparatedByPoints.exists_pow_mul_mem_B_bot (S : SeparatedByPoints m V e w (m.Γ ⊓ powAct g m.Γ)) (G : TaggedIndex m V p) (binaryEncode : totalVGram) (b : encodedChartWitness s g Φ) (F : IsFrobeniusLiftAt m V p Φ w) :
    ∃ N : ℕ, ∀ i, e ^ N * Φ (m.z i) ∈ m.B V ⊥ := by
  choose N k using fun i => S.scale2 G binaryEncode (map_mem_invariants_inf_conj b (m.z_mem_invariants i)) (F.mem i)
  refine ⟨∑ i, N i, fun i => ?_⟩
  obtain ⟨a, t⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (f := N) (fun _ _ => zero_le) (Finset.mem_univ i))
  rw [t, pow_add, mul_assoc]; exact mem_B_bot (mul_mem (pow_mem S.mem a) (k i))
theorem valuation_ev_smul_of_homogeneous2 (d : T.extendedDegree j f) (u : V.valuation t.1 = 1) : V.valuation (T.ev (t • x) f) = V.valuation (T.ev x f) := by
  rw [show T.ev (t • x) f = _ from d t x]; simp [u]

theorem quintic_arith_bound (binaryEncode : totalVGram) (ge : PrimeToPTorsionGeneration) (hInjective28 : GoodPointStatement) (hProd5 : GaloisEquivThetaRatios) (exists_bezout_on_zero_locus : integral_of_bounded_denominator_powers) (exists_theta_specialSet : expansion_coeff_algebraic_and_equivariant) : hNPos4 := by
  classical
  intro T m V p G 𝓗 δ s Φ x I τ Δ B a b fx c r hRSpec h
  have ⟨_, _, _, _, K⟩ := G.2
  obtain ⟨S, -, hS⟩ := B.2
  let Y : T.G → Set T.X := fun t => {y | ∃ η η' γ, ∃ u : ℂˣ, PrimeFieldClosure2 m V (.zpowers η) ∧ PrimeFieldClosure2 m V (.zpowers η') ∧ t * γ ∈ 𝓗 ∧
    IsAdmissibleData2 m V p (η • x) (η' • x) ∧ γ ∈ m.Γ ∧ t * γ * η = η' * δ ∧ V.valuation u.1 = 1 ∧ y = u • γ • η • x}
  have chosenPoint : ∀ t, ∀ y ∈ Y t, m.CoordinateFamily V y := by
    rintro t _ ⟨η, η', γ, u, -, -, -, f, l, -, v, rfl⟩
    exact (f.1.smul l).eq_one_of_unit v
  obtain ⟨t, d⟩ : ∃ t, ∀ a : m.A V ⊤, (∀ y ∈ Y t, V.valuation (T.ev y a.1) < 1) → a ∈ m.toFamily2 V ⊤ := by_contra fun n => by
    choose f f1 f2 using fun t => show ∃ a : m.A V ⊤, (∀ y ∈ Y t, V.valuation (T.ev y a.1) < 1) ∧ a ∉ m.toFamily2 V ⊤ from
      by_contra fun z => n ⟨t, fun a k => by_contra fun l => z ⟨a, k, l⟩⟩
    have := K.paired_common_condition_proof
    obtain ⟨t, -, k⟩ := Ideal.IsPrime.prod_mem_iff.1 (hRSpec (∏ t ∈ S, f t) fun η l u v => by
      obtain ⟨η', k, k', q, z⟩ := h η l
      obtain ⟨t, t1, t2⟩ := hS _ q
      have y : _ ∈ Y t := ⟨η, η', _, u, k, k', by simpa using q, z, t2, by group, v, rfl⟩
      rw [← ev_smul_of_mem_invariants (m.mem_invariants_of_mem_A (∏ t ∈ S, f t).2) t2, T.stabilizer_proj_eq_of_cond_indep, ← Finset.mul_prod_erase S f t1, MulMemClass.coe_mul, map_mul (T.ev _)]
      exact small (f1 t _ y) (m.ev_mem_of_coords_mem (chosenPoint t _ y).1 _ (Subtype.property _)))
    exact f2 t k
  have hBT := encoded_witness_trans_rho b t
  set slicePoint_one_add_smul := Φ.trans (T.ρ (t⁻¹ * δ))
  have mv : ∀ {η η' γ : T.G}, t * γ * η = η' * δ → s • t • γ • η • x = η' • x := fun q => by
    rw [← mul_smul t, ← mul_smul (t * _), q, mul_smul, ← T.stabilizer_proj_eq_of_cond_indep, fx]
  obtain ⟨w₀, F₀, k₀⟩ := sum_product_of_injective_placement G hBT (Y t) (fun y k => ⟨chosenPoint t y k, by
    obtain ⟨η, η', γ, u, -, k', -, f, l, q, v, rfl⟩ := k
    have o := ((k' _ (Subgroup.mem_zpowers η')).1.2 x).2 c.1
    refine ⟨by rw [T.stabilizer_proj_eq_of_cond_indep, smul_comm s u, mv q]; exact o.eq_one_of_unit v, fun i n => ?_⟩
    rw [valuation_ev_smul_of_homogeneous2 (frob_difference_degree_and_invariant hBT i n).1 v, ← one_mul (frobeniusCrossTerm p slicePoint_one_add_smul i n)]
    obtain ⟨f, u, z⟩ := f
    refine frobenius_minor_valuation_lt_one G.1.ne_zero hBT ⟨f.smul l, u * s, fun i => ?_⟩ (fun i => by rw [one_mul, hBT, mv q]; exact o.1 i) i n
    rw [mul_assoc, ← termModel.ev_smul_z, mv q, ev_smul_of_mem_invariants (m.z_mem_invariants i) l]; exact z i⟩) d
  have hTMem : t ∈ 𝓗 := by
    obtain ⟨_, ⟨_, _, γ, _, -, -, q, -, l, -⟩, -⟩ := k₀ 1 (one_mem _) (by simp)
    simpa using (B.1 _ q _ (inv_mem l)).2
  obtain ⟨e, S₀⟩ := (F₀.exists_scaled_trace_projection G (finiteIndex_inv_lt_and_mem B hTMem).1 hBT (F₀.generatorInAdjoin ge hInjective28 G hBT)).sector_and_auxiliary_inputs F₀.hModel14 (inf_conj_mem_open t) inf_le_left
  obtain ⟨_, ⟨η, η', γ, u, k, k', hPairData, f, l, q, v, rfl⟩, e1⟩ := k₀ e (mem_B_bot S₀.mem) S₀.one
  obtain ⟨j, hDeg⟩ := S₀.dg
  rw [valuation_ev_smul_of_homogeneous2 hDeg v] at e1
  obtain ⟨I', τ', c'⟩ := (hInjective28 T m V p G _).1 f.1
  let Φ' := slicePoint_one_add_smul.trans (T.ρ γ⁻¹)
  have b' : encodedChartWitness s (t * γ) Φ' := fun y f => by rw [AlgEquiv.trans_apply, ev_rho, hBT, inv_inv, mul_smul]
  have key : ∀ w, LaurentPoly m V τ w → (∀ i, rescaleRange V (τ (Φ (m.z i)))) ∧ IsResidueIndependent m V p Φ w ∧ IsFrobeniusLiftAt m V p Φ w := fun w W => by
    obtain ⟨z, J, F⟩ := trans ge hInjective28 G b b' q k k' c c' (fx.symm ▸ c.1) W fun i => ⟨(S₀.integral_and_block_of_mem G binaryEncode hInjective28 (chart_smul G c' l) e1
      (map_mem_invariants_inf_conj hBT (m.z_mem_invariants i)) (F₀.mem i)).1, fun n => by
        simpa [Φ', m.z_mem_invariants _ _ (inv_mem l), -map_inv] using (S₀.integral_and_block_of_mem G binaryEncode hInjective28 (chart_smul G c' l) e1 (frob_difference_degree_and_invariant hBT i n).2 (mem_of_valuation_lt_one (F₀.fr i n))).2 (F₀.fr i n)⟩
    have o := fun i => (W.2 _ (z i)).1
    obtain ⟨γ', l', q', y⟩ := model_hom_ext_of_projection G B a hPairData b b' J (F.generatorInAdjoin ge hInjective28 G b')
    refine ⟨z, J, W.1, o, ⟨I 0, valuation_eq_one_of_unit_constantCoeff W (z _) (by rw [c.2.2.1, b, fx]; exact valuation_eval_first_coord_eq_one G c)⟩, fun i n => y _ _ (frob_difference_degree_and_invariant b i n).2 (frob_difference_degree_and_invariant b i n).1 ?_ ?_⟩
    · simp only [map_sub, map_mul, map_pow]
      exact sub_mem (mul_mem (o i) (pow_mem (coord_mem_of_gaussian W.1 n) p)) (mul_mem (o n) (pow_mem (coord_mem_of_gaussian W.1 i) p))
    · simpa only [map_sub (T.ρ γ'), map_mul (T.ρ γ'), map_pow (T.ρ γ'), rho_eq_on_points b b' q', m.z_mem_invariants _ _ l'] using F.fr i n
  have iA := fun a h => ((hInjective28 T m V p G x).2 I τ c ⟨a, h⟩).1
  obtain ⟨w, W, -⟩ := exists_adapted_valuation3 hInjective28 G c
  refine ⟨⟨⟨c, r⟩, ⟨b, fx⟩, fun i => ⟨(key w W).1 i, fun n => (W.2 _ ?_).2.1 ((key w W).2.2.fr i n)⟩⟩, fun w W => ?_⟩
  · rw [map_sub, map_mul, map_mul]
    exact integral_sub6 (integral_mul3 ((key w W).1 i) (iA _ (pow_mem (m.z_mem2 V n) p))) (integral_mul3 ((key w W).1 n) (iA _ (pow_mem (m.z_mem2 V i) p)))
  obtain ⟨z, J, F⟩ := key w W
  obtain ⟨N, hNSpec⟩ := S₀.exists_pow_mul_mem_B_bot G binaryEncode hBT F₀
  have H : ∀ f ∈ m.B V ⊥, T.ρ η⁻¹ (T.ρ γ⁻¹ f) ∈ m.B V ⊥ := fun f y =>
    ((k _ (inv_mem (Subgroup.mem_zpowers η))).1.1 _).2 (rho_mem_B_bot (inv_mem l) y)
  set e₁ := T.ρ η⁻¹ (T.ρ γ⁻¹ (e ^ N)) with he
  have e2 : ∀ i, e₁ * Φ (m.z i) ∈ m.B V ⊥ := fun i => by
    let Θ : T.R →+* T.R := Φ'.trans (T.ρ η⁻¹)
    have := m.isIntegral_map (m' := m) (slotDegree Θ e₁) (fun a y => mem_B_bot_iff_isIntegral.1 (m.aLeM (S := (m.B V ⊥).comap (slotDegree Θ e₁)) (fun a y => by
      rw [Subring.mem_comap, slotEval_of_homogeneous _ _ (homogeneous_algebraMap a)]; simpa [Θ] using m.A_top_le_B bot_le (m.algebraMap_mem5 y)) (fun i => by
      rw [Subring.mem_comap, slotEval_of_homogeneous _ _ (m.hOneLeZ2 i), pow_one, mul_comm]; simpa [he, Θ, Φ'] using H _ (hNSpec i)) y))
      (mem_B_bot_iff_isIntegral.1 (((k' _ (Subgroup.mem_zpowers η')).1.1 _).2 (m.A_top_le_B bot_le (m.z_mem2 V i))))
    rw [slotEval_of_homogeneous _ _ (homogeneous_rho (m.hOneLeZ2 i)), pow_one, mul_comm] at this
    convert mem_B_bot_iff_isIntegral.2 this using 2
    exact eq_of_agree_on_eigenvectors fun y => ((ev_rho _ _ (Φ' _)).trans (by rw [b', b, inv_inv, ← mul_smul (t * γ), q, mul_smul, ← T.stabilizer_proj_eq_of_cond_indep, T.ev_smul_action])).symm
  obtain ⟨e₂, g1, g2, hComp10, hE2Spec⟩ := dropUnit (H := m.Γ ⊓ powAct δ m.Γ) inf_le_left (H _ (mem_B_bot (pow_mem S₀.mem N))) (T.ev x : T.R →+* ℂ)
    (fun _ => termModel.ev_mem c.1.1) (by simp [ev_rho, e1, -map_inv])
  obtain ⟨j₂, hComp10⟩ := hComp10 _ (homogeneous_rho (homogeneous_rho (extended_degree_pow hDeg N)))
  have hMulMem : ∀ i, e₂ * Φ (m.z i) ∈ m.B V (m.Γ ⊓ powAct δ m.Γ) := fun i => m.mem_integral_iff.2 ⟨(IsTrivialOn _).mul_mem (m.mem_integral_iff.1 g1).1 (map_mem_invariants_inf_conj b (m.z_mem_invariants i)),
    mem_B_bot_iff_isIntegral.1 (hE2Spec ((m.B V ⊥).toAddSubmonoid.comap (AddMonoidHom.mulRight (Φ (m.z i)))) fun γ l a y => show _ * a * _ ∈ m.B V ⊥ by
      rw [mul_right_comm, ← map_mem_invariants_inf_conj b (m.z_mem_invariants i) γ l, ← map_mul]; exact mul_mem (rho_mem_B_bot l.1 (e2 i)) y)⟩
  obtain ⟨χ, hChiSupp, hChiEq⟩ := (termModel.membership_iff.1 c.1).2
  have hProdMem := mul_mem g1 (prod_mem (t := χ.support) fun i _ => hMulMem i)
  have E2 := degree_mul4 hComp10 (isHomogeneous_prod2 χ.support fun i _ => degree_mul4 hComp10 ((isHomogeneous_map_iff b).2 (m.hOneLeZ2 i)))
  obtain ⟨e₃, S₃⟩ := (F.exists_scaled_trace_projection G (finiteIndex_inv_lt_and_mem B a).1 b J).sector_and_auxiliary_inputs W.1 (inf_conj_mem_open δ) inf_le_left
  obtain ⟨n, h, h1, u, u1, h2, hUSpec, h3⟩ := S₃.exists_homogeneous_approximation G hProd5 c hProdMem E2
  have hB := sub_mem (mul_mem (m.A_top_le_B inf_le_left u1) hProdMem) (m.A_top_le_B inf_le_left h1)
  refine ⟨n, h, h1, h2, ?_, fun y v o => ?_⟩
  · have := (W.2 _ (by
      rw [map_sub, map_mul]; exact integral_sub6 (integral_mul3 (iA _ u1) (integral_of_bounded_degree_mem hInjective28 exists_bezout_on_zero_locus exists_theta_specialSet G (finiteIndex_inv_lt_and_mem B a).1 b c r z W J hProdMem E2)) (iA _ h1))).2.1 h3 0
    rw [coeff_zero_eq_constantCoeff, c.2.2.1, map_sub, Valuation.map_sub_swap] at this
    refine valuation_eq_one_of_sub_lt_one ?_ this
    replace g2 : V.valuation (T.ev x e₂) = 1 := g2
    simp only [map_mul, map_prod, hUSpec, g2, b _ _, fx, one_mul]
    exact Finset.prod_eq_one hChiEq
  have t := fun i => termModel.ev_mem o.1.1 (hMulMem i)
  have := valuation_eq_one_of_sub_lt_one v (map_sub (T.ev y) _ _ ▸ o.2 _ hB h3)
  simp only [map_mul (T.ev y) u, map_mul (T.ev y) e₂ (∏ _ ∈ _, _), map_prod (T.ev y)] at this
  have P := prod_mem (t := χ.support) fun i _ => t i
  obtain ⟨v1, v2⟩ := valuation_eq_one_of_mul_eq_one5 (termModel.ev_mem o.1.1 g1) P (valuation_eq_one_of_mul_eq_one5 (m.ev_mem_of_coords_mem o.1.1 _ u1) (mul_mem (termModel.ev_mem o.1.1 g1) P) this).2
  simp only [map_mul (T.ev y), b _ _] at t v2
  refine ⟨termModel.membership_iff.2 ⟨fun i => mem_of_mul_mem_of_valuation_eq_one3 v1 (t i), χ, hChiSupp, fun i y => valuation_mul_of_valuation_eq_one v1 ▸ ?_⟩, e₂, g1, v1, hMulMem⟩
  rw [← Finset.mul_prod_erase _ _ y] at v2
  exact (valuation_eq_one_of_mul_eq_one5 (t i) (prod_mem fun i _ => t i) v2).1

end PureShimura2.hwLe
