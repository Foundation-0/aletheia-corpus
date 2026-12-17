/- Reading edition
Builds substituted jets by shifting variables in power series expansions, proving constant
terms, Taylor-series form, algebraicity and integrality of coefficients, injectivity of
jets, and integrality of stabilizer-invariant functions under valuation hypotheses.
-/

import P.PureShimura.E.EtaleIntegralityOfJets

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Lattice3.P
open MvPowerSeries PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.ModPFrobenius PureShimura2.ModPFrobenius.P PureShimura2.AsympMonotone.T
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : LayeredIndex m} {τ : ExponentVector T}
variable {s : ℂˣ} {g : T.G} {Φ : IsIntegralAutomorph T}

theorem valuation_prime_lt_one4 (G : TaggedIndex m V p) : V.valuation p < 1 := let ⟨_, _, _, _, _, h⟩ := G; h.exists_poly_derivation_extends.1
theorem rho_conj (b : encodedChartWitness s g Φ) (γ : T.G) (f : T.R) : T.ρ γ (Φ f) = Φ (T.ρ (g * γ * g⁻¹) f) := eq_of_agree_on_eigenvectors fun y => by
  rw [ev_rho, b, b, ev_rho, T.stabilizer_proj_eq_of_cond_indep]; simp [mul_smul]
theorem fixed_of_mem_invariant (b : encodedChartWitness s g Φ) {f : T.R} (h : f ∈ T.fixedPoints A) : Φ f ∈ T.fixedPoints (powAct g A) := fun γ r => (rho_conj b γ f).trans (congrArg Φ (h _ r))
theorem degree_preserved (b : encodedChartWitness s g Φ) {j : ℕ} {f : T.R} (h : T.extendedDegree j f) : T.extendedDegree j (Φ f) := fun t y => by
  simp only [b _ f, T.stabilizer_proj_eq_of_cond_indep, smul_smul, mul_comm s t]; simpa only [smul_smul] using h t (s • g • y)
theorem conj_mem_open (o : A ∈ T.Op) (g : T.G) : powAct g A ∈ T.Op := (T.up _ ((T.up A o).2.2 g⁻¹)).1 _ (by
  rintro _ ⟨a, r, rfl⟩; simpa [mul_assoc] using r)
theorem mem_of_fixes (x : T.X) (o : A ∈ T.Op) (le : A ≤ m.Γ) (a : g ∈ m.Γ) (h : ∀ f ∈ T.fixedPoints A, T.ρ g f = f) : g ∈ A :=
  m.mem_of_ev_invariant (x := x) o le a fun f r => by rw [← T.ev_smul_action g f x, h f r]
theorem left_common_of_level_four_rigidity {H : Subgroup T.G} (le : H ≤ m.Γ) (o : A ∈ T.Op) : ∃ (ι : Type) (_ : Fintype ι) (γ : ι → T.G), (∀ i, γ i ∈ H) ∧
    (∃ i, γ i ∈ A) ∧ ∀ f ∈ T.fixedPoints A, (∀ h ∈ H, ∃ i, T.ρ h f = T.ρ (γ i) f) ∧ ∑ i, T.ρ (γ i) f ∈ T.fixedPoints H ∧
      ∏ i, T.ρ (γ i) f ∈ T.fixedPoints H := by
  haveI : (A.subgroupOf H).FiniteIndex := ⟨mt (Subgroup.relIndex_eq_zero_of_le_right le) (m.op.2 A o)⟩
  haveI := Fintype.ofFinite (H ⧸ A.subgroupOf H)
  refine ⟨H ⧸ A.subgroupOf H, inferInstance, fun q => q.out, fun q => q.out.2, ⟨(1 : H), ?_⟩, fun f r => ?_⟩
  · obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) 1
    simp only [e, one_mul]; exact t.2
  have k : ∀ h : H, T.ρ (h : H ⧸ A.subgroupOf H).out f = T.ρ h f := fun h => by
    obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) h
    rw [e]; exact (rho_mul_apply _ _ _).trans (congrArg _ (r _ t.2))
  have k' : ∀ (h : H) (q : H ⧸ A.subgroupOf H), T.ρ h (T.ρ q.out f) = T.ρ (MulAction.toPerm h q).out f := fun h q => by
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, k]; exact (rho_mul_apply _ _ f).symm
  exact ⟨fun h a => ⟨_, (k ⟨h, a⟩).symm⟩, fun h a => (map_sum _ _ _).trans (Fintype.sum_equiv _ _ _ (k' ⟨h, a⟩)),
    fun h a => (map_prod _ _ _).trans (Fintype.prod_equiv _ _ _ (k' ⟨h, a⟩))⟩
theorem exists_good_translate_holds : exists_translate_compatible_reduction := by
  rintro T m V p ⟨-, _, _, _, -, h⟩ w u A o y t
  obtain ⟨B, i, l⟩ := m.exists_normal_level_subgroup o
  obtain ⟨ι, _, a, a1, ⟨i₀, a2⟩, a3⟩ := left_common_of_level_four_rigidity (m := m) le_rfl l.op
  obtain ⟨q, _, e⟩ := u.lieCenter B
  choose R hSizeBound8 hVolumeBound using fun j => exists_prime_of_point_in_valuation (A := B) (t.smul (inv_mem (a1 j))).1
  obtain ⟨j, -, r⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := R) i₀ i₀ (fun i _ _ _ => hSizeBound8 i) (I := q)).1 fun b hb => by
    have n := (e (∏ i, ⟨_, l.diagonal_equalizer_stable V (a1 i) b.2⟩)).1 (q.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
      ((Subtype.ext ((m.mem_integral_iff.1 b.2).1 _ a2) : ⟨_, l.diagonal_equalizer_stable V (a1 i₀) b.2⟩ = b).symm ▸ hb))
    rw [SubmonoidClass.coe_finset_prod] at n
    by_contra z
    refine (exists_coordinate_polynomial t.1 ((u ⟨_, h.inv2 (a3 _ (m.mem_integral_iff.1 b.2).1).2.2 (m.mem_integral_iff.1 (prod_mem fun i _ => l.diagonal_equalizer_stable V (a1 i) b.2)).2⟩).2.1 n)).ne ?_
    rw [map_prod, map_prod]
    exact Finset.prod_eq_one fun i k => (valuation_eq_one_iff6 V (ev_mem t.1 (l.diagonal_equalizer_stable V (a1 i) b.2))).2 fun v =>
      z (Set.mem_biUnion k ((hVolumeBound i b).2 (ev_rho (a i) y b.1 ▸ v)))
  exact ⟨_, inv_mem (a1 j), t.smul (inv_mem (a1 j)), fun f k b => (hVolumeBound j _).1 (r ((e ⟨f, mem_of_le4 i k⟩).2 b))⟩
def HasLocalProductExpansion (m : T.termModel) (E : Set T.R) : Subgroup T.G where
  carrier := {γ | γ ∈ m.Γ ∧ ∀ e ∈ E, T.ρ γ e = e}
  mul_mem' a b := ⟨mul_mem a.1 b.1, fun e r => by rw [rho_mul_apply, b.2 e r, a.2 e r]⟩
  one_mem' := ⟨one_mem _, fun e _ => by simp⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, fun e r => (T.ρ γ).injective (by rw [rho_rho_inv, a.2 e r])⟩
theorem valuation_eq_one_at_basepoint (G : TaggedIndex m V p) (c : IsGoodPoint4 m V x I τ) :
    V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1 ∧ V.valuation (T.ev x (m.z (I 0))) = 1 := by
  obtain ⟨d, -, u⟩ := c.2.1
  have l := fun a h => (V.valuation_le_one_iff _).2 (m.ev_mem_of_coords_mem (K := ⊤) c.1.1 a h)
  rw [logHeight2, map_mul, map_mul] at u
  have a := eq_one_of_one_le_mul_right (l _ (m.monomial_mem2 V d)) (l _ (mul_mem (m.z_mem2 V _) (jacobian_mem_coordAlgebra G I))) u.ge
  exact ⟨a, eq_one_of_one_le_mul_left (l _ (m.z_mem2 V _)) (l _ (jacobian_mem_coordAlgebra G I)) (by rw [← map_mul, ← map_mul, a])⟩
variable (inj : GoodPointStatement) (G : TaggedIndex m V p) (c : IsGoodPoint4 m V x I τ)
include inj G c
theorem integral_tau {a : T.R} (h : a ∈ m.A V ⊤) : rescaleRange V (τ a) := ((inj T m V p G x).2 I τ c ⟨a, h⟩).1
theorem eq_zero_of_apply {f : T.R} (h : τ f = 0) : f = 0 := by
  obtain ⟨w, u, k⟩ := framework_mem_of_intertwine inj T m V p G x I τ c
  obtain ⟨-, _, _, _, -, hRelation3⟩ := G
  obtain ⟨a, e⟩ := hRelation3.val u (T.ι f)
  obtain rfl | a0 := eq_or_ne a 0
  · exact (map_eq_zero_iff _ iota_injective).1 (by simpa using e)
  have z : τ (algebraMap AlgNumbers _ a⁻¹ * f) = 0 := by rw [map_mul, h, mul_zero]
  have := (k _ (by rw [z]; exact fun _ => zero_mem _)).2.2 (by rw [z]; exact fun _ => by simp)
  rw [map_mul, map_mul, e, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel₀ a0, map_one, map_one, map_one] at this
  exact absurd this (lt_irrefl _)
theorem integral_jet_of_stabilizer_invariant (r : m.CoordinatesIn AlgNumbers x) {E : Set T.R} (fin : E.Finite) (hE : ∀ e ∈ E, rescaleRange V (τ e)) {f : T.R} (h : f ∈ T.fixedPoints (HasLocalProductExpansion m E))
    (i : IsIntegral (m.A V ⊤) f) : rescaleRange V (τ f) := by
  let S := (integralPowerSeries2 V _).comap (τ : T.R →+* productCoeff T ℂ)
  have pS : ∀ n : ℕ, (p : T.R) ^ n ∈ S := fun n => pow_mem (natCast_mem S p) n
  have k : ∀ y ∈ Subring.closure (T.ι '' ((T.constantLift ⊤ ⊤ : Set T.R) ∪ (.range m.z ∪ E))), ∃ (n : ℕ) (a : T.R), p ^ n * a ∈ S ∧ T.ι a = y :=
    fun y t => Subring.closure_induction (by
      rintro _ ⟨_, ⟨a, -, rfl⟩ | ⟨j, rfl⟩ | t, rfl⟩
      · obtain ⟨n, q⟩ := exists_pow_mul_mem7 V G.1 (valuation_prime_lt_one4 G) (mem_algebraicClosure_iff.1 a.2)
        exact ⟨n, _, mem_integralPowerSeries_iff.2 (integral_tau inj G c (by simpa using m.algebraMap_mem5 (c := p ^ n * a) (by simpa using q))), rfl⟩
      · exact ⟨0, _, mul_mem (pS 0) (mem_integralPowerSeries_iff.2 (integral_tau inj G c (m.z_mem2 V j))), rfl⟩
      · exact ⟨0, _, mul_mem (pS 0) (mem_integralPowerSeries_iff.2 (hE _ t)), rfl⟩) ⟨0, 0, by simp, map_zero _⟩ ⟨0, 1, by simp, map_one _⟩ (by
      rintro _ _ - - ⟨n, a, u, rfl⟩ ⟨n', a', u', rfl⟩
      exact ⟨n + n', a + a', by convert add_mem (mul_mem (pS n') u) (mul_mem (pS n) u') using 1; ring, map_add _ _ _⟩) (by
      rintro _ - ⟨n, a, u, rfl⟩
      exact ⟨n, -a, by simpa using u, map_neg _ _⟩) (by
      rintro _ _ - - ⟨n, a, u, rfl⟩ ⟨n', a', u', rfl⟩
      exact ⟨n + n', a * a', by convert mul_mem u u' using 1; ring, map_mul _ _ _⟩) t
  obtain ⟨y, hy, y', hy', e⟩ := Subfield.mem_closure_iff.1 (finite_family_lemma T m E f fin fun γ a b => h γ ⟨a, b⟩)
  obtain ⟨n, a, u, rfl⟩ := k y hy
  obtain ⟨n', b, u', rfl⟩ := k y' hy'
  obtain rfl | exists_injective_family_of_distinct_fibers := eq_or_ne b 0
  · rw [map_zero, div_zero] at e
    rw [(map_eq_zero_iff _ iota_injective).1 e.symm, map_zero]; exact fun _ => zero_mem _
  obtain rfl : a = f * b := iota_injective (by rw [map_mul, ← e, div_mul_cancel₀ _ ((map_ne_zero_iff _ iota_injective).2 exists_injective_family_of_distinct_fibers)])
  obtain ⟨Q, hQNe, hQMem, hQfMem⟩ : ∃ Q, Q ≠ 0 ∧ Q ∈ S ∧ Q * f ∈ S := ⟨p ^ n * (p ^ n' * b), by simp [G.1.ne_zero, exists_injective_family_of_distinct_fibers], mul_mem (pS n) u',
    by convert mul_mem (pS n') u using 1; ring⟩
  obtain ⟨P, hPSpec, hPEval⟩ := i
  refine integral_of_bounded_multiples V _ _ (τ (Q ^ P.natDegree)) (fun z => pow_ne_zero _ hQNe (eq_zero_of_apply inj G c z)) (fun a => ⟨coeff_jet_algebraic G c r _ a, coeff_jet_algebraic G c r _ a⟩)
    fun n => mem_integralPowerSeries_iff.1 ?_
  rw [← map_pow, ← map_mul]
  change _ * _ ∈ S
  rw [← Polynomial.aeval_X_pow (R := m.A V ⊤) (x := f), ← Polynomial.aeval_modByMonic_eq_self_of_root (q := P) hPEval,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hPSpec)), Finset.mul_sum]
  refine sum_mem fun j t => ?_
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_lt_succ (Finset.mem_range.1 t))
  rw [Algebra.smul_def, mul_left_comm, e, pow_add, mul_assoc, ← mul_pow]
  exact mul_mem (mem_integralPowerSeries_iff.2 (integral_tau inj G c (Subtype.property _))) (mul_mem (pow_mem hQMem _) (pow_mem hQfMem _))
omit inj G c
def coordSeriesVector (n : ℕ) : Fin (n + 1) → MvPowerSeries (Fin n) ℂ := Fin.cons 0 MvPowerSeries.X
theorem constantCoeff_shiftVars (n : ℕ) : ∀ b, constantCoeff (coordSeriesVector n b) = 0 := Fin.cases (map_zero _) fun _ => constantCoeff_X _
theorem shiftVars_mem_range (n : ℕ) : ∀ b, coordSeriesVector n b ∈ (map (integralEmbedding V)).range := Fin.cases (zero_mem _) fun b => ⟨.X b, map_X _ _⟩
def hbStep {σ σ' : Type} [Finite σ] {a : σ → MvPowerSeries σ' ℂ} (z : ∀ b, constantCoeff (a b) = 0) (τ : T.R →ₐ[AlgNumbers] MvPowerSeries σ ℂ) :
    T.R →ₐ[AlgNumbers] MvPowerSeries σ' ℂ := ((substAlgHom (hasSubst_of_constantCoeff_zero z)).restrictScalars AlgNumbers).comp τ
section
variable {σ σ' : Type} [Finite σ] {a : σ → MvPowerSeries σ' ℂ} (z : ∀ b, constantCoeff (a b) = 0) (τ : T.R →ₐ[AlgNumbers] MvPowerSeries σ ℂ)
theorem apply_eq_subst (f : T.R) : hbStep z τ f = subst a (τ f) := substAlgHom_apply (hasSubst_of_constantCoeff_zero z) (τ f)
theorem substJet_const_add {f : T.R} {y : ℂ} {F} (h : τ f = C y + F) : hbStep z τ f = C y + subst a F := by
  rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero z)]
  exact (congrArg (substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero z)) h).trans ((map_add _ _ _).trans (congrArg (· + _)
    ((substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero z)).commutes y)))
theorem constantCoeff_substJet (f : T.R) : constantCoeff (hbStep z τ f) = constantCoeff (τ f) := by
  rw [substJet_const_add z τ (add_sub_cancel (C (constantCoeff (τ f))) _).symm, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero z) z (by simp), add_zero]
theorem substJet_eq_const_add_var {f : T.R} {y : ℂ} {b} (h : τ f = C y + .X b) : hbStep z τ f = C y + a b := by
  rw [substJet_const_add z τ h, subst_X (hasSubst_of_constantCoeff_zero z)]
end
abbrev certificateBoxes (τ : ExponentVector T) := hbStep (constantCoeff_shiftVars T.n) τ
theorem substJet_isTaylorSeries (t : InputCodeIndex m x I τ) : T.IsLocalExpansion x (m.z (I 0)) (fun b => m.z (I b.succ)) (certificateBoxes τ) :=
  ⟨fun f => (constantCoeff_substJet _ _ f).trans (t.1 f), (substJet_eq_const_add_var _ _ (t.2 0)).trans (add_zero _), fun b => substJet_eq_const_add_var _ _ (t.2 b.succ)⟩
theorem substJet_mem_range (G : TaggedIndex m V p) (c : IsGoodPoint4 m V x I τ) (r : m.CoordinatesIn AlgNumbers x) {f : T.R} (h : rescaleRange V (τ f)) : certificateBoxes τ f ∈ (map (integralEmbedding V)).range :=
  apply_eq_subst _ τ f ▸ subst_mem_range_map integralEmbedding_injective (constantCoeff_shiftVars _) (shiftVars_mem_range _) (mem_range_map_iff2.2 ⟨h, coeff_jet_algebraic G c r f⟩)
theorem coeff_substJet_algebraic (G : TaggedIndex m V p) (c : IsGoodPoint4 m V x I τ) (r : m.CoordinatesIn AlgNumbers x) (f : T.R) (a) : coeff a (certificateBoxes τ f) ∈ AlgNumbers := by
  have k : ∀ {σ : Type} {F : MvPowerSeries σ ℂ}, F ∈ (map (algebraMap AlgNumbers ℂ)).range ↔ ∀ a, coeff a F ∈ AlgNumbers :=
    mem_range_map_iff_coeff.trans (forall_congr' fun _ => ⟨fun ⟨y, e⟩ => e ▸ y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩)
  exact k.1 (apply_eq_subst _ τ f ▸ subst_mem_range_map Subtype.val_injective (constantCoeff_shiftVars _) (fun b => k.2 (mem_range_map_iff2.1 (shiftVars_mem_range (V := V) _ b)).2)
    (k.2 (coeff_jet_algebraic G c r f))) a
theorem factorial_coeff_valuation_small (pu : EtaleCriterionStatement) (G : TaggedIndex m V p) (c : IsGoodPoint4 m V x I τ) (r : m.CoordinatesIn AlgNumbers x) (l : logT m A) (h : ∀ f ∈ m.B V A, rescaleRange V (certificateBoxes τ f)) :
    m.EtaleIdentityChart V A := let ⟨hp, K, π, s, d, hRelation3⟩ := G
  pu T m V K π s p hp d hRelation3 A l.1 l.2.1 l.2.2 (.inr ⟨x, I, certificateBoxes τ, c.1, r, (valuation_eq_one_at_basepoint ⟨hp, K, π, s, d, hRelation3⟩ c).1, substJet_isTaylorSeries c.2.2, h⟩)
theorem integral_invariants_holds (pu : EtaleCriterionStatement) (inj : GoodPointStatement) : exists_etale_subgroup_with_invariants := by
  intro T m V p G x I τ c r E h
  obtain ⟨A, l, k⟩ := m.level_bound fun e : E => e.1
  obtain ⟨ι, _, γ, -, -, q⟩ := left_common_of_level_four_rigidity (m := m) le_rfl l.op
  let E' := {y | ∃ f ∈ E, ∃ g ∈ m.Γ, y = T.ρ g f}
  have L : logT m (HasLocalProductExpansion m E') := ⟨(T.up A l.op).1 _ fun a t => ⟨l.le t, by
      rintro _ ⟨f, u, g, v, rfl⟩; exact (m.mem_integral_iff.1 (l.diagonal_equalizer_stable ⊤ v (mem_B_top_of_invariant (k ⟨f, u⟩)))).1 a t⟩, fun _ a => a.1, ⟨fun a t b => ⟨(b * a * b⁻¹).2, by
      rintro _ ⟨f, u, g, v, rfl⟩
      change T.ρ (b.1 * a.1 * b.1⁻¹) _ = _
      rw [rho_mul_apply, rho_mul_apply, show T.ρ a.1 (T.ρ b.1⁻¹ (T.ρ g f)) = _ from t.2 _ ⟨f, u, _, mul_mem (inv_mem b.2) v, (rho_mul_apply _ _ _).symm⟩, rho_rho_inv]⟩⟩⟩
  refine ⟨_, L, factorial_coeff_valuation_small pu G c r L fun f t => (mem_range_map_iff2.1 (substJet_mem_range G c r (integral_jet_of_stabilizer_invariant inj G c r ((Set.finite_range fun i : ι × E =>
    T.ρ (γ i.1) i.2.1).subset ?_) ?_ (m.mem_integral_iff.1 t).1 (m.mem_integral_iff.1 t).2))).1, fun f u a t => t.2 f ⟨f, u, 1, one_mem _, by simp⟩⟩ <;>
    rintro _ ⟨f, u, g, v, rfl⟩
  exacts [let ⟨i, e⟩ := (q f (k ⟨f, u⟩)).1 g v; ⟨(i, ⟨f, u⟩), e.symm⟩, h f u g v]
theorem exists_power_series_expansion (G : TaggedIndex m V p) (c : IsGoodPoint4 m V x I τ) (r : m.CoordinatesIn AlgNumbers x) (fx : ∀ f, T.ev x (Φ f) = T.ev x f) (h : ∀ i, rescaleRange V (τ (Φ (m.z i)))) :
    ∃ (φ : Fin T.n → MvPowerSeries (Fin T.n) ℂ) (u u' : MvPowerSeries (Fin T.n) ℂ), (∀ b, constantCoeff (φ b) = 0 ∧ φ b ∈ (map (integralEmbedding V)).range) ∧
      u ∈ (map (integralEmbedding V)).range ∧ u' ∈ (map (integralEmbedding V)).range ∧ u * u' = 1 ∧ constantCoeff u = 1 ∧
      (∀ j f, T.extendedDegree j f → certificateBoxes τ (Φ f) * u ^ j = subst φ (certificateBoxes τ f)) ∧ certificateBoxes τ (Φ (m.z (I 0))) * u = C (T.ev x (m.z (I 0))) ∧
      ∀ b, certificateBoxes τ (Φ (m.z (I b.succ))) * u = C (T.ev x (m.z (I b.succ))) + φ b := by
  obtain ⟨t1, t2, hTSpec⟩ := substJet_isTaylorSeries c.2.2
  have hConstMem : ∀ i, (C (T.ev x (m.z i)) : MvPowerSeries (Fin T.n) ℂ) ∈ (map (integralEmbedding V)).range := fun i => ⟨C ⟨⟨_, r i⟩, c.1.1 i⟩, map_C _ _⟩
  obtain ⟨h', a1, a2⟩ := exists_inverse_of_unit_constantCoeff (substJet_mem_range G c r (h (I 0))) (by rw [t1, fx, (valuation_eq_one_at_basepoint G c).2])
  obtain ⟨u, huDef⟩ : ∃ u, u = C (T.ev x (m.z (I 0))) * h' := ⟨_, rfl⟩
  have huMem : u ∈ (map (integralEmbedding V)).range := huDef ▸ mul_mem (hConstMem _) a1
  have u1 : constantCoeff u = 1 := by rw [huDef, map_mul, constantCoeff_C, ← fx, ← t1, ← map_mul, a2, map_one]
  obtain ⟨u', huPrimeEq, huPrimeProp⟩ := exists_inverse_of_unit_constantCoeff huMem (by rw [u1, map_one])
  let σ := (Polynomial.eval₂AlgHom ((certificateBoxes τ).comp (Φ : T.R →ₐ[AlgNumbers] T.R)) u fun _ => Commute.all _ _).comp T.indicatorWeight
  have s1 : ∀ j f, T.extendedDegree j f → σ f = certificateBoxes τ (Φ f) * u ^ j := fun j f d =>
    (congrArg (Polynomial.eval₂ _ u) (torusCoaction_homogeneous d)).trans (Polynomial.eval₂_monomial _ _)
  have s2 : ∀ f, constantCoeff (σ f) = T.ev x f := fun f => by
    rw [eq_sum_homogeneous_parts f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [s1 j _ (coeff_torusCoaction_homogeneous f j), map_mul, map_pow, u1, one_pow, mul_one, t1, fx]
  have z : ∀ b : Fin T.n, constantCoeff (σ (m.z (I b.succ)) - C (T.ev x (m.z (I b.succ)))) = 0 := fun b => by simp [s2]
  have e0 : certificateBoxes τ (Φ (m.z (I 0))) * u = C (T.ev x (m.z (I 0))) := by rw [huDef, mul_left_comm, a2, mul_one]
  obtain ⟨d, k, n⟩ := exists_ev_ne_zero2 c
  refine ⟨_, u, u', fun b => ⟨z b, sub_mem (s1 1 _ (m.hOneLeZ2 _) ▸ mul_mem (substJet_mem_range G c r (h _)) (pow_mem huMem 1)) (hConstMem _)⟩, huMem, huPrimeEq, huPrimeProp, u1,
    fun j f t => (s1 j f t).symm.trans ((jet_row_reconstruction_of_inputs G k n σ (hbStep z (certificateBoxes τ)) s2 (fun f => (constantCoeff_substJet _ _ f).trans (t1 f)) (Fin.cases ?_ fun b => ?_) f).trans
      (apply_eq_subst _ _ f)), e0, fun b => by rw [add_sub_cancel, s1 1 _ (m.hOneLeZ2 _), pow_one]⟩
  · rw [s1 1 _ (m.hOneLeZ2 _), pow_one, e0, substJet_const_add z _ (t2.trans (add_zero _).symm), ← substAlgHom_apply (hasSubst_of_constantCoeff_zero z),
      map_zero, add_zero]
  · rw [substJet_eq_const_add_var z _ (hTSpec b), add_sub_cancel]

end PureShimura2.Lattice3.P
