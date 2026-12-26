/- Reading edition
Combines Galois kernel bounds, polynomial growth estimates and auxiliary hypotheses to
derive the extension statement and the main assembled conclusion for the given scheme
data.
-/

import P.PureShimura.G.GaloisKernelsAndSpectrumCounts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound.B
open Matrix NumberField Module L PadicLevelBounds.AdelicCongruence
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Val RationalPeriodMap Place2 padicVal)
open SubdataAndModularForms (hMem8)
variable {S : Scheme2}
theorem unit_square_roots_finite_field {D : Datum2} {U₀} (h : Top.boundedSubspaceWithPrime D U₀) : Top.IsVariableOrZero D := let ⟨E, p, a, _⟩ := h.2; ⟨E, p, a⟩
theorem lt_prime_of_factorial_dvd {p c r : ℕ} (v : RulePiece p) (h : ¬ p ∣ r) (d : c.factorial ∣ r) : c < p :=
  not_le.1 fun a => h ((v.hp.1.dvd_factorial.2 a).trans d)
theorem extension_of_inputs (vanishing_of_lattice_translates : BoundedFrobeniusPrime → EffectiveBoundStatement) (hIndex2 : NumberFieldGaloisIndex) (coordWeight : BoundedIndexNonvanishingSubgroup) (ne : SpectrumCardAlgebraic) (unipotentCriterion_holds : UnipotentCriterion) (log : LogarithmExistence) (hScalarAction : CentralIdempotentDecomposition) (main_step_holds : LocalAlignmentMatrices) (x : Ext S) : TopElementMaximizesSpectrum S := by
  intro D U₀ s y hy k η R i σ hi hh top l _ v ε τ e hτ
  obtain ⟨r₀, _, r2, hRadiusSpec⟩ := x.hIgnore.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, hIgnore⟩ := x.hIgnore.2.1 D (unit_square_roots_finite_field s) r₀ r2
  obtain ⟨_, hRelation3⟩ := x.ar.2.2.2.1 D
  obtain ⟨r, hrZeroCond, -, hRelation3⟩ := hRelation3 y k η hi hh
  obtain ⟨_, st⟩ := exists_bounded_index_normal_subgroup_coset_max coordWeight ne unipotentCriterion_holds log hScalarAction D l
  obtain ⟨_, pl⟩ := exists_small_prime_frobenius_in_coset (vanishing_of_lattice_translates x.ar.2.1) hIndex2
  have := hi.2.1
  have relativeMass := (Fact.out : l.Prime).pos
  have o : PolynomialAction (K R (l ^ 2 * (9 * r₀)) ⊓ (hgLe2 (IntermediateField.adjoin ℚ {ζ})).subgroupOf (hgLe2 k)) := (kernel_open R (by positivity)).polynomialAction_inf
    ⟨_, IntermediateField.adjoin.finiteDimensional az.isIntegral, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2, j, a3, -, hMulLeftLe, ack_iterate_bound⟩ := st R v.κ _ _ 1 (one_mem _) (inf_le_left.trans (congruenceSubgroup_le_of_dvd (dvd_mul_right _ _))) le_rfl
    (fun g a b c => mul_mem (mul_mem a c) (inv_mem a)) (o.stepIndex hIndex2)
  obtain ⟨k', _, o'⟩ := (o.polynomialAction_inf (kernel_open R (pow_pos relativeMass j))).mono hMulLeftLe
  obtain ⟨r', r1, u⟩ := exists_inertia_bound_of_finiteDimensional hIndex2 (k ⊔ k')
  replace u := inertiaFixed_mono_dvd u (dvd_mul_right r' (r * (c' + l + 3).factorial))
  obtain ⟨p, w, g, b1, b2, first_index_card_le_two_pow_T, hNormPowBound2, -⟩ := pl k N g₁ _ (a3 g₁ a1) (by positivity) ⟨k', inferInstance, o'⟩
    (fun q O σ a b c d => fixing_antitone le_sup_left (u q O σ a b c d)) fun q O σ a b c d => o' σ (fixing_antitone le_sup_right (u q O σ a b c d))
  have hDivisibilityTransfer := lt_prime_of_factorial_dvd w first_index_card_le_two_pow_T ((dvd_mul_left _ _).mul_left _)
  obtain ⟨m1, rho_inv_mul_rho⟩ := mul_mem a1 (a2 b1)
  obtain ⟨γ, mk⟩ := R.ex (g₁ * g)
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, hIgnore, -⟩ := hIgnore p w y γ b2 (hRadiusSpec y hi.1 hy) ((mem_kernel_iff_sameValueAt (by omega) mk).1 (congruenceSubgroup_le_of_dvd ((dvd_mul_left _ _).mul_left _) m1))
    (by omega) (hNormPowBound2 ▸ mem_fixing_subgroup_iff2.1 rho_inv_mul_rho _ (IntermediateField.mem_adjoin_simple_self ℚ ζ))
    (hRelation3 p w (mt (fun d => (d.mul_right _).mul_left _) first_index_card_le_two_pow_T) (hNormPowBound2 ▸ mem_fixing_subgroup_iff2.1 (g₁ * g).2)) (hNormPowBound2 ▸ mk)
  have t := main_step_holds D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk hIgnore
  obtain ⟨W, -, hWSpec, hWRelation, hWBound, -⟩ := t l (by omega)
  obtain ⟨W', -, hWPrimeSpec, hWPrimeRelation, hWPrimeBound, -⟩ := t 3 (by omega)
  refine (ack_iterate_bound g b1 ε e τ hτ).trans ?_
  rw [one_mul, ← spectrumCount_pow_eq v.κ unipotentCriterion_holds log (congruenceSubgroup_le_of_dvd (dvd_mul_right _ _) m1) e (mul_pos (mul_pos c0 hIgnore.frob.1) one_pos), spectrumCount_pow_eq_conj _ hScalarAction hWSpec hWRelation hWBound e,
    ← spectrumCount_pow_eq_conj i hScalarAction hWPrimeSpec hWPrimeRelation hWPrimeBound e]
  exact top.2 ε e _ (pow_mem (congruenceSubgroup_le_of_dvd (R := R) ((dvd_mul_right _ _).mul_left _) m1) _)
theorem x_of_ground_relation_and_m (x : EffectiveConductorInertiaBound S) {D : Datum2} (s : Top.IsVariableOrZero D) : ∃ c : ℕ, ∀ {y k η} (R : CompatibleLAdicSystem (S.C D) k y) (N : ℕ) (X : ℝ), (S.C D).Support2 k y →
    (S.C D).HasIntegralHeightBound k y η → 0 < N → finrank ℚ k + η + 2 ≤ X → N ≤ X ^ 4 → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ X ^ c ∧
      ∀ j, ContainsInertiaAwayFrom r (K R (N ^ j)) := by
  obtain ⟨c, n, h⟩ := x D s
  refine ⟨c + 4 * (n ^ 2 + 1) + 1, fun {y k η} R N X a b hPos13 p q => ?_⟩
  obtain ⟨r, hrZeroCond, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (card_matrix_zmod n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos hrZeroCond o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (mem_kernel_iff_sameValueAt (pow_pos hPos13 j) m).2 (h _ q O σ γ (pow_pos hPos13 j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, hPos13.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (mem_fixing_subgroup_iff2.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine add_le_pow_succ_add (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (pow_le_pow_mul5 q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd hPos13 N.prod_primeFactors_dvd) _)
theorem discriminant_estimates_le_bound (a a' n n' b b' c : ℕ) : ∃ e : ℕ, ∀ X I d N s t t' : ℝ, 2 ≤ X → 0 ≤ I → 0 ≤ d → 0 ≤ N → 0 ≤ s + (t + t') → d ≤ X ^ 1 → N ≤ X ^ 4 →
    s ≤ X ^ 1 → t ≤ X ^ b → t' ≤ X ^ b' → I ≤ a' * (a * (N ^ n * N ^ n')) → (I * d + (s + (t + t')) + 2) ^ c ≤ X ^ e :=
  ⟨_, fun _ _ _ _ _ _ _ x _ _ _ _ d N s t t' I => pow_le_pow_mul5 (add_le_pow_succ_add x (add_le_pow_succ_add x (mul_le_pow_add7 x (I.trans (mul_le_pow_add7 x (natCast_le_pow_self3 x a') (mul_le_pow_add7 x (natCast_le_pow_self3 x a)
    (mul_le_pow_add7 x (pow_le_pow_mul5 N n) (pow_le_pow_mul5 N n'))))) d) (add_le_pow_succ_add x s (add_le_pow_succ_add x t t'))) (x.trans_eq (pow_one _).symm)) c⟩
theorem main_statement_of_inputs4 (vanishing_of_lattice_translates : BoundedFrobeniusPrime → EffectiveBoundStatement) (hIndex2 : NumberFieldGaloisIndex) (coordWeight : BoundedIndexNonvanishingSubgroup) (ne : SpectrumCardAlgebraic) (unipotentCriterion_holds : UnipotentCriterion) (log : LogarithmExistence) (hScalarAction : CentralIdempotentDecomposition) : ExtImpliesSplitPrimes S := fun x D D' s s' => by
  obtain ⟨a, st⟩ := exists_bounded_index_normal_subgroup_coset_max coordWeight ne unipotentCriterion_holds log hScalarAction D 3
  obtain ⟨a', st'⟩ := exists_bounded_index_normal_subgroup_coset_max coordWeight ne unipotentCriterion_holds log hScalarAction D' 3
  obtain ⟨b, hBSpec⟩ := x_of_ground_relation_and_m x.hIgnore.2.2.2.2.2 s
  obtain ⟨b', hBPrimeSpec⟩ := x_of_ground_relation_and_m x.hIgnore.2.2.2.2.2 s'
  obtain ⟨c, pl⟩ := exists_small_prime_frobenius_in_coset (vanishing_of_lattice_translates x.ar.2.1) hIndex2
  refine (discriminant_estimates_le_bound a a' (D.n ^ 2) (D'.n ^ 2) b b' c).imp fun e h y y' k η R R' i N r g₀ h1 h2 h3 h4 hPos13 hrZeroCond u m m' => ?_
  have := h1.2.1
  have hFirstCondition := h2.1
  have relativeMass := Real.log_natCast_nonneg r
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast hPos13
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have M0 : 0 < 3 ^ 2 * N := by positivity
  generalize hX : finrank ℚ k + η + N + Real.log r + 2 = X
  have hThreeLeX : 3 ≤ X := by linarith
  have hNineMulNLeXFourth : ((3 ^ 2 * N : ℕ) : ℝ) ≤ X ^ 4 := by
    push_cast; exact mul_le_pow_add7 (e := 2) (f := 2) (by linarith) (by nlinarith) (by nlinarith)
  obtain ⟨t, t0, t1, t2⟩ := hBSpec R _ X h1 h2 M0 (by linarith) hNineMulNLeXFourth
  obtain ⟨t', hTPrimeSpec, hTPrimeBound, hTPrimeRelation⟩ := hBPrimeSpec R' _ X h3 h4 M0 (by linarith) hNineMulNLeXFourth
  have le : K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) ≤ K R (3 ^ 2) ⊓ K R' (3 ^ 2) := inf_le_inf (congruenceSubgroup_le_of_dvd (dvd_mul_right _ _)) (congruenceSubgroup_le_of_dvd (dvd_mul_right _ _))
  have op := fun j => (kernel_open R (pow_pos M0 j)).polynomialAction_inf (kernel_open R' (pow_pos M0 j))
  have hThreePowDvd : ∀ j j', j ≤ j' → 3 ^ j ∣ (3 ^ 2 * N) ^ j' := fun j j' f => pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right N) f
  obtain ⟨g₁, a1, A, a2, j, a3, hMulLeftLe, ack_iterate_bound, hFirstStepBound⟩ := st R i _ _ g₀ (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) inf_le_left le
    (fun g _ x b => Subgroup.Normal.conj_mem inferInstance x b g) (Subgroup.index_inf_ne_zero (kernel_index_le R M0).1 (kernel_index_le R' M0).1)
  have s1 : ∀ j', K R ((3 ^ 2 * N) ^ (j + j' + 1)) ⊓ K R' ((3 ^ 2 * N) ^ (j + j' + 1)) ≤ A := fun j' => le_trans (le_inf (inf_le_inf
    (congruenceSubgroup_le_of_dvd (dvd_pow_self _ (by omega))) (congruenceSubgroup_le_of_dvd (dvd_pow_self _ (by omega)))) (inf_le_left.trans (congruenceSubgroup_le_of_dvd (hThreePowDvd _ _ (by omega))))) ack_iterate_bound
  have m1 := mul_mem (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) (le a1)
  obtain ⟨g₂, b1, B, b2, j', first_index_card_le_two_pow_T, hNormPowBound2, hSecondStepRelation, hSecondStepBound⟩ := st' R' i _ A _ m1 inf_le_right (a2.trans le) a3 (((op _).mono (s1 0)).stepIndex hIndex2)
  have s2 := (le_inf (s1 j') (inf_le_right.trans (congruenceSubgroup_le_of_dvd (hThreePowDvd j' _ (by omega))))).trans hSecondStepRelation
  obtain ⟨p, v, g, c1, c2, hPointCondition, hVectorCondition, hGroupCondition⟩ := pl k B (g₀ * g₁ * g₂) (r * (t * t')) (first_index_card_le_two_pow_T _ (mul_mem m1 (le (a2 b1)))) (by positivity)
    ((op _).mono s2) (inertiaFixed_mono_dvd u (dvd_mul_right _ _)) fun q O σ a b c d => s2 ⟨t2 _ q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d,
      hTPrimeRelation _ q O σ a (mt (fun f => (f.mul_left _).mul_left _) b) c d⟩
  have rho_inv_mul_rho := mul_mem b1 (b2 c1)
  have hProductMem := mul_mem m1 (le (a2 rho_inv_mul_rho))
  have hInvMulProductMemInf : g₀⁻¹ * (g₀ * g₁ * g₂ * g) ∈ K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) := by simpa only [mul_assoc, inv_mul_cancel_left] using mul_mem a1 (a2 rho_inv_mul_rho)
  rw [← mul_assoc] at hProductMem
  refine ⟨p, v, _, c2, hVectorCondition, mt (·.mul_right _) hPointCondition, ⟨hProductMem.1, mul_assoc _ g₂ g ▸ hFirstStepBound _ rho_inv_mul_rho⟩, ⟨hProductMem.2, hSecondStepBound g c1⟩,
    congr_iff_mem_kernel.2 (congruenceSubgroup_le_of_dvd (dvd_mul_left _ _) hInvMulProductMemInf.1), congr_iff_mem_kernel.2 (congruenceSubgroup_le_of_dvd (dvd_mul_left _ _) hInvMulProductMemInf.2), hGroupCondition.trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  refine h X _ _ _ _ _ _ (by linarith) (by positivity) d0 (by positivity) (by positivity) (by linarith) hNineMulNLeXFourth (by linarith) t1 hTPrimeBound ?_
  exact_mod_cast hNormPowBound2.trans (Nat.mul_le_mul_left _ (hMulLeftLe.trans (Nat.mul_le_mul_left _
    (Subgroup.index_inf_le.trans (Nat.mul_le_mul (kernel_index_le R M0).2 (kernel_index_le R' M0).2)))))
end PureShimura2.EffectiveLieBound.B
