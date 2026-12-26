/- Reading edition
Shows algebra maps agreeing on coordinates agree on invariants, transfers evaluation and
integrality of jets through chart twists, and proves membership and unit valuation persist
for elements valuation-close to them.
-/

import P.PureShimura.J.JetSubstitutionAndIntegrality

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Lattice3.P
open MvPowerSeries PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.ModPFrobenius PureShimura2.ModPFrobenius.P PureShimura2.AsympMonotone.T
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : LayeredIndex m} {τ : ExponentVector T}
open scoped Classical
variable {s : ℂˣ} {g : T.G} {Φ : IsIntegralAutomorph T} {q : ℕ}

theorem eq_on_invariants_of_eq_coords {S : Type} [CommRing S] [Algebra AlgNumbers S] (a b : T.R →ₐ[AlgNumbers] S) (h : ∀ i, a (m.z i) = b (m.z i)) : ∀ f ∈ T.fixedPoints m.Γ, a f = b f :=
  fun f s => Algebra.adjoin_le (S := AlgHom.equalizer a b) (Set.range_subset_iff.2 h) ((m.full f).1 s)
theorem trace_height_bound (x : T.X) (b : encodedChartWitness s g Φ) (l : m.logT A) (hy : ∀ γ ∈ m.Γ, (∀ f ∈ T.fixedPoints A, T.ρ (g * γ * g⁻¹) f = f) → γ ∈ A) {k : ℕ}
    {a a' : Fin k → T.R} {μ : T.R} (hb : ∀ i, a' i ∈ T.fixedPoints A) (e : ∀ γ ∈ m.Γ, ∑ i, a i * T.ρ γ (a' i) = if γ ∈ A then μ else 0)
    {f : T.R} (hf : f ∈ T.fixedPoints A) : ∃ t : Fin k → T.R, (∀ i, t i ∈ T.fixedPoints (HasLocalProductExpansion m (traceOrthogonalCenter m Φ))) ∧ Φ μ * f = ∑ i, t i * Φ (a i) := by
  obtain ⟨ι, _, γ, h1, ⟨i₀, h2⟩, h3⟩ := left_common_of_level_four_rigidity (m := m) (H := HasLocalProductExpansion m (traceOrthogonalCenter m Φ)) (fun _ a => a.1) ((T.up A l.op).2.1 _ (conj_mem_open l.op g))
  choose γ' r q using fun i => (reduction_holds T m A l.op).1 T.R (T.ρ (g * γ i * g⁻¹) : T.R →+* T.R) (.id _) _ le_rfl
    (eq_on_invariants_of_eq_coords (T.ρ (g * γ i * g⁻¹) : T.R →ₐ[AlgNumbers] T.R) (.id _ _) fun j => Φ.injective ((rho_conj b _ _).symm.trans ((h1 i).2 _ ⟨j, rfl⟩)))
  replace q : ∀ i, ∀ f ∈ T.fixedPoints A, T.ρ (g * γ i * g⁻¹) f = T.ρ (γ' i) f := q
  have key : ∀ i, ∑ j, T.ρ (γ i) (f * Φ (a' j)) * Φ (a j) = if γ' i ∈ A then Φ μ * f else 0 := fun i => by
    have : ∑ j, T.ρ (γ i) (f * Φ (a' j)) * Φ (a j) = T.ρ (γ i) f * Φ (∑ j, a j * T.ρ (γ' i) (a' j)) := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, rho_conj b, q i _ (hb j), map_mul]; ring
    rw [this, e _ (r i)]
    split_ifs with c
    · rw [hf _ (hy _ (h1 i).1 fun y t => (q i y t).trans (t _ c)), mul_comm]
    · rw [map_zero, mul_zero]
  have n0 : ((Finset.univ.filter fun i => γ' i ∈ A).card : AlgNumbers) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2
    ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_of_fixes x l.op l.le (r i₀) fun y t => (q i₀ y t).symm.trans (t _ h2.2)⟩⟩)
  refine ⟨fun j => ((Finset.univ.filter fun i => γ' i ∈ A).card : AlgNumbers)⁻¹ • ∑ i, T.ρ (γ i) (f * Φ (a' j)), fun j => (IsTrivialOn _).smul_mem
    (h3 _ ((IsTrivialOn _).mul_mem (mem_invariants_of_le inf_le_left hf) (mem_invariants_of_le inf_le_right (fixed_of_mem_invariant b (hb j))))).2.1 _, ?_⟩
  simp only [smul_mul_assoc, Finset.sum_mul]
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_congr rfl fun i _ => key i, ← Finset.sum_filter, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul AlgNumbers, inv_smul_smul₀ n0]
theorem integral_C {σ : Type} {c : ℂ} (h : c ∈ V) : rescaleRange V (C c : MvPowerSeries σ ℂ) := mem_integralPowerSeries_iff.1 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem ev_chart_eq (B : hBound6 m V q s g Φ x I τ) (f : T.R) : T.ev x (Φ f) = T.ev x f := by rw [B.pb.1, B.pb.2]
theorem integral_jet_chart (G : TaggedIndex m V p) (B : hBound6 m V q s g Φ x I τ) {f : T.R} (h : rescaleRange V (τ f)) : rescaleRange V (τ (Φ f)) := by
  obtain ⟨d, k, n⟩ := exists_ev_ne_zero2 B.center2.1
  have t := B.center2.1.2.2
  have a : ∀ f, constantCoeff (τ (Φ f)) = T.ev x f := fun f => (t.1 _).trans (ev_chart_eq B f)
  exact mem_integralPowerSeries_iff.1 ((sub2 T m V p G d k x I τ n t _ (τ.comp (Φ : T.R →ₐ[AlgNumbers] T.R)) a f).symm.subst (motive := (· ∈ integralPowerSeries2 V _))
    (subst_mem_range_map Subtype.val_injective (fun b => by simp [a]) (fun b => sub_mem (mem_integralPowerSeries_iff.2 (B.fr _).1) (mem_integralPowerSeries_iff.2 (integral_C (B.center2.1.1.1 _))))
      (mem_integralPowerSeries_iff.2 h)))
theorem hZero5 (pu : EtaleCriterionStatement) (inj : GoodPointStatement) : hasFamilySizeWithAdvice := by
  intro T m V p G s g Φ x I τ A B l hy
  obtain ⟨c, r⟩ := B.center2
  obtain ⟨φ, u, u', h1, h2, h3, h4, -, h5, hPhiSpec, h7⟩ := exists_power_series_expansion G c r (ev_chart_eq B) fun i => (B.fr i).1
  obtain ⟨d, k, un⟩ := c.1.2
  obtain ⟨N, n, dg, a, b, hAB, e⟩ := exists_galois_extension_containing T m A l d k
  obtain ⟨t1, t2, -⟩ := substJet_isTaylorSeries c.2.2
  refine factorial_coeff_valuation_small pu G c r l fun f hf => ?_
  choose t u1 hLeMul3 using fun o : Option (Fin n) => trace_height_bound x B.pb.1 (affineLineGrading l) hy (fun i => (hAB i).2.1) e (f := o.elim f a)
    (by cases o; exacts [(m.mem_integral_iff.1 hf).1, (hAB _).1])
  obtain ⟨μ, v1, v2⟩ := exists_inverse_of_unit_constantCoeff (substJet_mem_range G c r (integral_jet_chart G B (integral_tau inj G c (pow_mem (m.monomial_mem2 V d) N))))
    (by rw [t1, ev_chart_eq B, map_pow, map_pow, un, one_pow])
  choose j hj using fun i : Option (Fin n) × Fin n => G.2.elim fun _ ⟨_, _, _, hDen⟩ => hDen.den G.1 (t i.1 i.2)
  obtain ⟨M, hM⟩ := Finite.bddAbove_range j
  have key : ∀ F : MvPowerSeries (Fin T.n) ℂ, p ^ M * F ∈ (map (integralEmbedding V)).range → ∀ J, coeff J F ∈ AlgNumbers ∧ p ^ M * coeff J F ∈ V := fun F h J => by
    rw [← map_natCast C, ← map_pow] at h
    have hWidthBound := (mem_range_map_iff2.1 h).1 J
    have periodVector3 := mul_mem (inv_mem (pow_mem (natCast_mem AlgNumbers p) M)) ((mem_range_map_iff2.1 h).2 J)
    rw [coeff_C_mul] at hWidthBound periodVector3
    exact ⟨by rwa [inv_mul_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 G.1.ne_zero))] at periodVector3, hWidthBound⟩
  obtain ⟨P, hPEval, hPBinary⟩ := (m.mem_integral_iff.1 hf).2
  refine integral_of_frobenius_fixed_system G.1 (valuation_prime_lt_one4 G) (fun b => (h1 b).1) (fun b => ⟨(h1 b).2, fun J hJ => ?_⟩) (f := fun o : Option (Fin n) => certificateBoxes τ (o.elim f a))
    (A := fun o o' => o'.elim 0 fun i => μ * certificateBoxes τ (t o i) * u' ^ dg i) (fun _ => coeff_substJet_algebraic G c r _) (fun o o' => key _ ?_) (fun o => ?_) none
    ((certificateBoxes τ).toRingHom.comp (m.A V ⊤).subtype) (fun y => substJet_mem_range G c r (integral_tau inj G c y.2))
    ⟨P, hPEval, (Polynomial.hom_eval₂ P _ (certificateBoxes τ).toRingHom f).symm.trans ((congrArg _ hPBinary).trans (map_zero _))⟩
  · have := mul_of_integral (subst_preserves (constantCoeff_shiftVars _) (fun b => (mem_range_map_iff2.1 (shiftVars_mem_range _ b)).1) ((B.fr (I b.succ)).2 (I 0))) (mem_range_map_iff2.1 h2).1
    rw [← apply_eq_subst (constantCoeff_shiftVars _), map_sub, map_mul, map_mul, map_pow, map_pow, sub_mul, mul_right_comm, h7, mul_right_comm, hPhiSpec, t2,
      ← map_pow C] at this
    replace this := this J
    rw [map_sub, coeff_mul_C, coeff_C_mul, map_add, coeff_C, if_neg (by rintro rfl; simp at hJ), zero_add] at this
    have w := V.valuation.map_add_lt this (show V.valuation (T.ev x (m.z (I 0)) * coeff J (certificateBoxes τ (m.z (I b.succ)) ^ p)) < 1 by
      rw [map_mul, (valuation_eq_one_at_basepoint G c).2, one_mul]; exact linear_coeff_pow_small G.1 (valuation_prime_lt_one4 G) (mem_range_map_iff2.1 (substJet_mem_range G c r (integral_tau inj G c (m.z_mem2 V _)))).1 hJ)
    rwa [sub_add_cancel, map_mul, map_pow, (valuation_eq_one_at_basepoint G c).2, one_pow, mul_one] at w
  · cases o' with
    | none => exact mul_mem (pow_mem (natCast_mem _ p) M) (zero_mem _)
    | some i =>
      obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le (hM ⟨(o, i), rfl⟩)
      have := substJet_mem_range G c r (integral_jet_of_stabilizer_invariant inj G c r (Set.finite_range _) (Set.forall_mem_range.2 fun i => (B.fr i).1)
        ((IsTrivialOn _).mul_mem (pow_mem (natCast_mem _ p) _) (u1 o i)) (hj (o, i)))
      rw [map_mul, map_pow, map_natCast] at this
      convert mul_mem (mul_mem (mul_mem (pow_mem (natCast_mem _ p) D) v1) this) (pow_mem h3 (dg i)) using 1
      simp only [Option.elim]; ring
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, zero_mul, zero_add]
    rw [← one_mul (certificateBoxes τ _), ← v2, mul_comm _ μ, mul_assoc, ← map_mul, hLeMul3, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h5 _ _ (hAB i).2.2, map_mul, ← mul_one (μ * _), ← one_pow (dg i), ← h4]; ring
theorem exists_graded_scaling {S : Type} [CommRing S] [Algebra AlgNumbers S] (a : T.R →ₐ[AlgNumbers] S) (u : S) :
    ∃ σ : T.R →ₐ[AlgNumbers] S, ∀ j f, T.extendedDegree j f → σ f = a f * u ^ j :=
  ⟨(Polynomial.eval₂AlgHom a u fun _ => Commute.all _ _).comp T.indicatorWeight, fun _ _ d =>
    (congrArg (Polynomial.eval₂ _ u) (torusCoaction_homogeneous d)).trans (Polynomial.eval₂_monomial _ _)⟩
theorem mem_of_valuation_close {L : Type} [Field L] {O : ValuationSubring L} {a b : L} (h : O.valuation (a - b) < 1) (k : b ∈ O) : a ∈ O :=
  sub_add_cancel a b ▸ add_mem ((O.valuation_le_one_iff _).1 h.le) k
theorem valuation_eq_one_of_close5 {L : Type} [Field L] {O : ValuationSubring L} {a b : L} (h : O.valuation (a - b) < 1) (k : O.valuation b = 1) :
    O.valuation a = 1 := (Valuation.map_eq_of_sub_lt _ (h.trans_eq k.symm)).trans k
theorem twist_mem_integral_iff {σ Ψ} (q0 : q ≠ 0) (F : BoundedGraphInput V q σ) (S : IsCompatibleTwist m σ Ψ A x) (f : T.R) : Ψ f ∈ m.B V A ↔ f ∈ m.B V A := by
  have i : ∀ Θ : T.R →+* T.R, m.A V ⊤ ≤ (m.A V ⊤).comap Θ → ∀ f, IsIntegral (m.A V ⊤) f → IsIntegral (m.A V ⊤) (Θ f) :=
    fun Θ h f => m.isIntegral_map Θ fun a r => isIntegral_algebraMap (x := (⟨_, h r⟩ : m.A V ⊤))
  rw [m.mem_integral_iff, m.mem_integral_iff, S.2.2.1]
  refine and_congr_right fun _ => ⟨fun h => Ψ.symm_apply_apply f ▸ i Ψ.symm.toRingHom (m.aLeM (fun c r => ?_) fun j => ?_) _ h,
    i Ψ.toRingHom (m.aLeM (fun c r => ?_) fun j => ?_) f⟩
  · have al := (mem_algebraicClosure_iff.1 c.2).algHom (σ.symm : ℂ →+* ℂ).toRatAlgHom
    obtain ⟨b, e, e'⟩ := algebraic_image_of_ringEquiv S.1.1 ⟨σ.symm c, mem_algebraicClosure_iff.2 al⟩
    obtain rfl : b = c := Subtype.ext (e.trans (σ.apply_symm_apply _))
    refine (Ψ.symm_apply_eq.2 e'.symm).symm.subst (motive := (· ∈ m.A V ⊤)) (m.algebraMap_mem5 (by_contra fun n => ?_))
    have l : V.valuation (σ.symm b)⁻¹ < 1 := (valuation_lt_one_iff5 V).2 (.inr (by rwa [inv_inv]))
    have := V.valuation.map_add_lt (F _ ((V.valuation_le_one_iff _).1 l.le) al.inv) (show V.valuation ((σ.symm b)⁻¹ ^ q) < 1 by
      rw [map_pow]; exact pow_lt_one₀ zero_le l q0)
    rw [sub_add_cancel, map_inv₀ σ, σ.apply_symm_apply, valuation_lt_one_iff5, inv_inv, inv_eq_zero] at this
    exact this.elim (fun z => n (by simp [z])) fun z => z r
  · exact (Ψ.symm_apply_eq.2 (S.2.1 j).symm).symm.subst (motive := (· ∈ m.A V ⊤)) (m.z_mem2 V j)
  · obtain ⟨b, e, e'⟩ := algebraic_image_of_ringEquiv S.1.1 c
    exact e'.symm.subst (motive := (· ∈ m.A V ⊤)) (m.algebraMap_mem5 (e ▸ mem_of_valuation_close (F _ r (mem_algebraicClosure_iff.1 c.2)) (pow_mem r q)))
  · exact (S.2.1 j).symm.subst (motive := (· ∈ m.A V ⊤)) (m.z_mem2 V j)
theorem small_constant_series {σ : Type} {c : ℂ} (h : V.valuation c < 1) : Condition V (C c : MvPowerSeries σ ℂ) := fun a => by
  rw [coeff_C]; split_ifs; exacts [h, by simp]
theorem of_eqOn (inj : GoodPointStatement) : lift_preserves_integral_frob_congruence := by
  intro T m V p G e s g Φ x I τ σ Ψ A B F S l hL
  have hMemIff := twist_mem_integral_iff (pow_ne_zero e G.1.ne_zero) F S
  obtain ⟨c, r⟩ := B.center2
  obtain ⟨e1, e2⟩ := etale_integrality_holds inj T m V p G A l.1 l.2.1 hL
  have hB : ∀ f ∈ m.B V A, rescaleRange V (τ (Φ (Ψ f))) := fun f h => integral_jet_chart G B (e1 x I τ c _ ((hMemIff f).2 h))
  have hMemRange := fun i => mem_integralPowerSeries_iff.2 (integral_tau inj G c (m.z_mem2 V i))
  have hOneLeZ2 := (valuation_eq_one_at_basepoint G c).2
  have z0 : T.ev x (m.z (I 0)) ^ p ^ e ≠ 0 := pow_ne_zero _ fun z => by simp [z] at hOneLeZ2
  have mv : ∀ f ∈ m.B V A, V.valuation (T.ev x (Ψ f) - T.ev x f ^ p ^ e) < 1 := fun f h => by
    rw [S.2.2.2 f (m.mem_integral_iff.1 h).1]; exact F _ (ev_mem c.1.1 h) (isAlgebraic_ev r f)
  obtain ⟨u, u0, u1, hLeMul3⟩ : ∃ u ∈ integralPowerSeries2 V _, constantCoeff u = 1 ∧ ∀ i, Condition V (τ (Φ (m.z i)) * u - τ (m.z i) ^ p ^ e) := by
    obtain ⟨h, a1, a2⟩ := exists_inverse_of_unit_constantCoeff (mem_range_map_iff2.2 ⟨(B.fr (I 0)).1, coeff_jet_algebraic G c r _⟩) (by rw [c.2.2.1, ev_chart_eq B, hOneLeZ2])
    have k : V.valuation (T.ev x (m.z (I 0)) / T.ev x (m.z (I 0)) ^ p ^ e - 1) < 1 := by
      have := mv _ (m.A_top_le_B l.2.1 (m.z_mem2 V (I 0)))
      rwa [div_sub_one z0, map_div₀, map_pow, hOneLeZ2, one_pow, div_one, ← congrArg (T.ev x · - _) (S.2.1 _)]
    have k' := integral_C (σ := Fin (T.n + 1)) (mem_of_valuation_close k (one_mem V))
    refine ⟨_, mul_mem (mul_mem (pow_mem (hMemRange (I 0)) (p ^ e)) (mem_integralPowerSeries_iff.2 k')) (mem_integralPowerSeries_iff.2 (mem_range_map_iff2.1 a1).1), by
      rw [map_mul, map_mul, map_pow, c.2.2.1, constantCoeff_C, mul_div_cancel₀ _ z0, ← ev_chart_eq B, ← c.2.2.1, ← map_mul, a2, map_one],
      fun i a => ?_⟩
    have := V.valuation.map_add_lt (mul_of_integral (mul_of_integral ((B.fr i).2 (I 0)) (mem_range_map_iff2.1 a1).1) k' a)
      (mul_of_integral (small_constant_series k) (mem_integralPowerSeries_iff.1 (pow_mem (hMemRange i) (p ^ e))) a)
    rw [← map_add] at this
    convert this using 3
    simp only [map_sub, map_mul, map_pow, map_one]
    linear_combination τ (m.z i) ^ p ^ e * C (T.ev x (m.z (I 0)) / T.ev x (m.z (I 0)) ^ p ^ e) * a2
  obtain ⟨θ, t1⟩ := exists_graded_scaling (τ.comp (Φ : T.R →ₐ[AlgNumbers] T.R)) u
  replace t1 : ∀ j f, T.extendedDegree j f → θ f = τ (Φ f) * u ^ j := t1
  have m1 : ∀ f : m.B V A, θ (Ψ f) ∈ integralPowerSeries2 V _ := fun f => by
    rw [eq_sum_homogeneous_parts f.1, map_sum, map_sum]
    exact sum_mem fun j _ => t1 j _ (S.1.2.1 j _ (coeff_torusCoaction_homogeneous _ j)) ▸ mul_mem (mem_integralPowerSeries_iff.2 (hB _ (coeff_torusConjugate_mem_B f.2 j))) (pow_mem u0 j)
  have hTauMem : ∀ f : m.B V A, τ f ∈ integralPowerSeries2 V _ := fun f => mem_integralPowerSeries_iff.2 (e1 x I τ c _ f.2)
  have t2 : ∀ f, constantCoeff (θ f) = T.ev x f := fun f => by
    rw [eq_sum_homogeneous_parts f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [t1 j _ (coeff_torusCoaction_homogeneous f j), map_mul, map_pow, u1, one_pow, mul_one, c.2.2.1, ev_chart_eq B]
  haveI := charP_residueField2 G.1 (valuation_prime_lt_one4 G)
  haveI := Fact.mk G.1
  haveI := charP_of_injective_ringHom (C_injective (σ := Fin (T.n + 1)) (R := IsLocalRing.ResidueField V)) p
  haveI := NoZeroDivisors.to_isDomain (productCoeff T (IsLocalRing.ResidueField V))
  let a₁ := (reduce2 V _).comp (((θ).toRingHom.comp (Ψ.toRingHom.comp (m.B V A).subtype)).codRestrict _ m1)
  let τ' := ((τ).toRingHom.comp (m.B V A).subtype).codRestrict _ hTauMem
  let a₂ := (iterateFrobenius _ p e).comp ((reduce2 V _).comp τ')
  have hDiff : ∀ f, a₁ f - a₂ f = reduce2 V _ ((⟨_, m1 f⟩ : integralPowerSeries2 V _) - (⟨_, hTauMem f⟩ : integralPowerSeries2 V _) ^ p ^ e) := fun f => by rw [map_sub, map_pow]; rfl
  have eqv : ∀ f, a₂ f = a₁ f ↔ Condition V (θ (Ψ f) - τ f ^ p ^ e) := fun f => by rw [eq_comm, ← sub_eq_zero, hDiff, reduce_eq_zero_iff6]; rfl
  have := e2 _ (RingHom.ker (constantCoeff (σ := Fin (T.n + 1)) (R := IsLocalRing.ResidueField V))) a₂ a₁ (RingHom.ker_ne_top _) (fun f h => by
      obtain ⟨y, k, q⟩ := m.aLeM (S := (a₂.eqLocus a₁).map (m.B V A).subtype) (fun a t => ⟨⟨_, m.A_top_le_B l.2.1 (m.algebraMap_mem5 t)⟩, (eqv _).2 (by
        obtain ⟨b, e, e'⟩ := algebraic_image_of_ringEquiv S.1.1 a
        change Condition V (θ (Ψ (algebraMap AlgNumbers _ a)) - τ (algebraMap AlgNumbers _ a) ^ _)
        rw [e', AlgHom.commutes, AlgHom.commutes, algebraMap_eq_C6, algebraMap_eq_C6, ← map_pow, ← map_sub, e]
        exact small_constant_series (F _ t (mem_algebraicClosure_iff.1 a.2))), rfl⟩) (fun i => ⟨⟨_, m.A_top_le_B l.2.1 (m.z_mem2 V i)⟩, (eqv _).2 (by
        change Condition V (θ (Ψ (m.z i)) - _)
        rw [S.2.1, t1 1 _ (m.hOneLeZ2 i), pow_one]; exact hLeMul3 i), rfl⟩) h
      exact (Subtype.ext q : y = f) ▸ k)
    (c.1.2.imp fun d k => ⟨k.1, fun f q => by
      obtain ⟨h, a1, a2⟩ := exists_inverse_of_unit_constantCoeff (mem_range_map_iff2.2 ⟨mem_integralPowerSeries_iff.1 (hTauMem f), coeff_jet_algebraic G c r _⟩) (by rw [c.2.2.1, q, k.2])
      exact ((IsUnit.of_mul_eq_one (a := τ' f) ⟨h, mem_integralPowerSeries_iff.2 (mem_range_map_iff2.1 a1).1⟩ (Subtype.ext a2)).map (reduce2 V _)).map (iterateFrobenius _ p e)⟩) fun f => by
      rw [← neg_mem_iff, neg_sub, hDiff, RingHom.mem_ker, ← coeff_zero_eq_constantCoeff_apply, coeff_residueMap, residue_eq_zero_iff10]
      change V.valuation (constantCoeff (θ (Ψ f) - τ f ^ p ^ e)) < 1
      rw [map_sub, map_pow, t2, c.2.2.1]; exact mv _ f.2
  refine ⟨hMemIff, fun j f h d => ⟨hB f h, fun i => ?_⟩⟩
  have w := (eqv ⟨f, h⟩).1 (RingHom.congr_fun this _)
  rw [t1 j _ (S.1.2.1 j f d)] at w
  have hWidthBound := (reduce_eq_zero_iff6 (.mk _ (mem_integralPowerSeries_iff.2 (hB f h)) * Subtype.mk u u0 ^ j - Subtype.mk _ (hTauMem ⟨f, h⟩) ^ p ^ e)).2 w
  have periodVector3 := (reduce_eq_zero_iff6 (.mk _ (mem_integralPowerSeries_iff.2 (B.fr i).1) * Subtype.mk u u0 - Subtype.mk _ (hMemRange i) ^ p ^ e)).2 (hLeMul3 i)
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_pow]
  refine (reduce_eq_zero_iff6 (Subtype.mk _ (hMemRange i) ^ (p ^ e * j) * Subtype.mk _ (mem_integralPowerSeries_iff.2 (hB f h)) -
    Subtype.mk _ (mem_integralPowerSeries_iff.2 (B.fr i).1) ^ j * Subtype.mk _ (hTauMem ⟨f, h⟩) ^ p ^ e)).1 ?_
  simp only [map_sub, map_mul, map_pow, sub_eq_zero] at hWidthBound periodVector3 ⊢
  rw [pow_mul, ← periodVector3, ← hWidthBound]; ring

end PureShimura2.Lattice3.P
