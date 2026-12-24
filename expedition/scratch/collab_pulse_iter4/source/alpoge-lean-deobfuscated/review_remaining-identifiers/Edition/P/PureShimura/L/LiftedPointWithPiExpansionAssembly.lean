/- Reading edition
Combines derivation vanishing, polynomial lifting, algebraic and equivariant jet
coefficients and the graded integral closure description to establish existence of a
lifted point with a π-adic expansion.
-/

import P.PureShimura.P.PowerSeriesExpansionAtGoodPoints
set_option autoImplicit false
set_option pp.maxSteps 25
noncomputable section
namespace PureShimura2.Lattice3.PowerSeriesExpansions
open Matrix MvPowerSeries PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : LayeredIndex m} {τ : ExponentVector T}

theorem goodReduction_of_hypotheses (u0 : UniformConstantsImplication) (intervalGrading : GoodReductionBound2) (binaryEncode : totalVGram) (sub : DensePeriodSubspaceIsTop) (reduction_holds : LinearLeafMapIntoTarget) (jet_algebraic_and_equivariant_holds : expansion_coeff_algebraic_and_equivariant) (integral_subring_characterization_holds : integral_closure_graded_description) (new : exists_canonical_frobenius_evaluation) : exists_lifted_point_with_pi_expansion := by
  intro T m V p G s g Φ x I τ A π S₀ hSetup mp x1 dt o le hCond pi hS
  obtain ⟨⟨c, hcSpec⟩, ⟨pb, fx⟩, fr⟩ := hSetup
  obtain ⟨γ, g1, g2⟩ := indicatorWeight intervalGrading T
  obtain ⟨k, hk, n⟩ := exists_character_ev_ne_zero c
  obtain ⟨lt, hPiProp, hPiCond⟩ := valuation_lt_one4 G pi
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have ex : ∀ f, T.ev x (Φ f) = T.ev x f := fun f => by rw [pb, fx]
  have hTauProp := (jet_algebraic_and_equivariant_holds T m V p G x I τ c).1 hcSpec
  obtain ⟨S, hs⟩ : ∃ S : Subring ℂ, ∀ a, a ∈ S ↔ a ∈ V ∧ a ∈ AlgNumbers := ⟨V.toSubring ⊓ AlgNumbers.toSubfield.toSubring, fun _ => Iff.rfl⟩
  obtain ⟨l, -, l1, hlMem, hlSpec⟩ := hbStep (S := S) (a := (Fin.cons 0 .X : Fin (T.n + 1) → MvPowerSeries (Fin T.n) ℂ))
    (Fin.cases (map_zero _) constantCoeff_X) (Fin.cases (zero_mem _) X_mem_coeffSubring2)
  obtain ⟨τ', hτ⟩ : ∃ τ' : T.R →ₐ[AlgNumbers] MvPowerSeries (Fin T.n) ℂ, ∀ f, τ' f = l (τ f) := ⟨l.comp τ, fun _ => rfl⟩
  have t0 : τ' (m.z (I 0)) = 1 := by rw [hτ, c.2.2.2, hlSpec, x1, map_one]; exact add_zero _
  have tb : ∀ b : Fin T.n, τ' (m.z (I b.succ)) = C (T.ev x (m.z (I b.succ))) + .X b := fun b => by rw [hτ, c.2.2.2, hlSpec]; rfl
  have hConstCoeffTau : ∀ f, constantCoeff (τ' f) = T.ev x f := fun f => by rw [hτ, l1, c.2.2.1]
  have hTauMemS : ∀ {f}, rescaleRange V (τ f) → τ' f ∈ mvPowerSeriesOver S _ := fun {f} h => hτ f ▸ hlMem _ (mem_coeffSubring_iff4.2 fun a => (hs _).2 ⟨h a, hTauProp f a⟩)
  have t1 : ∀ (b : Fin T.n) f, coeff (.single b 1) (τ' f) = coeff (.single b.succ 1) (τ f) := fun b f => by
    have : coeff (.single b 1) (τ' f) = ∑ b', coeff (.single b' 1) (τ f) * coeff (.single b 1) (τ' (m.z (I b'))) :=
      posDef_succ_smul_sub_of_form_le u0 G c (.mk' (fun f => coeff (.single b 1) (τ' f)) fun f g => by simp only [map_add]) (fun f g => by
        simp only [AddMonoidHom.mk'_apply, map_mul, coeff_single_one_mul2, hConstCoeffTau]) (fun a => by simp only [AddMonoidHom.mk'_apply, algHom_algebraMap_eq_C, coeff_single_one_C_eq_zero]) f
    rw [this, Fin.sum_univ_succ, t0, ← map_one C, coeff_single_one_C_eq_zero]
    simp [tb, coeff_single_one_C_eq_zero, coeff_single_one_X2]
  obtain ⟨h', h1, h2⟩ := exists_inv_mem_coeffSubring (hTauMemS (fr (I 0)).1) (by rw [hConstCoeffTau, ex, x1])
  have h3 : constantCoeff h' = 1 := by simpa only [map_mul, hConstCoeffTau, ex, x1, one_mul, map_one] using congrArg constantCoeff h2
  have hψ : ∀ b : Fin T.n, ∃ ψ ∈ mvPowerSeriesOver S (Fin T.n), MvPowerSeries.X b ^ p + p • ψ =
      τ' (Φ (m.z (I b.succ))) * h' - C (T.ev x (m.z (I b.succ))) := fun b => by
    obtain ⟨N, n1, hpMulNEq⟩ : ∃ N ∈ mvPowerSeriesOver S (Fin T.n), p * N = τ' (Φ (m.z (I b.succ)) * m.z (I 0) ^ p - Φ (m.z (I 0)) * m.z (I b.succ) ^ p) :=
      ⟨l (τ (Φ (m.z (I b.succ)) * m.z (I 0) ^ p - Φ (m.z (I 0)) * m.z (I b.succ) ^ p) * C (p : ℂ)⁻¹), hlMem _ (mem_coeffSubring_iff4.2 fun a => (hs _).2 (by
        rw [coeff_mul_C, ← div_eq_mul_inv]; exact ⟨mp _ _ a, div_mem (hTauProp _ a) (natCast_mem _ p)⟩)), by
        rw [hτ, ← map_natCast l, ← map_mul, mul_left_comm, ← map_natCast C, ← map_mul, mul_inv_cancel₀ p0, map_one, mul_one]⟩
    have hConstCoeffEq := congrArg (fun F => (C (constantCoeff F) : MvPowerSeries (Fin T.n) ℂ)) hpMulNEq
    simp only [map_mul, map_sub, map_pow, map_natCast, hConstCoeffTau, ex, x1, map_one] at hConstCoeffEq
    simp only [map_mul, map_sub, map_pow, t0, tb] at hpMulNEq
    have a1 : C (T.ev x (m.z (I b.succ))) ∈ mvPowerSeriesOver S (Fin T.n) := C_mem_coeffSubring3 ((hs _).2 ⟨c.1.1 _, hcSpec _⟩)
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq G.1 (⟨_, a1⟩ : mvPowerSeriesOver S (Fin T.n)) ⟨_, X_mem_coeffSubring2 b⟩
    replace hr : (C (T.ev x (m.z (I b.succ))) + MvPowerSeries.X b) ^ p = C (T.ev x (m.z (I b.succ))) ^ p + MvPowerSeries.X b ^ p +
      (p : MvPowerSeries (Fin T.n) ℂ) * C (T.ev x (m.z (I b.succ))) * MvPowerSeries.X b * r.1 := congrArg Subtype.val hr
    refine ⟨_, add_mem (sub_mem (mul_mem n1 h1) (C_mem_coeffSubring3 (a := constantCoeff N) (mem_coeffSubring_iff4.1 n1 0))) (mul_mem (mul_mem a1 (X_mem_coeffSubring2 b)) r.2), ?_⟩
    rw [nsmul_eq_mul]
    linear_combination h' * hpMulNEq - hConstCoeffEq - (C (T.ev x (m.z (I b.succ))) + MvPowerSeries.X b) ^ p * h2 - hr
  choose ψ hCoeffMem33 hEvalEq45 using hψ
  have hConstCoeffZero : ∀ b, constantCoeff (MvPowerSeries.X b ^ p + p • ψ b) = 0 := fun b => by
    simp only [hEvalEq45, map_sub, map_mul, hConstCoeffTau, ex, h3, constantCoeff_C, mul_one, sub_self]
  have hCoeffSinglePsi : ∀ b d, coeff (.single d 1) (ψ b) = ((p : ℂ)⁻¹ • complexDimension2 x I τ Φ) b d := fun b d => by
    have a := congrArg (coeff (.single d 1)) (hEvalEq45 b)
    have a' := congrArg (coeff (.single d 1)) h2
    rw [map_add, coeff_X_pow, if_neg (fun e => G.1.one_lt.ne (by simpa using congrArg Finsupp.degree e)), map_nsmul, map_sub,
      coeff_single_one_C_eq_zero, coeff_single_one_mul2, hConstCoeffTau, ex, h3, t1, nsmul_eq_mul] at a
    rw [coeff_single_one_mul2, hConstCoeffTau, ex, x1, h3, t1, ← map_one C, coeff_single_one_C_eq_zero] at a'
    refine (eq_inv_mul_iff_mul_eq₀ p0).2 ?_
    rw [complexDimension2, of_apply]
    linear_combination a + T.ev x (m.z (I b.succ)) * a'
  obtain ⟨ε, e1, e2, hEpsSpec⟩ := new V p T.n π ψ S₀ (mvPowerSeriesOver S _) G.1 lt pi (fun F => mem_coeffSubring_iff4.trans ((forall_congr' fun a => hs _).trans forall_and))
    (fun b => ⟨hCoeffMem33 b, by simpa [G.1.ne_zero] using hConstCoeffZero b, (hS b).1, (hS b).2.1, by simp only [hCoeffSinglePsi]; exact (hS b).2.2⟩)
    (by simp only [hCoeffSinglePsi]; exact dt)
  have hExistsPowMulMem : ∀ f ∈ T.fixedPoints A, ∃ j : ℕ, p ^ j * f ∈ m.B V A := fun f h => ((binaryEncode T m V p G).2.1 f).1.imp fun j i =>
    Subring.subset_closure ⟨fun a k => by rw [map_mul, map_pow, map_natCast, h a k], i⟩
  obtain ⟨a, ha⟩ : ∃ a : T.R →ₐ[AlgNumbers] ℂ, ∀ f h, a f = ε ⟨τ' f, h⟩ := by
    obtain ⟨a, ha⟩ := exists_extension_of_p_integral ((mvPowerSeriesOver S _).comap τ'.toRingHom) (ε.comp (τ'.toRingHom.restrict _ _ fun _ h => h)) (p := p)
      (map_natCast (algebraMap AlgNumbers T.R) p ▸ (Nat.cast_ne_zero.2 G.1.ne_zero : (p : AlgNumbers) ≠ 0).isUnit.map _) p0 fun f =>
        ((binaryEncode T m V p G).2.1 f).1.imp fun j i => i.map_of_comp_eq (Subring.inclusion fun f h => hTauMemS (hCond f (mem_B_of_mem_A_top le h)))
          (RingHom.id _) rfl
    refine ⟨⟨a, fun d => ?_⟩, fun f h => ha ⟨f, h⟩⟩
    obtain ⟨j, hj⟩ := hExistsPowMulMem _ fun a _ => (T.ρ a).commutes d
    have := (ha ⟨_, hTauMemS (hCond _ hj)⟩).trans (e1 _ (p ^ j * d.1) (show τ' (p ^ j * algebraMap AlgNumbers T.R d) = _ by
      simp only [map_mul, map_pow, map_natCast, algHom_algebraMap_eq_C]))
    simp only [map_mul, map_pow, map_natCast] at this
    exact mul_left_cancel₀ (pow_ne_zero j p0) this
  obtain ⟨L, hLProp, L1, L2, hLSpec⟩ := hbStep hConstCoeffZero fun b => add_mem (pow_mem (X_mem_coeffSubring2 b) p) (nsmul_mem (hCoeffMem33 b) p)
  have sc : ∀ {B : Type} [CommRing B] [Algebra AlgNumbers B] (b : T.R →ₐ[AlgNumbers] B) (t : B) j u, T.extendedDegree j u →
      (Polynomial.aevalTower b t).comp γ u = b u * t ^ j := fun b t j u d =>
    (congrArg (Polynomial.aevalTower b t) (g2 j u d)).trans (Polynomial.eval₂_monomial _ _)
  have key : ∀ j u, T.extendedDegree j u → τ' (Φ u) * h' ^ j = L (τ' u) := fun j u d => by
    refine (sc (τ'.comp Φ.toAlgHom) h' j u d).symm.trans ((sub T m V p G k hk x I τ n c.2.2 _ _ (fun f => ?_) u).trans
      (Eq.trans ?_ (sub T m V p G k hk x I τ n c.2.2 _ (L.comp τ') (fun f => (L1 _).trans (hConstCoeffTau f)) u).symm))
    · exact (Polynomial.hom_eval₂ (γ f) _ constantCoeff h').trans ((congrArg₂ (fun a b => (γ f).eval₂ a b)
        (RingHom.ext fun f => (hConstCoeffTau _).trans (ex f)) h3).trans (g1 f x))
    · refine congrArg (subst · (τ u)) (funext fun b => congrArg (· - _) ((sc _ _ 1 _ (m.hOneLeZ2 _)).trans ?_))
      show τ' (Φ _) * h' ^ 1 = L (τ' _)
      refine Fin.cases ?_ (fun b => ?_) b
      · rw [t0, map_one, pow_one, h2]
      · rw [tb, hLSpec, hEvalEq45, pow_one, add_sub_cancel]
  obtain ⟨t, ht⟩ : ∃ t, t = ε ⟨h', h1⟩ := ⟨_, rfl⟩
  have hPhiMulPowEqEv : ∀ j, ∀ u ∈ m.B V A, T.extendedDegree j u → a (Φ u) * t ^ j = T.ev x u := fun j u b d => by
    have mem : τ' (Φ u) ∈ mvPowerSeriesOver S _ := by
      rw [← mul_one (τ' _), ← one_pow j, ← h2, mul_pow, mul_left_comm, key j u d]
      exact mul_mem (pow_mem (hTauMemS (fr _).1) j) (L2 _ (hTauMemS (hCond u b)))
    rw [ha _ mem, ht, ← map_pow ε, ← map_mul ε, ← hConstCoeffTau]
    exact e2 _ ⟨_, hTauMemS (hCond u b)⟩ ((key j u d).trans (hLProp _))
  have hCoordSpec := fun i => hPhiMulPowEqEv 1 _ (mem_B_of_mem_A_top le (intCastMatrixHom m V i).2) (m.hOneLeZ2 i)
  have hTNeZero : t ≠ 0 := fun z => by
    have := (hCoordSpec (I 0)).trans x1
    rw [z, pow_one, mul_zero] at this
    exact zero_ne_one this
  have hTMem : t ∈ AlgNumbers := by
    have := algHom_mem_of_generators_mem binaryEncode G ((Polynomial.aevalTower (a.comp Φ.toAlgHom) t).comp γ) (fun i => Set.mem_of_eq_of_mem
      ((sc _ _ 1 _ (m.hOneLeZ2 i)).trans (hCoordSpec i)) (hcSpec i)) (Φ.symm (m.z (I 0)))
    rwa [sc _ _ 1 _ (automorph_preserves_degree (s := s⁻¹) (g := g⁻¹) (fun y f => by
      rw [← Φ.apply_symm_apply f, pb, T.stabilizer_proj_eq_of_cond_indep, smul_inv_smul, smul_inv_smul, Φ.symm_apply_apply]) (m.hOneLeZ2 _)), show a.comp Φ.toAlgHom
        (Φ.symm _) = 1 from (congrArg a (Φ.apply_symm_apply _)).trans ((ha _ (t0 ▸ one_mem _)).trans (e1 _ 1
          (t0.trans (map_one C).symm))), one_mul, pow_one] at this
  have hAMem : ∀ f, a f ∈ AlgNumbers := fun f => Φ.apply_symm_apply f ▸ algHom_mem_of_generators_mem binaryEncode G (a.comp Φ.toAlgHom) (fun i => Set.mem_of_eq_of_mem
    (eq_div_of_mul_eq (pow_ne_zero 1 hTNeZero) (hCoordSpec i)) (div_mem (hcSpec i) (pow_mem hTMem 1))) (Φ.symm f)
  have hValLtOne : ∀ f, rescaleRange V (τ f) → V.valuation ((a f - T.ev x f) / π - ∑ d : Fin T.n, coeff (.single d.succ 1) (τ f) * S₀ d) < 1 :=
    fun f h => by simpa only [← ha, hConstCoeffTau, t1] using hEpsSpec ⟨_, hTauMemS h⟩ (ha f _ ▸ hAMem f)
  obtain ⟨y, hy⟩ := (reduction_holds T m _ ((T.up A o).2.1 _ ((T.up A o).2.2 g⁻¹))).2 a (c.1.2.imp fun d e => ⟨e.1, fun z => by
    have i := hCond (m.generatorMonomial d) (mem_B_of_mem_A_top le (prod_mem fun i _ => pow_mem (intCastMatrixHom m V i).2 _))
    have := valuation_mul_lt_one_of_lt_of_mem hPiCond (add_mem (mem_of_valuation_lt_one2 (hValLtOne _ i)) (sum_mem fun d (_ : d ∈ Finset.univ) => mul_mem (i (.single d.succ 1)) (hS d).1))
    rw [sub_add_cancel, mul_div_cancel₀ _ hPiProp, z, zero_sub, Valuation.map_neg] at this
    exact this.ne e.2⟩)
  have hEvEq : ∀ f ∈ T.fixedPoints A, T.ev y f = a f := fun f h => (hy f fun b k => h b k.1).symm
  have hEvalSpec := fun f => ((integral_subring_characterization_holds T m V p G).2 A f).1.1
  refine ⟨y, (m.sep A o le x ((Units.mk0 t hTNeZero * s) • g • y) fun f h => ?_).imp fun b e => ⟨e.1, _, e.2⟩,
    fun i => hEvEq _ (hEvalSpec _ (mem_B_of_mem_A_top le (intCastMatrixHom m V i).2)).1 ▸ hAMem _, fun f h i => hEvEq f h ▸ hValLtOne f i⟩
  obtain ⟨j, hj⟩ := hExistsPowMulMem f h
  obtain ⟨N, u, u1, hSepSpec⟩ := ((integral_subring_characterization_holds T m V p G).2 A _).2 hj
  have : T.ev ((Units.mk0 t hTNeZero * s) • g • y) (p ^ j * f) = T.ev x (p ^ j * f) := by
    rw [hSepSpec, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, ← hPhiMulPowEqEv i _ (u1 i).2 (u1 i).1, mul_comm, hy _ (by
      rintro _ ⟨-, b, k, rfl⟩
      exact automorph_fixed_of_conjugate_fixed intervalGrading pb (by simpa [mul_assoc] using (hEvalSpec _ (u1 i).2).1 b k)), pb]
    exact (u1 i).1 _ _
  simp only [map_mul, map_pow, map_natCast] at this
  exact mul_left_cancel₀ (pow_ne_zero j p0) this

end PureShimura2.Lattice3.PowerSeriesExpansions
