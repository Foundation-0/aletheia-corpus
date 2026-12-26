/- Reading edition
Shows that algebraic numbers are integral and fixed by Galois automorphisms that move them
only slightly, at almost all primes. Invariant functions are then fixed whenever the
coordinates are fixed.
-/

import P.PureShimura.A.AlmostAllPrimesCombinators
set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.SpanProof
open PureShimura2.MatrixGroup PureShimura2.ModPFrobenius PureShimura2.AsympMonotone.T PureShimura2.MatrixGroup.AuxiliaryBounds

theorem algebraic_galois_rigid_almost_all {c : ℂ} (h : IsAlgebraic ℚ c) : ForAlmostAllPrimes fun _ V => c ∈ V ∧ ∀ σ : ℂ ≃+* ℂ, V.valuation (σ c - c) < 1 → σ c = c := by
  obtain ⟨P, n, e⟩ := id h
  refine mono22 (forAlmostAllPrimes_and (den h) (forAlmostAllPrimes_finite_forall fun d : P.rootSet ℂ => den (((isAlgebraic_of_mem_rootSet d.2).sub h).inv))) fun _ V k => ⟨k.1, fun σ l =>
    sub_eq_zero.1 (((valuation_lt_one_iff5 V).1 l).resolve_right fun z => z (k.2 ⟨σ c, (Polynomial.mem_rootSet_of_ne n).2 ?_⟩))⟩
  exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom c P).trans (by rw [e, map_zero])
variable {T : AuxiliaryBounds} {m : T.termModel} {x : T.X} {k : IntermediateField ℚ ℂ}
theorem exists_poly_relation2 (h : m.CoordinatesIn k x) (f : T.R) : IsAlgebraic k (T.ev x f) := by
  have a : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ integralClosure k ℂ := m.aLeM (S := (integralClosure k ℂ).toSubring.comap (T.ev x : T.R →+* ℂ))
    (fun c _ => show IsIntegral k (T.ev x _) from (T.ev x).commutes c ▸ (mem_algebraicClosure_iff'.1 c.2).tower_top)
    fun i => isIntegral_algebraMap (x := (⟨_, h i⟩ : k))
  exact (isIntegral_trans (A := integralClosure k ℂ) _ ((m.isIntegral_over_A_top f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict _ fun b => a b b.2) (T.ev x : T.R →+* ℂ) rfl)).isAlgebraic
theorem galois_fixes_invariant_ev_almost_all {f : T.R} (h : f ∈ T.fixedPoints m.Γ) : ForAlmostAllPrimes fun _ V => ∀ x (σ : ℂ ≃+* ℂ), (∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (σ a - a) < 1) →
    (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) → σ (T.ev x f) = T.ev x f := by
  refine mono22 (truncatedStep m (fun V => ⨅ s : {s : T.X × (ℂ ≃+* ℂ) // (∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (s.2 a - a) < 1) ∧
    ∀ i, s.2 (T.ev s.1 (m.z i)) = T.ev s.1 (m.z i)}, (s.1.2.toRingHom.comp (T.ev s.1.1 : T.R →+* ℂ)).eqLocus (T.ev s.1.1))
    (fun c => mono22 (algebraic_galois_rigid_almost_all (mem_algebraicClosure_iff.1 c.2)) fun _ V k => Subring.mem_iInf.2 fun s => ?_)
    (fun V i => Subring.mem_iInf.2 fun s => s.2.2 i) h) fun _ V k x σ a b => Subring.mem_iInf.1 k ⟨(x, σ), a, b⟩
  change s.1.2 (T.ev _ _) = T.ev _ _
  rw [AlgHom.commutes]
  exact k.2 _ (s.2.1 _ k.1 (mem_algebraicClosure_iff.1 c.2))

theorem galois_statement_of_inputs (hSplitting2 : exists_invariant_sum_detecting_subgroup) : InertiaAutoFixesIntegral := by
  classical
  intro T m E
  obtain ⟨A, l, fx⟩ := m.level_bound fun f : E => f.1
  obtain ⟨G, _, _, _, q, hDefinable, hFormula, -, hEmbedSpec⟩ := l.embedInterval ⊤
  have up : ∀ {f}, f ∈ T.fixedPoints A → f ∈ m.B ⊤ A := fun h => m.mem_integral_iff.2 ⟨h, m.isIntegral_over_A_top _⟩
  refine mono22 (forAlmostAllPrimes_finite_forall (P := fun (i : E × m.χ) _ V => ∀ x (k : IntermediateField ℚ ℂ) (σ : ℂ ≃+* ℂ), m.CoordinateFamily V x → m.CoordinatesIn k x →
    (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
    V.valuation (T.ev x (m.generatorMonomial i.2)) = 1 → σ (T.ev x i.1) = T.ev x i.1) fun i => ?_) fun _ V h x k σ a b c d f u =>
      a.2.elim fun e v => h (⟨f, u⟩, ⟨e, v.1⟩) x k σ a b c d v.2
  obtain ⟨N, n, d, a, b, h1, h2⟩ := hSplitting2 T m A ⟨l.op, l.le, l.norm2⟩ _ i.2.2
  have mu := pow_mem (m.monomial_mem2 (K := ⊤) ⊤ i.2) N
  obtain ⟨t, t1, t2⟩ := galois_descent_difference_vanishes (G := G) (a := fun j => ⟨_, up (h1 j).1⟩) (b := fun j => ⟨_, up (h1 j).2.1⟩) (μ := ⟨_, m.A_top_le_B l.le mu⟩)
    (hDefinable.forall.2 fun g => Subtype.ext (by
      simp only [hEmbedSpec, hFormula, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, h2 _ g.2, apply_ite Subtype.val, ZeroMemClass.coe_zero]))
    ⟨_, up (fx i.1)⟩
  refine mono22 (forAlmostAllPrimes_and (forAlmostAllPrimes_and (forAlmostAllPrimes_finite_forall fun j => galois_fixes_invariant_ev_almost_all (f := (t j).1) fun g u => congrArg Subtype.val ((hEmbedSpec ⟨g, u⟩ _).symm.trans (t1 ..)))
    (galois_fixes_invariant_ev_almost_all (m.mem_invariants_of_mem_A mu))) (forAlmostAllPrimes_finite_forall fun j => forAlmostAllPrimes_and (hScaledIndicator m (a j)) (hScaledIndicator m (b j)))) fun _ V ⟨⟨e1, e2⟩, hSecond⟩ x k σ h r s z v => ?_
  have s' := fun a u (w : IsAlgebraic ℚ a) => s a u (w.tower_top k)
  have v' : V.valuation (T.ev x (m.generatorMonomial i.2 ^ N)) = 1 := by rw [map_pow, map_pow, v, one_pow]
  refine sub_eq_zero.1 ((mul_eq_zero.1 (t2 ℂ ((T.ev x : T.R →+* ℂ).comp (Subring.subtype _)) (σ.toRingHom.comp ((T.ev x : T.R →+* ℂ).comp
    (Subring.subtype _))) (fun j => e1 j x σ s' z) (e2 x σ s' z))).resolve_left (mul_ne_zero (fun e => ?_) fun e => ?_))
  · exact zero_ne_one ((map_zero _).symm.trans ((congrArg V.valuation e).symm.trans v'))
  have := V.valuation.map_sum_lt one_ne_zero fun j (_ : j ∈ Finset.univ) => valuation_mul_lt_one_of_lt V (s _ (ev_mem_of_wittFamily h (hSecond j).1) (exists_poly_relation2 r _)) (ev_mem_of_wittFamily h (hSecond j).2)
  have e' : ∑ j, T.ev x (a j) * T.ev x (b j) = T.ev x (m.generatorMonomial i.2 ^ N) := by simpa using congrArg (T.ev x) (h2 1 (one_mem _))
  simp only [sub_mul, Finset.sum_sub_distrib] at this
  rw [show ∑ j, σ (T.ev x (a j)) * T.ev x (b j) = 0 from e, e', zero_sub, Valuation.map_neg, v'] at this
  exact this.false

end PureShimura2.Lattice3.SpanProof
