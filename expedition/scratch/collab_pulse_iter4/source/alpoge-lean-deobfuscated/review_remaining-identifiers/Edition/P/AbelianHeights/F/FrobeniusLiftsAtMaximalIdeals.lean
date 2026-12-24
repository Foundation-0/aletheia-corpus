/- Reading edition
Combines minimal polynomial degree bounds, residue field Frobenius identities and
conjugacy to construct automorphisms fixing prescribed elements and satisfying local power
congruences.
-/

import P.AbelianHeights.F.FunctionFieldGaloisCharacters

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Semiabelian2

open Function

section WittWeights2

variable {k : Type} [Field k]

theorem parameter_mem_integral_closure : rationalVariable k ∈ integralClosureOver (rationalVariable k) :=
  (mem_integralClosure_iff _ _).2 (isIntegral_algebraMap (R := Algebra.adjoin k {rationalVariable k})
    (x := ⟨rationalVariable k, Algebra.self_mem_adjoin_singleton k _⟩))

theorem algebraic_mem_integral_closure2 {c : algClosureRatFunc k} (hc : IsAlgebraic k c) :
    c ∈ integralClosureOver (rationalVariable k) :=
  (mem_integralClosure_iff _ _).2 (hc.isIntegral.tower_top (A := Algebra.adjoin k {rationalVariable k}))

theorem polynomial_algebraMap_eq_aeval :
    algebraMap (Polynomial k) (algClosureRatFunc k) = (Polynomial.aeval (rationalVariable k)).toRingHom := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · rw [IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (algClosureRatFunc k), RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    simp
  · simp [rationalVariable, IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (algClosureRatFunc k),
      RatFunc.algebraMap_X]

theorem coe_aeval_integral_closure (x : integralClosureOver (rationalVariable k)) (f : Polynomial k) :
    ((Polynomial.aeval x f : integralClosureOver (rationalVariable k)) : algClosureRatFunc k) =
      Polynomial.aeval (x : algClosureRatFunc k) f := by
  simpa using (Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom k (integralClosureOver (rationalVariable k)) (algClosureRatFunc k)) x f).symm

theorem isIntegral_polynomial_of_mem_closure {y : algClosureRatFunc k} (hy : y ∈ integralClosureOver (rationalVariable k)) :
    IsIntegral (Polynomial k) y := by
  obtain ⟨p, hMonic93, hp⟩ := (mem_integralClosure_iff _ _).1 hy
  let ψ : Polynomial k →ₐ[k] Algebra.adjoin k {rationalVariable k} :=
    Polynomial.aeval ⟨rationalVariable k, Algebra.self_mem_adjoin_singleton k _⟩
  have hψ : Surjective ψ := by
    rintro ⟨r, hr⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
    obtain ⟨h, rfl⟩ := hr
    exact ⟨h, Subtype.ext (by simp [ψ, Polynomial.aeval_subalgebra_coe])⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective ψ.toRingHom hψ p)) hMonic93
  refine ⟨q, hqm, ?_⟩
  have hcomp : algebraMap (Polynomial k) (algClosureRatFunc k) =
      (algebraMap (Algebra.adjoin k {rationalVariable k}) (algClosureRatFunc k)).comp ψ.toRingHom := by
    rw [polynomial_algebraMap_eq_aeval]
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [ψ]
  rw [hcomp, ← Polynomial.eval₂_map, hq]
  exact hp

theorem map_mem_closure_of_fix_parameter (τ : algClosureRatFunc k →+* algClosureRatFunc k)
    (hk : ∀ c : k, τ (algebraMap k _ c) = algebraMap k _ c) (ht : τ (rationalVariable k) = rationalVariable k) :
    ∀ x ∈ integralClosureOver (rationalVariable k), τ x ∈ integralClosureOver (rationalVariable k) := by
  have hR : ∀ r ∈ Algebra.adjoin k {rationalVariable k}, τ r = r := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ht
    | algebraMap c => exact hk c
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  intro x hx
  obtain ⟨p, hMonic93, hp⟩ := (mem_integralClosure_iff _ _).1 hx
  refine (mem_integralClosure_iff _ _).2 ⟨p, hMonic93, ?_⟩
  have hc : τ.comp (algebraMap (Algebra.adjoin k {rationalVariable k}) (algClosureRatFunc k)) = algebraMap _ _ := by
    ext r; exact hR r.1 r.2
  rw [← hc, ← Polynomial.hom_eval₂, hp, map_zero]

theorem algebraic_mem_proper_ideal_eq_zero {P : Ideal (integralClosureOver (rationalVariable k))} (hP : P ≠ ⊤)
    {z : integralClosureOver (rationalVariable k)} (hz : IsAlgebraic k (z : algClosureRatFunc k)) (hzMem41 : z ∈ P) : z = 0 := by
  by_contra h
  have hzCoeNeZero : (z : algClosureRatFunc k) ≠ 0 := fun h' => h (Subtype.ext h')
  have hinv := algebraic_mem_integral_closure2 hz.inv
  exact hP (Ideal.eq_top_of_isUnit_mem P hzMem41
    (IsUnit.of_mul_eq_one (a := z) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hzCoeNeZero))))

theorem frobenius_iterate_apply [Fintype k] {R : Type} [CommRing R] [Algebra k R] (n : ℕ)
    (x : R) : ((FiniteField.frobeniusAlgHom k R).toRingHom ^ n) x = x ^ (Fintype.card k ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [RingHom.coe_pow] at ih ⊢
    rw [Function.iterate_succ_apply', ih]
    simp [← pow_mul, pow_succ]

end WittWeights2

section FrobeniusBounds

variable {k : Type} [Field k]

theorem exists_distinct_minpolys (k : Type) [Field k] (N : ℕ) :
    ∃ f : Fin N → Polynomial k, Injective f ∧
      ∀ i, ∃ b : algClosureRatFunc k, IsIntegral k b ∧ f i = minpoly k b := by
  let A : Set (algClosureRatFunc k) := {b | IsIntegral k b}
  let M : Set (Polynomial k) := (fun b => minpoly k b) '' A
  have hA : A.Infinite := by
    have : IsAlgClosed (algebraicClosure k (algClosureRatFunc k)) :=
      (inferInstance : IsAlgClosure k (algebraicClosure k (algClosureRatFunc k))).isAlgClosed
    have hsub : Set.range (fun x : algebraicClosure k (algClosureRatFunc k) => (x : algClosureRatFunc k)) ⊆ A := by
      rintro _ ⟨x, rfl⟩
      exact (mem_algebraicClosure_iff.1 x.2).isIntegral
    exact Set.Infinite.mono hsub (Set.infinite_range_of_injective Subtype.val_injective)
  have hM : M.Infinite := by
    intro hfin
    apply hA
    refine (hfin.biUnion fun f _ => f.rootSet_finite (algClosureRatFunc k)).subset ?_
    intro b hb
    simp only [Set.mem_iUnion]
    refine ⟨minpoly k b, ⟨b, hb, rfl⟩, ?_⟩
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hb, minpoly.aeval k b⟩
  let e := hM.natEmbedding
  refine ⟨fun i => (e i.val).1, fun i j h => Fin.ext (e.injective (Subtype.ext h)), fun i => ?_⟩
  obtain ⟨b, hb, hbe⟩ := (e i.val).2
  exact ⟨b, hb, hbe.symm⟩

theorem exists_maximal_ideal_containing_aeval {f : Polynomial k} (hf : 0 < f.natDegree) :
    ∃ P : Ideal (integralClosureOver (rationalVariable k)), P.IsMaximal ∧
      Polynomial.aeval (⟨rationalVariable k, parameter_mem_integral_closure⟩ : integralClosureOver (rationalVariable k)) f ∈ P := by
  let coordAlgebra := Algebra.adjoin k {rationalVariable k}
  let t0 : coordAlgebra := ⟨rationalVariable k, Algebra.self_mem_adjoin_singleton k _⟩
  have hCoordTranscendental : Transcendental k (rationalVariable k) := by
    unfold rationalVariable
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc k) (algClosureRatFunc k)).injective]
    exact RatFunc.transcendental_X
  have hAevalNotUnit : ¬ IsUnit (Polynomial.aeval t0 f) := by
    rintro ⟨u, hu⟩
    obtain ⟨h, hh⟩ : ∃ h : Polynomial k, Polynomial.aeval (rationalVariable k) h = ((u⁻¹ : coordAlgebraˣ) : coordAlgebra) := by
      have := ((u⁻¹ : coordAlgebraˣ) : coordAlgebra).2
      change _ ∈ Algebra.adjoin k {rationalVariable k} at this
      rw [Algebra.adjoin_singleton_eq_range_aeval] at this
      obtain ⟨h, hh⟩ := this
      exact ⟨h, hh⟩
    have h1 : Polynomial.aeval (rationalVariable k) (f * h - 1) = 0 := by
      have hmul : ((u : coordAlgebra) * ((u⁻¹ : coordAlgebraˣ) : coordAlgebra)) = 1 := u.mul_inv
      rw [hu] at hmul
      have hc := congrArg Subtype.val hmul
      rw [map_sub, map_mul, map_one, hh, ← sub_eq_zero.2 hc]
      simp [t0, coordAlgebra, Polynomial.aeval_subalgebra_coe]
    have h2 : f * h - 1 = 0 := by
      by_contra hNonzero
      exact hCoordTranscendental ⟨_, hNonzero, h1⟩
    have h3 : IsUnit f := IsUnit.of_mul_eq_one h (sub_eq_zero.1 h2)
    have := Polynomial.natDegree_eq_zero_of_isUnit h3
    omega
  obtain ⟨P0, hP0, hSpanLeMaximal⟩ := Ideal.exists_le_maximal (Ideal.span {Polynomial.aeval t0 f})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := integralClosureOver (rationalVariable k)) P0 (by
      intro x hx
      have hx0 : x = 0 := Subtype.ext (by
        have := congrArg Subtype.val ((RingHom.mem_ker).1 hx)
        exact this)
      rw [hx0]; exact P0.zero_mem)
  refine ⟨Q, hQ, ?_⟩
  have hmem : Polynomial.aeval t0 f ∈ Q.under coordAlgebra := hQP ▸ hSpanLeMaximal (Ideal.subset_span rfl)
  have heq : algebraMap coordAlgebra (integralClosureOver (rationalVariable k)) (Polynomial.aeval t0 f) =
      Polynomial.aeval (⟨rationalVariable k, parameter_mem_integral_closure⟩ : integralClosureOver (rationalVariable k)) f := by
    apply Subtype.ext
    rw [coe_aeval_integral_closure]
    simp [t0, coordAlgebra, Polynomial.aeval_subalgebra_coe]
  rw [← heq]
  exact hmem

theorem minpoly_natDegree_le_finrank (E : IntermediateField (RatFunc k) (algClosureRatFunc k))
    [FiniteDimensional (RatFunc k) E] {y : algClosureRatFunc k} (hyMem53 : y ∈ E)
    (hyi : IsIntegral (Polynomial k) y) :
    (minpoly (Polynomial k) y).natDegree ≤ Module.finrank (RatFunc k) E := by
  have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc k) hyi
  have h2 : (minpoly (RatFunc k) y).natDegree ≤ Module.finrank (RatFunc k) E := by
    rw [← IntermediateField.minpoly_eq (⟨y, hyMem53⟩ : E)]
    exact minpoly.natDegree_le _
  rwa [h1, Polynomial.natDegree_map_eq_of_injective
    (IsFractionRing.injective (Polynomial k) (RatFunc k))] at h2

end FrobeniusBounds

section FieldExtensions5

variable {k : Type} [Field k]

theorem evalTwo_eq_zero_of_aeval_eq_zero (y : integralClosureOver (rationalVariable k)) (g : Polynomial (Polynomial k))
    (hg : Polynomial.aeval (y : algClosureRatFunc k) g = 0) :
    g.eval₂ (Polynomial.aeval (⟨rationalVariable k, parameter_mem_integral_closure⟩ : integralClosureOver (rationalVariable k))).toRingHom y
      = 0 := by
  apply Subtype.ext
  have hc : (algebraMap (integralClosureOver (rationalVariable k)) (algClosureRatFunc k)).comp
      (Polynomial.aeval (⟨rationalVariable k, parameter_mem_integral_closure⟩ : integralClosureOver (rationalVariable k))).toRingHom =
      algebraMap (Polynomial k) (algClosureRatFunc k) := by
    rw [polynomial_algebraMap_eq_aeval]
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C]
      rfl
    · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_X]
      rfl
  have := Polynomial.hom_eval₂ g
    (Polynomial.aeval (⟨rationalVariable k, parameter_mem_integral_closure⟩ : integralClosureOver (rationalVariable k))).toRingHom
    (algebraMap (integralClosureOver (rationalVariable k)) (algClosureRatFunc k)) y
  rw [hc] at this
  exact this.trans hg

theorem frobenius_factorial_fixes_root [Fintype k] {F : Type} [Field F] [Algebra k F]
    (f : Polynomial k) (hfNe32 : f ≠ 0) (A D : ℕ) (hfA : f.natDegree ≤ A) (b z : F)
    (hb : Polynomial.aeval b f = 0) (g : Polynomial (Polynomial k)) (hgm : g.Monic)
    (hDegLe101 : g.natDegree ≤ D) (hz : g.eval₂ (Polynomial.aeval b).toRingHom z = 0) :
    z ^ (Fintype.card k ^ (A * D).factorial) = z := by
  classical
  have hIntegral98 : IsIntegral k b := (show IsAlgebraic k b from ⟨f, hfNe32, hb⟩).isIntegral
  let fieldB := IntermediateField.adjoin k {b}
  have : FiniteDimensional k fieldB := IntermediateField.adjoin.finiteDimensional hIntegral98
  have : Finite fieldB := Module.finite_of_finite k
  let _ : Fintype fieldB := Fintype.ofFinite _
  have hCardFieldB : Fintype.card fieldB = Fintype.card k ^ Module.finrank k fieldB := Module.card_eq_pow_finrank
  have hAdjoinRankLe : Module.finrank k fieldB ≤ A := by
    rw [IntermediateField.adjoin.finrank hIntegral98]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd k b hb) hfNe32).trans hfA
  have hAdjoinRankPos : 0 < Module.finrank k fieldB := Module.finrank_pos
  let bInField : fieldB := ⟨b, IntermediateField.mem_adjoin_simple_self k b⟩
  let G := g.map (Polynomial.aeval bInField).toRingHom
  have hGMonic : G.Monic := hgm.map _
  have hGDegLe : G.natDegree ≤ D := by
    rw [hgm.natDegree_map]; exact hDegLe101
  have hG : Polynomial.aeval z G = 0 := by
    have hc1 : (algebraMap (↥fieldB) F).comp (Polynomial.aeval bInField).toRingHom =
        (Polynomial.aeval (R := k) b).toRingHom := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C]
        rfl
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X]
        rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc1, hz]
  have hzi : IsIntegral fieldB z := ⟨G, hGMonic, hG⟩
  let fieldZ := IntermediateField.adjoin fieldB {z}
  have : FiniteDimensional fieldB fieldZ := IntermediateField.adjoin.finiteDimensional hzi
  have : Finite fieldZ := Module.finite_of_finite fieldB
  let _ : Fintype fieldZ := Fintype.ofFinite _
  have hCardFieldZ : Fintype.card fieldZ = Fintype.card fieldB ^ Module.finrank fieldB fieldZ :=
    Module.card_eq_pow_finrank
  have hRelativeRankLe : Module.finrank fieldB fieldZ ≤ D := by
    rw [IntermediateField.adjoin.finrank hzi]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd fieldB _ hG) hGMonic.ne_zero).trans hGDegLe
  have hRelativeRankPos : 0 < Module.finrank fieldB fieldZ := Module.finrank_pos
  obtain ⟨j, hj⟩ : Module.finrank k fieldB * Module.finrank fieldB fieldZ ∣ (A * D).factorial :=
    Nat.dvd_factorial (Nat.mul_pos hAdjoinRankPos hRelativeRankPos) (Nat.mul_le_mul hAdjoinRankLe hRelativeRankLe)
  have key := FiniteField.pow_card_pow j
    (⟨z, IntermediateField.mem_adjoin_simple_self fieldB _⟩ : fieldZ)
  rw [hCardFieldZ, hCardFieldB, ← pow_mul, ← pow_mul, ← mul_assoc, ← hj] at key
  exact congrArg Subtype.val key

theorem frobenius_sub_mem_maximal_ideal [Fintype k] (P : Ideal (integralClosureOver (rationalVariable k))) [P.IsMaximal]
    (f : Polynomial k) (hfNe32 : f ≠ 0) (A D : ℕ) (hfA : f.natDegree ≤ A)
    (hfP : Polynomial.aeval (⟨rationalVariable k, parameter_mem_integral_closure⟩ : integralClosureOver (rationalVariable k)) f ∈ P)
    (y : integralClosureOver (rationalVariable k)) (hyi : IsIntegral (Polynomial k) (y : algClosureRatFunc k))
    (hMinpolyDeg2 : (minpoly (Polynomial k) (y : algClosureRatFunc k)).natDegree ≤ D) :
    y ^ (Fintype.card k ^ (A * D).factorial) - y ∈ P := by
  let _ : Field (integralClosureOver (rationalVariable k) ⧸ P) := Ideal.Quotient.field P
  let paramElt : integralClosureOver (rationalVariable k) := ⟨rationalVariable k, parameter_mem_integral_closure⟩
  let π := Ideal.Quotient.mkₐ k P
  have hb : Polynomial.aeval (π paramElt) f = 0 := by
    rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 hfP]
  have hgm : (minpoly (Polynomial k) (y : algClosureRatFunc k)).Monic := minpoly.monic hyi
  have hz : (minpoly (Polynomial k) (y : algClosureRatFunc k)).eval₂ (Polynomial.aeval (π paramElt)).toRingHom
      (π y) = 0 := by
    have hc1 : (Polynomial.aeval (R := k) (π paramElt)).toRingHom =
        π.toRingHom.comp (Polynomial.aeval (R := k) paramElt).toRingHom := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C, AlgHom.commutes]
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X]
    rw [hc1]
    refine (Polynomial.hom_eval₂ (minpoly (Polynomial k) (y : algClosureRatFunc k))
      (Polynomial.aeval (R := k) paramElt).toRingHom π.toRingHom y).symm.trans ?_
    rw [evalTwo_eq_zero_of_aeval_eq_zero y _ (minpoly.aeval _ _), map_zero]
  have key := frobenius_factorial_fixes_root f hfNe32 A D hfA (π paramElt) (π y) hb _ hgm hMinpolyDeg2 hz
  rw [← Ideal.Quotient.eq]
  simpa [π, map_pow] using key

theorem local_power_map_of_congruence (P : Ideal (integralClosureOver (rationalVariable k))) [hP : P.IsPrime]
    (O : ValuationSubring (algClosureRatFunc k))
    (hO : ∀ x, x ∈ O ↔ ∃ a b : integralClosureOver (rationalVariable k), b ∉ P ∧ x * b = a)
    (hN : ∀ x : integralClosureOver (rationalVariable k), x.1 ∈ O.nonunits ↔ x ∈ P)
    (φ : algClosureRatFunc k →+* algClosureRatFunc k) (Q : ℕ)
    (hPhi4 : ∀ x ∈ integralClosureOver (rationalVariable k), φ x ∈ integralClosureOver (rationalVariable k))
    (hφ : ∀ x : integralClosureOver (rationalVariable k), (⟨φ x, hPhi4 x x.2⟩ : integralClosureOver (rationalVariable k)) - x ^ Q ∈ P) :
    AgreeModMaximal O φ (· ^ Q) := by
  intro x hx
  obtain ⟨a, b, hb, hab⟩ := (hO x).1 hx
  let aLift : integralClosureOver (rationalVariable k) := ⟨φ a, hPhi4 a a.2⟩
  let bLift : integralClosureOver (rationalVariable k) := ⟨φ b, hPhi4 b b.2⟩
  have hbPowNotMem : b ^ Q ∉ P := fun h => hb (hP.mem_of_pow_mem Q h)
  have hbLiftNotMem : bLift ∉ P := by
    intro h
    apply hbPowNotMem
    have : b ^ Q = bLift - (bLift - b ^ Q) := by ring
    rw [this]
    exact P.sub_mem h (hφ b)
  have hPhiMul : φ x * φ b = φ a := by rw [← map_mul, hab]
  have hPhiXMem : φ x ∈ O := (hO _).2 ⟨aLift, bLift, hbLiftNotMem, hPhiMul⟩
  refine ⟨hPhiXMem, O.pow_mem hx Q, ?_⟩
  let B : integralClosureOver (rationalVariable k) := bLift * b ^ Q
  have hB : B ∉ P := by
    intro h
    rcases hP.mem_or_mem h with h | h
    · exact hbLiftNotMem h
    · exact hbPowNotMem h
  let n : integralClosureOver (rationalVariable k) := aLift * b ^ Q - a ^ Q * bLift
  have hn : n ∈ P := by
    have : n = (aLift - a ^ Q) * b ^ Q - a ^ Q * (bLift - b ^ Q) := by ring
    rw [this]
    exact P.sub_mem (P.mul_mem_right _ (hφ a)) (P.mul_mem_left _ (hφ b))
  have hab' : x ^ Q * (b : algClosureRatFunc k) ^ Q = (a : algClosureRatFunc k) ^ Q := by rw [← mul_pow, hab]
  have hDiffMulBEq : (φ x - x ^ Q) * (B : algClosureRatFunc k) = (n : algClosureRatFunc k) := by
    simp only [B, n, aLift, bLift, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow]
    linear_combination ((b : algClosureRatFunc k) ^ Q) * hPhiMul - (φ b) * hab'
  have hBMemO : (B : algClosureRatFunc k) ∈ O :=
    (hO _).2 ⟨B, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h),
    by simp⟩
  have hv1 : O.valuation (B : algClosureRatFunc k) = 1 := by
    have h1 := (O.valuation_le_one_iff _).2 hBMemO
    have h2 : ¬ O.valuation (B : algClosureRatFunc k) < 1 := fun h => hB ((hN B).1
      ((O.mem_nonunits_iff).2 h))
    exact le_antisymm h1 (not_lt.1 h2)
  have hValNLtOne : O.valuation (n : algClosureRatFunc k) < 1 := (O.mem_nonunits_iff).1 ((hN n).2 hn)
  rw [O.mem_nonunits_iff]
  rw [← hDiffMulBEq, map_mul, hv1, mul_one] at hValNLtOne
  exact hValNLtOne

end FieldExtensions5

section ValuationRings

variable {k : Type} [Field k]

theorem exists_frobenius_lift_fixing_set [Fintype k] (hconj : GaloisActsTransitivelyOnLifts) (s : Set (algClosureRatFunc k))
    (E : IntermediateField (RatFunc k) (algClosureRatFunc k)) [FiniteDimensional (RatFunc k) E]
    (hSubset73 : insert (rationalVariable k) s ⊆ E) (P : Ideal (integralClosureOver (rationalVariable k))) [P.IsMaximal]
    (f : Polynomial k) (hfNe32 : f ≠ 0) (A : ℕ) (hfA : f.natDegree ≤ A)
    (hfP : Polynomial.aeval (⟨rationalVariable k, parameter_mem_integral_closure⟩ : integralClosureOver (rationalVariable k)) f ∈ P) :
    ∃ φ : algClosureRatFunc k ≃ₐ[k] algClosureRatFunc k, (∀ x ∈ insert (rationalVariable k) s, φ x = x) ∧
      ∃ hS : ∀ x ∈ integralClosureOver (rationalVariable k), φ x ∈ integralClosureOver (rationalVariable k),
        ∀ x : integralClosureOver (rationalVariable k), (⟨φ x, hS x x.2⟩ : integralClosureOver (rationalVariable k)) -
          x ^ (Fintype.card k ^ (A * Module.finrank (RatFunc k) E).factorial) ∈ P := by
  classical
  obtain ⟨p, hchar⟩ := CharP.exists k
  have hp : p.Prime := CharP.char_is_prime k p
  have : ExpChar k p := ExpChar.prime hp
  let D := Module.finrank (RatFunc k) E
  let Q := Fintype.card k ^ (A * D).factorial
  let L := perfectClosure E (algClosureRatFunc k)
  have : ExpChar E p := expChar_of_injective_ringHom (algebraMap k E).injective p
  have : Algebra.IsAlgebraic E (algClosureRatFunc k) := Algebra.IsAlgebraic.tower_top (K := RatFunc k) E
  have : Algebra.IsAlgebraic L (algClosureRatFunc k) := Algebra.IsAlgebraic.tower_top (K := E) L
  have : IsAlgClosure L (algClosureRatFunc k) := ⟨inferInstance, inferInstance⟩
  have : IsGalois L (algClosureRatFunc k) := ⟨⟩
  let S := integralClosureOver (rationalVariable k)
  let _ : Field (S ⧸ P) := Ideal.Quotient.field P
  have : ExpChar (S ⧸ P) p := expChar_of_injective_ringHom (algebraMap k (S ⧸ P)).injective p
  have hfix : ∀ z ∈ E, ∀ σ : algClosureRatFunc k ≃ₐ[L] algClosureRatFunc k, σ z = z := by
    intro z hz σ
    have hzMemL : z ∈ L := by
      simpa using IntermediateField.algebraMap_mem L (⟨z, hz⟩ : E)
    exact σ.commutes (⟨z, hzMemL⟩ : L)
  have hConstantsMemE : ∀ c : k, algebraMap k (algClosureRatFunc k) c ∈ E := fun c => by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) (algClosureRatFunc k)]
    exact E.algebraMap_mem _
  have hCoordMemE : rationalVariable k ∈ E := hSubset73 (Set.mem_insert _ _)
  have hstab : ∀ σ : algClosureRatFunc k ≃ₐ[L] algClosureRatFunc k, ∀ x ∈ S.toSubring, σ x ∈ S.toSubring :=
    fun σ x hx => map_mem_closure_of_fix_parameter (σ : algClosureRatFunc k →+* algClosureRatFunc k)
      (fun c => hfix _ (hConstantsMemE c) σ) (hfix _ hCoordMemE σ) x hx
  let j : S.toSubring →+* S := S.toSubring.subtype.codRestrict S (fun x => x.2)
  let fr : S →+* S := (FiniteField.frobeniusAlgHom k S).toRingHom ^ (A * D).factorial
  have hfr : ∀ x : S, fr x = x ^ Q := frobenius_iterate_apply _
  let e : S.toSubring →+* S ⧸ P := (Ideal.Quotient.mk P).comp j
  let e' : S.toSubring →+* S ⧸ P := (Ideal.Quotient.mk P).comp (fr.comp j)
  have hScalarImageAux : ∀ (x : S.toSubring) (c : L), (x : algClosureRatFunc k) = algebraMap L (algClosureRatFunc k) c →
      e x = e' x := by
    intro x c hxc
    obtain ⟨n, w, hw⟩ := (mem_perfectClosure_iff_pow_mem p).1 c.2
    let y : S := (j x) ^ (p ^ n)
    have hyMem53 : (y : algClosureRatFunc k) ∈ E := by
      have hy : (y : algClosureRatFunc k) = (c : algClosureRatFunc k) ^ p ^ n := by
        rw [Subalgebra.coe_pow]
        exact congrArg (fun z => z ^ p ^ n) hxc
      rw [hy, ← hw]
      exact w.2
    have hyi := isIntegral_polynomial_of_mem_closure y.2
    have hres := frobenius_sub_mem_maximal_ideal P f hfNe32 A D hfA hfP y hyi
      (minpoly_natDegree_le_finrank E hyMem53 hyi)
    have h1 : (Ideal.Quotient.mk P (j x) ^ Q) ^ p ^ n = (Ideal.Quotient.mk P (j x)) ^ p ^ n := by
      rw [pow_right_comm, ← map_pow, ← map_pow]
      exact Ideal.Quotient.eq.2 hres
    have h2 : Ideal.Quotient.mk P (j x) ^ Q = Ideal.Quotient.mk P (j x) :=
      iterateFrobenius_inj (S ⧸ P) p n
        (by rw [iterateFrobenius_def, iterateFrobenius_def]; exact h1)
    simp only [e, e', RingHom.coe_comp, comp_apply, hfr, map_pow]
    exact h2.symm
  obtain ⟨σ, hσ⟩ := hconj L (algClosureRatFunc k) (S ⧸ P) S.toSubring hstab e e' hScalarImageAux
  refine ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun c => hfix _ (hConstantsMemE c) σ), ?_,
    fun x hx => hstab σ x hx, ?_⟩
  · intro x hx
    exact hfix x (hSubset73 hx) σ
  · intro x
    have h := hσ ⟨x.1, x.2⟩
    simp only [e, e', RingHom.coe_comp, comp_apply, hfr] at h
    rw [← Ideal.Quotient.eq]
    exact h.symm

end ValuationRings

theorem frobenius_lifts_of_conjugacy : FrobeniusPlacesReduction := by
  intro hconj hloc k _ _ s N hs
  classical
  let E := IntermediateField.adjoin (RatFunc k) (insert (rationalVariable k) s)
  have : Finite (insert (rationalVariable k) s : Set (algClosureRatFunc k)) := (hs.insert _).to_subtype
  have : FiniteDimensional (RatFunc k) E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  obtain ⟨f, hfinj, hfb⟩ := exists_distinct_minpolys k N
  choose b hIntegral98 hfMinpoly using hfb
  let A := Finset.univ.sup (fun i => (f i).natDegree)
  have hfA : ∀ i, (f i).natDegree ≤ A := fun i =>
    Finset.le_sup (f := fun i => (f i).natDegree) (Finset.mem_univ i)
  have hfNe32 : ∀ i, f i ≠ 0 := fun i => by rw [hfMinpoly i]; exact minpoly.ne_zero (hIntegral98 i)
  have hDegPos : ∀ i, 0 < (f i).natDegree := fun i => by
    rw [hfMinpoly i]; exact minpoly.natDegree_pos (hIntegral98 i)
  choose P hPMaximal hfP using fun i => exists_maximal_ideal_containing_aeval (hDegPos i)
  have hL := fun i => hloc k (rationalVariable k) (P i) (Or.inl rfl) (hPMaximal i)
  choose c hc using fun i => (hL i).1 ⟨rationalVariable k, parameter_mem_integral_closure⟩
  choose O hO hN using fun i => (hL i).2
  have hSubset73 : insert (rationalVariable k) s ⊆ E := IntermediateField.subset_adjoin _ _
  have hfr := fun i => @exists_frobenius_lift_fixing_set k _ _ hconj s E _ hSubset73 (P i) (hPMaximal i) (f i)
    (hfNe32 i) A (hfA i) (hfP i)
  choose φ hPhiSpec30 hPhi4 hφ using hfr
  have hAevalZero : ∀ i, Polynomial.aeval (c i : algClosureRatFunc k) (f i) = 0 := by
    intro i
    let paramElt : integralClosureOver (rationalVariable k) := ⟨rationalVariable k, parameter_mem_integral_closure⟩
    have hAevalMem : Polynomial.aeval (c i) (f i) ∈ P i := by
      obtain ⟨r, hr⟩ := Polynomial.sub_dvd_eval_sub (c i) paramElt
        ((f i).map (algebraMap k (integralClosureOver (rationalVariable k))))
      rw [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap] at hr
      have hsplit : Polynomial.aeval (c i) (f i) =
          (Polynomial.aeval (c i) (f i) - Polynomial.aeval paramElt (f i)) +
            Polynomial.aeval paramElt (f i) := by
        ring
      rw [hsplit, hr]
      refine (P i).add_mem ((P i).mul_mem_right r ?_) (hfP i)
      have := (P i).neg_mem (hc i).2
      rwa [neg_sub] at this
    have halg : IsAlgebraic k ((Polynomial.aeval (c i) (f i) : integralClosureOver (rationalVariable k)) : algClosureRatFunc k) := by
      rw [coe_aeval_integral_closure]
      exact ((mem_integralClosure_iff _ _).1 (adjoin_le_integralClosure (hc i).1.isIntegral
        (Polynomial.aeval_mem_adjoin_singleton k _))).isAlgebraic
    have h0 := algebraic_mem_proper_ideal_eq_zero (hPMaximal i).ne_top halg hAevalMem
    have := congrArg Subtype.val h0
    rwa [coe_aeval_integral_closure] at this
  have hfEqMinpoly : ∀ i, f i = minpoly k (c i : algClosureRatFunc k) := fun i =>
    minpoly.eq_of_irreducible_of_monic (by rw [hfMinpoly i]; exact minpoly.irreducible (hIntegral98 i))
      (hAevalZero i) (by rw [hfMinpoly i]; exact minpoly.monic (hIntegral98 i))
  refine ⟨(A * Module.finrank (RatFunc k) E).factorial, fun i => (c i : algClosureRatFunc k), O, φ,
    Nat.factorial_pos _, ?_, fun i => ⟨(hc i).1, ?_, ?_, hPhiSpec30 i, ?_⟩⟩
  · intro i j hij
    apply hfinj
    rw [hfEqMinpoly i, hfEqMinpoly j]
    simp only at hij
    rw [hij]
  · intro y hy
    exact (hO i y).2 ⟨⟨y, hy⟩, 1, fun h => (hPMaximal i).ne_top ((Ideal.eq_top_iff_one _).2 h),
      by simp⟩
  · exact (hN i (⟨rationalVariable k, parameter_mem_integral_closure⟩ - c i)).2 (hc i).2
  · exact local_power_map_of_congruence (P i) (O i) (hO i) (hN i) (φ i : algClosureRatFunc k →+* algClosureRatFunc k) _
      (hPhi4 i) (hφ i)

end ArithmeticCore.AbelianHeights2.Semiabelian2
