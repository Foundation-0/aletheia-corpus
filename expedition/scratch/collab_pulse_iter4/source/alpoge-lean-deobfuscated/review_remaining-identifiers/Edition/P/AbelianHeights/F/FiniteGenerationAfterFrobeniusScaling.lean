/- Reading edition
Combines denominator clearing and finite generation in separable extensions to express
scaled Frobenius powers of fixed elements using finitely many invariant integral
generators.
-/

import P.AbelianHeights.F.FunctionFieldGaloisCharacters

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Semiabelian2

open Function

theorem isIntegral_of_monic_integral_coeffs {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] {x : Ω}
    (q : Polynomial Ω) (hq : q.Monic) (hx : q.eval x = 0)
    (hc : ∀ n, IsIntegral R (q.coeff n)) : IsIntegral R x := by
  have hl : q ∈ Polynomial.lifts (algebraMap (integralClosure R Ω) Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨r, hr, -, hrm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have h : IsIntegral (integralClosure R Ω) x :=
    ⟨r, hrm, by rw [← Polynomial.eval_map, hr]; exact hx⟩
  exact isIntegral_trans x h

theorem isIntegral_of_mem_adjoin {k : Type} [Field k] {u x : algClosureRatFunc k}
    (hx : x ∈ Algebra.adjoin k {u}) : IsIntegral (Algebra.adjoin k {u}) x :=
  isIntegral_algebraMap (R := Algebra.adjoin k {u}) (x := ⟨x, hx⟩)

theorem exists_pow_mul_mem_adjoin_of_inv {k : Type} [Field k] {u : algClosureRatFunc k} (hu : u ≠ 0) {b : algClosureRatFunc k}
    (hb : b ∈ Algebra.adjoin k {u⁻¹}) : ∃ j : ℕ, u ^ j * b ∈ Algebra.adjoin k {u} := by
  have hu' : u ∈ Algebra.adjoin k {u} := Algebra.self_mem_adjoin_singleton k u
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hu]; exact one_mem _⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    refine ⟨i + j, ?_⟩
    have e : u ^ (i + j) * (x + y) = u ^ j * (u ^ i * x) + u ^ i * (u ^ j * y) := by ring
    rw [e]
    exact add_mem (mul_mem (pow_mem hu' _) hi) (mul_mem (pow_mem hu' _) hj)
  | mul x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    refine ⟨i + j, ?_⟩
    have e : u ^ (i + j) * (x * y) = (u ^ i * x) * (u ^ j * y) := by ring
    rw [e]
    exact mul_mem hi hj

theorem pow_mul_mem_adjoin_of_le {k : Type} [Field k] {u b : algClosureRatFunc k} {i j : ℕ} (hij : i ≤ j)
    (h : u ^ i * b ∈ Algebra.adjoin k {u}) : u ^ j * b ∈ Algebra.adjoin k {u} := by
  have e : u ^ j * b = u ^ (j - i) * (u ^ i * b) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
  rw [e]
  exact mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton k u) _) h

theorem exists_pow_mul_mem_closure_of_inv {k : Type} [Field k] {u : algClosureRatFunc k} (hu : u ≠ 0) {z : algClosureRatFunc k}
    (hz : z ∈ integralClosureOver u⁻¹) : ∃ j : ℕ, u ^ j * z ∈ integralClosureOver u := by
  obtain ⟨P, hMonic94, hPz⟩ := hz
  set Q := P.map (algebraMap (Algebra.adjoin k {u⁻¹}) (algClosureRatFunc k)) with hQ
  have hQMonic : Q.Monic := hMonic94.map _
  have hQz : Q.eval z = 0 := by rw [hQ, Polynomial.eval_map]; exact hPz
  have hc : ∀ n, ∃ j : ℕ, u ^ j * Q.coeff n ∈ Algebra.adjoin k {u} := by
    intro n
    rw [hQ, Polynomial.coeff_map]
    exact exists_pow_mul_mem_adjoin_of_inv hu (P.coeff n).2
  choose powIndex hPowMem25 using hc
  refine ⟨(Finset.range (Q.natDegree + 1)).sup powIndex, ?_⟩
  set J := (Finset.range (Q.natDegree + 1)).sup powIndex
  have hu' : u ∈ Algebra.adjoin k {u} := Algebra.self_mem_adjoin_singleton k u
  refine isIntegral_of_monic_integral_coeffs (Q.scaleRoots (u ^ J)) ((Polynomial.monic_scaleRoots_iff _).2 hQMonic)
    (by rw [Polynomial.scaleRoots_eval_mul, hQz, mul_zero]) ?_
  intro n
  rw [Polynomial.coeff_scaleRoots]
  by_cases hn : n < Q.natDegree
  · have hle : powIndex n ≤ J := Finset.le_sup (Finset.mem_range.2 (by omega))
    have h1 := pow_mul_mem_adjoin_of_le hle (hPowMem25 n)
    obtain ⟨m, hm⟩ : ∃ m, Q.natDegree - n = m + 1 := ⟨Q.natDegree - n - 1, by omega⟩
    have e : Q.coeff n * (u ^ J) ^ (Q.natDegree - n) = (u ^ J * Q.coeff n) * (u ^ J) ^ m := by
      rw [hm, pow_succ]; ring
    rw [e]
    exact (isIntegral_of_mem_adjoin h1).mul (isIntegral_of_mem_adjoin (pow_mem (pow_mem hu' _) _))
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero, mul_one]
    rcases Nat.eq_or_lt_of_le (not_lt.1 hn) with h | h
    · rw [← h, hQMonic.coeff_natDegree]; exact isIntegral_one
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; exact isIntegral_zero

theorem exists_pow_mem_inf_separableClosure {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic F Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (E : IntermediateField F Ω)
    (c : Ω) (hc : ∀ σ : Ω ≃ₐ[E] Ω, σ c = c) :
    ∃ i : ℕ, c ^ p ^ i ∈ E ⊓ separableClosure F Ω := by
  classical
  have hAlgE : Algebra.IsAlgebraic E Ω :=
    Algebra.IsAlgebraic.extendScalars (R := F) (algebraMap F E).injective
  have : IsAlgClosure E Ω := ⟨inferInstance, hAlgE⟩
  have hcAlg : IsAlgebraic E c := Algebra.IsAlgebraic.isAlgebraic c
  have hsep : (minpoly E c).natSepDegree = 1 := by
    rw [Polynomial.natSepDegree_eq_of_isAlgClosed Ω, Finset.card_eq_one]
    refine ⟨c, ?_⟩
    ext x
    rw [Multiset.mem_toFinset, Finset.mem_singleton, Polynomial.mem_aroots]
    constructor
    · rintro ⟨-, hx⟩
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hcAlg hx
      rw [← hσ]
      exact hc σ
    · intro hx
      rw [hx]
      exact ⟨minpoly.ne_zero hcAlg.isIntegral, minpoly.aeval E c⟩
  have hpc : c ∈ perfectClosure E Ω := mem_perfectClosure_iff_natSepDegree_eq_one.2 hsep
  have : CharP E p := (algebraMap E Ω).charP (algebraMap E Ω).injective p
  have : ExpChar E p := ExpChar.prime Fact.out
  obtain ⟨i, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).1 hpc
  have hi : c ^ p ^ i ∈ E := by rw [← hy]; exact y.2
  have : CharP (separableClosure F Ω) p := RingHom.charP _ (algebraMap _ Ω).injective p
  have : ExpChar (separableClosure F Ω) p := ExpChar.prime Fact.out
  obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem (F := separableClosure F Ω) (E := Ω) (q := p)
    (x := c ^ p ^ i)
  refine ⟨i + n, ?_, ?_⟩
  · rw [pow_add, pow_mul]
    exact pow_mem hi _
  · rw [pow_add, pow_mul, ← hz]
    exact z.2

theorem exists_finite_integral_generators {k' Ω : Type} [Field k'] [Field Ω] [Algebra (RatFunc k') Ω]
    [Algebra (Polynomial k') Ω] [IsScalarTower (Polynomial k') (RatFunc k') Ω]
    (K : IntermediateField (RatFunc k') Ω) [FiniteDimensional (RatFunc k') K]
    [Algebra.IsSeparable (RatFunc k') K] :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → Ω), (∀ x, g x ∈ K ∧ IsIntegral (Polynomial k') (g x)) ∧
      ∀ z ∈ K, IsIntegral (Polynomial k') z →
        ∃ f : ι → Polynomial k', z = ∑ x, algebraMap (Polynomial k') Ω (f x) * g x := by
  classical
  let C := integralClosure (Polynomial k') K
  have hfin : Module.Finite (Polynomial k') C :=
    IsIntegralClosure.finite (Polynomial k') (RatFunc k') K C
  obtain ⟨G, hG⟩ := hfin.fg_top
  have : IsScalarTower (Polynomial k') K Ω := IsScalarTower.of_algebraMap_eq (fun P => by
    rw [IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') K,
      ← IsScalarTower.algebraMap_apply (RatFunc k') K Ω,
      ← IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') Ω])
  have hiff : ∀ z : K, IsIntegral (Polynomial k') (z : Ω) ↔ IsIntegral (Polynomial k') z :=
    fun z => isIntegral_algHom_iff (IsScalarTower.toAlgHom (Polynomial k') K Ω)
      (algebraMap K Ω).injective
  refine ⟨{x // x ∈ G}, Finset.fintypeCoeSort G, fun x => ((x.1 : K) : Ω),
    fun x => ⟨(x.1 : K).2, (hiff _).2 x.1.2⟩, ?_⟩
  intro z hzMem hz
  let w : C := ⟨⟨z, hzMem⟩, (hiff ⟨z, hzMem⟩).1 hz⟩
  have hw : w ∈ Submodule.span (Polynomial k') (G : Set C) := by rw [hG]; trivial
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hw
  let ρ : C →+* Ω := (algebraMap K Ω).comp (algebraMap C K)
  have hρ : ∀ P, ρ (algebraMap (Polynomial k') C P) = algebraMap (Polynomial k') Ω P := fun P => by
    simp only [ρ, RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply (Polynomial k') C K,
      ← IsScalarTower.algebraMap_apply (Polynomial k') K Ω]
  have hsum : ∑ g ∈ G, algebraMap (Polynomial k') Ω (f g) * ((g : K) : Ω) = z := by
    have := congrArg ρ hf
    rw [map_sum] at this
    simp only [Algebra.smul_def, map_mul, hρ] at this
    exact this
  refine ⟨fun x => f x.1, ?_⟩
  rw [← hsum, ← Finset.sum_coe_sort G]

theorem exists_fixed_frobenius_generators (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (s : Set (algClosureRatFunc k)) (hs : s.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → algClosureRatFunc k),
      (∀ x, g x ∈ integralClosureOver (rationalVariable k) ∧ ∀ σ ∈ fixingGroupOverT s, σ (g x) = g x) ∧
      ∀ c : algClosureRatFunc k, (∀ σ ∈ fixingGroupOverT s, σ c = c) →
        (∃ j : ℕ, rationalVariable k ^ j * c ∈ integralClosureOver (rationalVariable k)) →
        ∃ i J : ℕ, ∃ f : ι → Polynomial (algebraicClosure k (algClosureRatFunc k)),
          rationalVariable k ^ J * c ^ p ^ i = ∑ x, (f x).eval₂
            (algebraMap (algebraicClosure k (algClosureRatFunc k)) (algClosureRatFunc k)) (rationalVariable k) * g x := by
  classical
  let k' := algebraicClosure k (algClosureRatFunc k)
  have hCoeffAlgK : ∀ c : k', IsAlgebraic k (c : algClosureRatFunc k) := fun c => mem_algebraicClosure_iff.1 c.2
  have hConstMem2 : ∀ (u : algClosureRatFunc k) (c : k'), (c : algClosureRatFunc k) ∈ integralClosureOver u := fun u c =>
    ((hCoeffAlgK c).isIntegral).tower_top
  have hCoordTranscendental : Transcendental k (rationalVariable k) := by
    unfold rationalVariable
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc k) (algClosureRatFunc k)).injective]
    exact RatFunc.transcendental_X
  have hCoordNe10 : rationalVariable k ≠ 0 := hCoordTranscendental.ne_zero
  have hTrans : Transcendental k' (rationalVariable k) := fun h => hCoordTranscendental (h.restrictScalars k)
  let evalHom : Polynomial k' →+* algClosureRatFunc k :=
    Polynomial.eval₂RingHom (algebraMap k' (algClosureRatFunc k)) (rationalVariable k)
  have hNonZeroDiv : nonZeroDivisors (Polynomial k') ≤ (nonZeroDivisors (algClosureRatFunc k)).comap evalHom := by
    intro P hP
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    have hP' : P ≠ 0 := nonZeroDivisors.ne_zero hP
    intro h0
    exact hTrans ⟨P, hP', by rw [Polynomial.aeval_def]; exact h0⟩
  let φ : RatFunc k' →+* algClosureRatFunc k := RatFunc.liftRingHom evalHom hNonZeroDiv
  let ratFuncAlg : Algebra (RatFunc k') (algClosureRatFunc k) := φ.toAlgebra
  let iA : Algebra (Polynomial k') (algClosureRatFunc k) :=
    (φ.comp (algebraMap (Polynomial k') (RatFunc k'))).toAlgebra
  have : IsScalarTower (Polynomial k') (RatFunc k') (algClosureRatFunc k) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hA : ∀ P : Polynomial k', algebraMap (Polynomial k') (algClosureRatFunc k) P =
      Polynomial.eval₂ (algebraMap k' (algClosureRatFunc k)) (rationalVariable k) P := fun P =>
    RatFunc.liftRingHom_algebraMap evalHom hNonZeroDiv P
  have hAC : ∀ c : k', algebraMap (Polynomial k') (algClosureRatFunc k) (Polynomial.C c) = c := fun c => by
    rw [hA, Polynomial.eval₂_C]; rfl
  have hXMap : algebraMap (Polynomial k') (algClosureRatFunc k) Polynomial.X = rationalVariable k := by
    rw [hA, Polynomial.eval₂_X]
  let ψ : RatFunc k →+* RatFunc k' := RatFunc.liftRingHom
    ((algebraMap (Polynomial k') (RatFunc k')).comp (Polynomial.mapRingHom (algebraMap k k'))) (by
      intro P hP
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      have hP' : P ≠ 0 := nonZeroDivisors.ne_zero hP
      rw [RingHom.comp_apply, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      rw [Polynomial.coe_mapRingHom, Polynomial.map_eq_zero_iff (algebraMap k k').injective]
      exact hP')
  have hcomp : (algebraMap (RatFunc k') (algClosureRatFunc k)).comp ψ =
      (RingHom.id (algClosureRatFunc k)).comp (algebraMap (RatFunc k) (algClosureRatFunc k)) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k))
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, ψ, RatFunc.liftRingHom_algebraMap, Polynomial.coe_mapRingHom,
        Polynomial.map_C, RingHom.id_apply]
      rw [← IsScalarTower.algebraMap_apply, hAC]
      change _ = algebraMap (RatFunc k) (algClosureRatFunc k)
        (algebraMap (Polynomial k) (RatFunc k) (algebraMap k (Polynomial k) a))
      rw [← IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k),
        ← IsScalarTower.algebraMap_apply k (RatFunc k) (algClosureRatFunc k)]
      rfl
    · simp only [RingHom.comp_apply, ψ, RatFunc.liftRingHom_algebraMap, Polynomial.coe_mapRingHom,
        Polynomial.map_X, RingHom.id_apply]
      rw [← IsScalarTower.algebraMap_apply, hXMap, RatFunc.algebraMap_X]
      rfl
  have halg : Algebra.IsAlgebraic (RatFunc k') (algClosureRatFunc k) := ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc k) x).ringHom_of_comp_eq ψ (RingHom.id _)
      ψ.injective hcomp⟩
  have hFixes9 : ∀ σ ∈ fixingGroupOverT s, ∀ y ∈ insert (rationalVariable k) s ∪ {x | IsAlgebraic k x}, σ y = y :=
    fun σ hσ y hy => by
      have := (mem_fixingSubgroup_iff _).1 hσ y hy
      rwa [AlgEquiv.smul_def] at this
  let E : IntermediateField (RatFunc k') (algClosureRatFunc k) := IntermediateField.adjoin (RatFunc k') s
  have hConstMem : ∀ c : k', (c : algClosureRatFunc k) ∈ E := fun c => by
    rw [← hAC c, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (algClosureRatFunc k)]
    exact E.algebraMap_mem _
  have hCoordMem : rationalVariable k ∈ E := by
    rw [← hXMap, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (algClosureRatFunc k)]
    exact E.algebraMap_mem _
  have hsSubE : s ⊆ E := IntermediateField.subset_adjoin _ _
  have hFixRatFunc : ∀ σ ∈ fixingGroupOverT s, ∀ x : RatFunc k',
      σ (algebraMap (RatFunc k') (algClosureRatFunc k) x) = algebraMap (RatFunc k') (algClosureRatFunc k) x := by
    intro σ hσ x
    have h : ((σ : algClosureRatFunc k ≃ₐ[k] algClosureRatFunc k) : algClosureRatFunc k →+* algClosureRatFunc k).comp φ = φ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k'))
      apply Polynomial.ringHom_ext
      · intro c
        change σ (algebraMap (Polynomial k') (algClosureRatFunc k) (Polynomial.C c)) =
          algebraMap (Polynomial k') (algClosureRatFunc k) (Polynomial.C c)
        rw [hAC]
        exact hFixes9 σ hσ _ (Or.inr (hCoeffAlgK c))
      · change σ (algebraMap (Polynomial k') (algClosureRatFunc k) Polynomial.X) =
          algebraMap (Polynomial k') (algClosureRatFunc k) Polynomial.X
        rw [hXMap]
        exact hFixes9 σ hσ _ (Or.inl (Set.mem_insert _ _))
    exact RingHom.congr_fun h x
  have hFixE : ∀ σ ∈ fixingGroupOverT s, ∀ x ∈ E, σ x = x := by
    intro σ hσ x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact hFixes9 σ hσ x (Or.inl (Set.mem_insert_of_mem _ hx))
    | algebraMap x => exact hFixRatFunc σ hσ x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  let K : IntermediateField (RatFunc k') (algClosureRatFunc k) :=
    E ⊓ separableClosure (RatFunc k') (algClosureRatFunc k)
  have hKLeE : K ≤ E := inf_le_left
  have : CharP (algClosureRatFunc k) p := charP_of_injective_algebraMap (algebraMap k (algClosureRatFunc k)).injective p
  have hPowMemK : ∀ c : algClosureRatFunc k, (∀ σ ∈ fixingGroupOverT s, σ c = c) → ∃ i : ℕ, c ^ p ^ i ∈ K := by
    intro c hc
    refine exists_pow_mem_inf_separableClosure p E c (fun σ => ?_)
    let τ : algClosureRatFunc k ≃ₐ[k] algClosureRatFunc k := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun a => by
      have ha : algebraMap k (algClosureRatFunc k) a ∈ E := hConstMem (algebraMap k k' a)
      exact σ.commutes ⟨_, ha⟩)
    have hτ : τ ∈ fixingGroupOverT s := (mem_fixingSubgroup_iff _).2 (fun y hy => by
      rw [AlgEquiv.smul_def]
      have hyMemE : y ∈ E := by
        rcases hy with hy | hy
        · rcases hy with rfl | hy
          · exact hCoordMem
          · exact hsSubE hy
        · exact hConstMem ⟨y, mem_algebraicClosure_iff.2 hy⟩
      exact σ.commutes ⟨y, hyMemE⟩)
    exact hc τ hτ
  have : Finite s := hs.to_subtype
  have : FiniteDimensional (RatFunc k') E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have : FiniteDimensional (RatFunc k') K := FiniteDimensional.of_injective
    (IntermediateField.inclusion hKLeE).toLinearMap (IntermediateField.inclusion hKLeE).injective
  have : Algebra.IsSeparable (RatFunc k') K :=
    ⟨fun x => IsSeparable.of_algHom _ K.val (x.2.2 : IsSeparable _ _)⟩
  have hCoordMem11 : rationalVariable k ∈ integralClosureOver (rationalVariable k) :=
    isIntegral_of_mem_adjoin (Algebra.self_mem_adjoin_singleton k (rationalVariable k))
  have hCoordMemK : rationalVariable k ∈ K := by
    rw [← hXMap, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (algClosureRatFunc k)]
    exact K.algebraMap_mem _
  have hIntegralMem : ∀ y : algClosureRatFunc k, IsIntegral (Polynomial k') y → y ∈ integralClosureOver (rationalVariable k) := by
    rintro y ⟨P, hMonic94, hRoot41⟩
    refine isIntegral_of_monic_integral_coeffs (P.map (algebraMap (Polynomial k') (algClosureRatFunc k))) (hMonic94.map _)
      (by rw [Polynomial.eval_map]; exact hRoot41) ?_
    intro n
    show _ ∈ integralClosureOver (rationalVariable k)
    rw [Polynomial.coeff_map, hA, Polynomial.eval₂_eq_sum_range]
    exact sum_mem (fun m _ => mul_mem (hConstMem2 _ _) (pow_mem hCoordMem11 _))
  have hMemIntegral : ∀ y ∈ integralClosureOver (rationalVariable k), IsIntegral (Polynomial k') y := by
    rintro y ⟨P, hMonic94, hRoot41⟩
    refine isIntegral_of_monic_integral_coeffs (P.map (algebraMap (Algebra.adjoin k {rationalVariable k}) (algClosureRatFunc k)))
      (hMonic94.map _) (by rw [Polynomial.eval_map]; exact hRoot41) ?_
    intro n
    rw [Polynomial.coeff_map]
    have h2 : ∀ z ∈ Algebra.adjoin k {rationalVariable k}, IsIntegral (Polynomial k') z := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        rw [hx, ← hXMap]
        exact isIntegral_algebraMap
      | algebraMap r =>
        have e : algebraMap k (algClosureRatFunc k) r =
            algebraMap (Polynomial k') (algClosureRatFunc k) (Polynomial.C (algebraMap k k' r)) := by
          rw [hAC]; rfl
        rw [e]
        exact isIntegral_algebraMap
      | add x y _ _ hx hy => exact hx.add hy
      | mul x y _ _ hx hy => exact hx.mul hy
    exact h2 _ (P.coeff n).2
  obtain ⟨ι, hι, g, hg, hSpanGenerators⟩ := exists_finite_integral_generators K
  refine ⟨ι, hι, g, fun x => ⟨hIntegralMem _ (hg x).2, fun σ hσ => hFixE σ hσ _ (hKLeE (hg x).1)⟩, ?_⟩
  rintro c hc ⟨j, hj⟩
  obtain ⟨i, hcPowMem⟩ := hPowMemK c hc
  have hint : rationalVariable k ^ (j * p ^ i) * c ^ p ^ i ∈ integralClosureOver (rationalVariable k) := by
    rw [pow_mul, ← mul_pow]
    exact pow_mem hj _
  obtain ⟨f, hf⟩ := hSpanGenerators _ (mul_mem (pow_mem hCoordMemK _) hcPowMem) (hMemIntegral _ hint)
  refine ⟨i, j * p ^ i, f, ?_⟩
  rw [hf]
  exact Finset.sum_congr rfl (fun x _ => by rw [hA])

theorem fixed_elements_finite_generation : ArtinSchreierDifferenceReduction := by
  intro k _ p _ _ s hs
  classical
  obtain ⟨ι, _, g, hg, hgSpec⟩ := exists_fixed_frobenius_generators k p s hs
  let k' := algebraicClosure k (algClosureRatFunc k)
  have hCoeffAlgK : ∀ c : k', IsAlgebraic k (c : algClosureRatFunc k) := fun c => mem_algebraicClosure_iff.1 c.2
  have hConstMem2 : ∀ (u : algClosureRatFunc k) (c : k'), (c : algClosureRatFunc k) ∈ integralClosureOver u := fun u c =>
    ((hCoeffAlgK c).isIntegral).tower_top
  have hCoordNe10 : rationalVariable k ≠ 0 := by
    unfold rationalVariable
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (RatFunc k) (algClosureRatFunc k)).injective]
    exact RatFunc.X_ne_zero
  have hFixes9 : ∀ σ ∈ fixingGroupOverT s, ∀ y ∈ insert (rationalVariable k) s ∪ {x | IsAlgebraic k x}, σ y = y :=
    fun σ hσ y hy => by
      have := (mem_fixingSubgroup_iff _).1 hσ y hy
      rwa [AlgEquiv.smul_def] at this
  have hCoordMem11 : rationalVariable k ∈ integralClosureOver (rationalVariable k) :=
    isIntegral_of_mem_adjoin (Algebra.self_mem_adjoin_singleton k (rationalVariable k))
  have hCoordInvMem : (rationalVariable k)⁻¹ ∈ integralClosureOver (rationalVariable k)⁻¹ :=
    isIntegral_of_mem_adjoin (Algebra.self_mem_adjoin_singleton k (rationalVariable k)⁻¹)
  have hExistsPow : ∀ x, ∃ N : ℕ, (rationalVariable k)⁻¹ ^ N * g x ∈ integralClosureOver (rationalVariable k)⁻¹ := fun x =>
    exists_pow_mul_mem_closure_of_inv (inv_ne_zero hCoordNe10) (by rw [inv_inv]; exact (hg x).1)
  choose Nf hEqvScaled using hExistsPow
  let N := Finset.univ.sup Nf
  let v : Finset (algClosureRatFunc k) :=
    (Finset.univ ×ˢ Finset.range N).image (fun xl => (rationalVariable k)⁻¹ ^ xl.2 * g xl.1)
  refine ⟨v, ?_⟩
  let decompSubmod : Submodule k' (algClosureRatFunc k) :=
    { carrier := {z | ∃ a ∈ integralClosureOver (rationalVariable k), ∃ a' ∈ integralClosureOver (rationalVariable k)⁻¹,
        (∀ σ ∈ fixingGroupOverT s, σ a = a) ∧ z - a - a' ∈ Submodule.span k' (v : Set (algClosureRatFunc k))}
      add_mem' := by
        rintro x1 x2 ⟨a1, ha1Mem, a1Prime, ha1PrimeMem, hFix1, h1⟩ ⟨a2, ha2Mem, a2', ha2PrimeMem, hFix2, h2⟩
        refine ⟨a1 + a2, add_mem ha1Mem ha2Mem, a1Prime + a2', add_mem ha1PrimeMem ha2PrimeMem,
          fun σ hσ => by rw [map_add, hFix1 σ hσ, hFix2 σ hσ], ?_⟩
        have e : x1 + x2 - (a1 + a2) - (a1Prime + a2') = (x1 - a1 - a1Prime) + (x2 - a2 - a2') := by ring
        rw [e]
        exact add_mem h1 h2
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, fun σ _ => map_zero σ, by simp⟩
      smul_mem' := by
        rintro c z ⟨a, ha, a', ha', hE, h⟩
        refine ⟨c • a, ?_, c • a', ?_, fun σ hσ => ?_, ?_⟩
        · rw [Algebra.smul_def]; exact mul_mem (hConstMem2 _ c) ha
        · rw [Algebra.smul_def]; exact mul_mem (hConstMem2 _ c) ha'
        · have h1 : σ (algebraMap k' (algClosureRatFunc k) c) = algebraMap k' (algClosureRatFunc k) c :=
            hFixes9 σ hσ _ (Or.inr (hCoeffAlgK c))
          rw [Algebra.smul_def, map_mul, h1, hE σ hσ]
        · rw [← smul_sub, ← smul_sub]; exact Submodule.smul_mem _ c h }
  have hMemGrowth : ∀ z, z ∈ decompSubmod ↔ ∃ a ∈ integralClosureOver (rationalVariable k), ∃ a' ∈ integralClosureOver (rationalVariable k)⁻¹,
      (∀ σ ∈ fixingGroupOverT s, σ a = a) ∧ z - a - a' ∈ Submodule.span k' (v : Set (algClosureRatFunc k)) :=
    fun z => Iff.rfl
  have hmono : ∀ x, ∀ e : ℤ, (rationalVariable k) ^ e * g x ∈ decompSubmod := by
    intro x e
    have hNfLe : Nf x ≤ N := Finset.le_sup (Finset.mem_univ x)
    rcases le_or_gt 0 e with he | he
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le he
      rw [zpow_natCast]
      refine (hMemGrowth _).2 ⟨rationalVariable k ^ m * g x, mul_mem (pow_mem hCoordMem11 _) (hg x).1, 0, zero_mem _,
        fun σ hσ => ?_, by simp⟩
      rw [map_mul, map_pow, hFixes9 σ hσ _ (Or.inl (Set.mem_insert _ _)), (hg x).2 σ hσ]
    · obtain ⟨l, hl⟩ := Int.exists_eq_neg_ofNat (le_of_lt he)
      have e1 : rationalVariable k ^ e * g x = (rationalVariable k)⁻¹ ^ l * g x := by
        rw [hl, zpow_neg, zpow_natCast, inv_pow]
      rw [e1]
      rcases lt_or_ge l N with hlN | hlN
      · refine (hMemGrowth _).2 ⟨0, zero_mem _, 0, zero_mem _, fun σ _ => map_zero σ, ?_⟩
        rw [sub_zero, sub_zero]
        apply Submodule.subset_span
        exact Finset.mem_coe.2 (Finset.mem_image.2
          ⟨(x, l), Finset.mem_product.2 ⟨Finset.mem_univ x, Finset.mem_range.2 hlN⟩, rfl⟩)
      · refine (hMemGrowth _).2 ⟨0, zero_mem _, (rationalVariable k)⁻¹ ^ l * g x, ?_, fun σ _ => map_zero σ,
          by simp⟩
        have e2 : (rationalVariable k)⁻¹ ^ l * g x = (rationalVariable k)⁻¹ ^ (l - Nf x) * ((rationalVariable k)⁻¹ ^ Nf x * g x) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_trans hNfLe hlN)]
        rw [e2]
        exact mul_mem (pow_mem hCoordInvMem _) (hEqvScaled x)
  have hScaledMem : ∀ x, ∀ J : ℕ, ∀ P : Polynomial k',
      ((rationalVariable k) ^ J)⁻¹ * P.eval₂ (algebraMap k' (algClosureRatFunc k)) (rationalVariable k) * g x ∈ decompSubmod := by
    intro x J P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [Polynomial.eval₂_add, mul_add, add_mul]; exact add_mem hP hQ
    | monomial n c =>
      have e : ((rationalVariable k) ^ J)⁻¹ * (Polynomial.monomial n c).eval₂ (algebraMap k' (algClosureRatFunc k))
          (rationalVariable k) * g x = c • ((rationalVariable k) ^ ((n : ℤ) - J) * g x) := by
        rw [Polynomial.eval₂_monomial, zpow_sub₀ hCoordNe10, zpow_natCast, zpow_natCast,
          Algebra.smul_def, div_eq_mul_inv]
        ring
      rw [e]
      exact decompSubmod.smul_mem c (hmono x _)
  intro y hy y' hy' hfix
  obtain ⟨j, hj⟩ := exists_pow_mul_mem_closure_of_inv hCoordNe10 hy'
  have hj' : rationalVariable k ^ j * (y - y') ∈ integralClosureOver (rationalVariable k) := by
    rw [mul_sub]
    exact sub_mem (mul_mem (pow_mem hCoordMem11 _) hy) hj
  obtain ⟨i, J, f, hsum⟩ := hgSpec (y - y') hfix ⟨j, hj'⟩
  have hPowMem15 : (y - y') ^ p ^ i ∈ decompSubmod := by
    have e : (y - y') ^ p ^ i = ((rationalVariable k) ^ J)⁻¹ * (rationalVariable k ^ J * (y - y') ^ p ^ i) := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hCoordNe10), one_mul]
    rw [e, hsum, Finset.mul_sum]
    exact sum_mem (fun x _ => by rw [← mul_assoc]; exact hScaledMem x J (f x))
  obtain ⟨a, ha, a', ha', hFixA, hCompat87⟩ := (hMemGrowth _).1 hPowMem15
  exact ⟨i, a, ha, a', ha', hFixA, hCompat87⟩

end ArithmeticCore.AbelianHeights2.Semiabelian2
