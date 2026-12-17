/- Reading edition
Proves elementary nonunit properties of valuation subrings and integrality criteria, then
conjugates valuation rings through finite normal subextensions of Q̄ to establish the
valuation extension statement.
-/

import P.SurfaceInequalities.S.SchemeLogChartInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct


namespace valuation_extension_proof

theorem mem_nonunits_iff_zero_or_inv {E : Type*} [Field E] (O : ValuationSubring E) (x : E) :
    x ∈ O.nonunits ↔ x = 0 ∨ x⁻¹ ∉ O := by
  have := O.inv_mem_nonunits_iff (x := x⁻¹)
  rwa [inv_inv, inv_eq_zero] at this

theorem inv_mem_of_not_mem_nonunits {E : Type*} [Field E] (O : ValuationSubring E) {x : E}
    (hx : x ∉ O.nonunits) : x⁻¹ ∈ O := by
  rw [mem_nonunits_iff_zero_or_inv] at hx
  simp only [not_or, not_not] at hx
  exact hx.2

theorem mem_valuation_subring_of_is_integral11 {A E : Type*} [CommRing A] [Field E] [Algebra A E] (O : ValuationSubring E)
    (hA : ∀ a : A, algebraMap A E a ∈ O) {z : E} (hz : IsIntegral A z) : z ∈ O := by
  let f : A →+* O := (algebraMap A E).codRestrict O.toSubring hA
  have hf : (algebraMap O E).comp f = algebraMap A E := by ext; rfl
  obtain ⟨p, hp, hpz⟩ := hz
  have : IsIntegral O z := ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map, hf]; exact hpz⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  exact y.2

theorem isIntegral_of_mem_pow_spans {R S : Type*} [CommRing R] [Field S] [Algebra R S] {x y : S}
    (hx : x ≠ 0) (M M' : ℕ) (hM' : 0 < M')
    (hp : y ∈ Submodule.span R ((x ^ ·) '' (Finset.range M : Set ℕ)))
    (hq : y ∈ Submodule.span R ((x⁻¹ ^ ·) '' (Finset.range M' : Set ℕ))) : IsIntegral R y := by
  set N : Submodule R S := Submodule.span R ((x ^ ·) '' (Finset.range (M + M') : Set ℕ))
  have key : ∀ j < M + M', y * x ^ j ∈ N := by
    intro j hj
    by_cases hjLt13 : j < M'
    · refine Submodule.span_induction (p := fun z _ => z * x ^ j ∈ N) ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨i, hi, rfl⟩
        simp only [Finset.coe_range, Set.mem_Iio] at hi
        rw [← pow_add]
        exact Submodule.subset_span ⟨i + j, by simp; omega, rfl⟩
      · simp
      · intro a b _ _ ha hb; rw [add_mul]; exact N.add_mem ha hb
      · intro r a _ ha; rw [smul_mul_assoc]; exact N.smul_mem r ha
    · refine Submodule.span_induction (p := fun z _ => z * x ^ j ∈ N) ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨i, hi, rfl⟩
        simp only [Finset.coe_range, Set.mem_Iio] at hi
        have : x⁻¹ ^ i * x ^ j = x ^ (j - i) := by
          rw [pow_sub₀ _ hx (by omega), inv_pow, mul_comm]
        rw [this]
        exact Submodule.subset_span ⟨j - i, by simp; omega, rfl⟩
      · simp
      · intro a b _ _ ha hb; rw [add_mul]; exact N.add_mem ha hb
      · intro r a _ ha; rw [smul_mul_assoc]; exact N.smul_mem r ha
  have hN : ∀ n ∈ N, y • n ∈ N := by
    intro n hn
    refine Submodule.span_induction (p := fun z _ => y • z ∈ N) ?_ ?_ ?_ ?_ hn
    · rintro _ ⟨j, hj, rfl⟩
      simp only [Finset.coe_range, Set.mem_Iio] at hj
      rw [smul_eq_mul]; exact key j hj
    · simp
    · intro a b _ _ ha hb; rw [smul_add]; exact N.add_mem ha hb
    · intro r a _ ha; rw [smul_comm]; exact N.smul_mem r ha
  refine isIntegral_of_smul_mem_submodule N ?_ ?_ y hN
  · intro h
    have h1 : (1 : S) ∈ N := Submodule.subset_span ⟨0, by simp; omega, by simp⟩
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · exact Submodule.fg_span ((Finset.range _).finite_toSet.image _)

theorem sum_smul_mem_span {F E : Type*} [Field F] [Field E] [Algebra F E] (A : ValuationSubring F)
    [Algebra A E] [IsScalarTower A F E] (s : Finset ℕ) (a : ℕ → F) (g : ℕ → E) (S : Set E)
    (ha : ∀ i ∈ s, a i ∈ A) (hg : ∀ i ∈ s, g i ∈ S) :
    ∑ i ∈ s, a i • g i ∈ Submodule.span A S := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have : a i • g i = (⟨a i, ha i hi⟩ : A) • g i := by
    rw [← algebraMap_smul F (⟨a i, ha i hi⟩ : A) (g i)]; rfl
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (hg i hi))

theorem exists_integral_nonunit_avoiding_denominator {F E : Type*} [Field F] [Field E] [Algebra F E] (A : ValuationSubring F)
    [Algebra A E] [IsScalarTower A F E] (O : ValuationSubring E)
    (hO : ∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) {x : E} (hxMem27 : x ∈ O) (hx0 : x ≠ 0)
    (halg : IsAlgebraic F x) :
    ∃ s t : E, IsIntegral A s ∧ IsIntegral A t ∧ s ∉ O.nonunits ∧ t = s * x := by
  have hlt : ∀ c : F, A.valuation c < 1 → O.valuation (algebraMap F E c) < 1 := by
    intro c hc
    rw [← ValuationSubring.mem_nonunits_iff, mem_nonunits_iff_zero_or_inv]
    rw [← ValuationSubring.mem_nonunits_iff, mem_nonunits_iff_zero_or_inv] at hc
    rcases hc with rfl | hc
    · simp
    · right; rw [← map_inv₀, hO]; exact hc
  have hUnitPreserve : ∀ c : F, A.valuation c = 1 → O.valuation (algebraMap F E c) = 1 := by
    intro c hc
    have h1 : c ∈ A := (A.valuation_le_one_iff c).mp hc.le
    have h2 : c ∉ A.nonunits := by
      rw [ValuationSubring.mem_nonunits_iff, hc]; exact lt_irrefl 1
    rw [mem_nonunits_iff_zero_or_inv] at h2
    simp only [not_or, not_not] at h2
    apply le_antisymm ((O.valuation_le_one_iff _).mpr ((hO c).mpr h1))
    have : algebraMap F E c ∉ O.nonunits := by
      rw [mem_nonunits_iff_zero_or_inv]; simp only [not_or, not_not]
      exact ⟨by simpa using h2.1, by rw [← map_inv₀, hO]; exact h2.2⟩
    rw [ValuationSubring.mem_nonunits_iff, not_lt] at this
    exact this
  obtain ⟨f, hfNe22, hfx⟩ := halg
  set n := f.natDegree
  have hsum : ∑ i ∈ Finset.range (n + 1), f.coeff i • x ^ i = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hfx; exact hfx
  obtain ⟨k, hk, hkMax⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun i => A.valuation (f.coeff i)) ⟨n, by simp⟩
  have hCoeffNeZero : f.coeff k ≠ 0 := by
    intro h
    have := hkMax n (by simp)
    simp only [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hfNe22 (Polynomial.leadingCoeff_eq_zero.mp this)
  set d : ℕ → F := fun i => f.coeff i / f.coeff k with hd
  have hValLeOne : ∀ i ∈ Finset.range (n + 1), A.valuation (d i) ≤ 1 := by
    intro i hi
    simp only [hd, map_div₀]
    exact div_le_one_of_le₀ (hkMax i hi) zero_le
  have hdk : d k = 1 := div_self hCoeffNeZero
  have hSumZero : ∑ i ∈ Finset.range (n + 1), d i • x ^ i = 0 := by
    have : ∑ i ∈ Finset.range (n + 1), d i • x ^ i =
        (f.coeff k)⁻¹ • ∑ i ∈ Finset.range (n + 1), f.coeff i • x ^ i := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]; congr 1; simp only [hd]; ring
    rw [this, hsum, smul_zero]
  set T := (Finset.range (n + 1)).filter (fun i => A.valuation (d i) = 1)
  have hkMemT : k ∈ T := Finset.mem_filter.mpr ⟨hk, by rw [hdk, map_one]⟩
  set r := T.max' ⟨k, hkMemT⟩
  have hrMemT : r ∈ T := T.max'_mem _
  have hrn : r ≤ n := by
    have := (Finset.mem_filter.mp hrMemT).1; simp only [Finset.mem_range] at this; omega
  have hdr : A.valuation (d r) = 1 := (Finset.mem_filter.mp hrMemT).2
  have hgt : ∀ i ∈ Finset.range (n + 1), r < i → A.valuation (d i) < 1 := by
    intro i hi hri
    refine lt_of_le_of_ne (hValLeOne i hi) fun h => ?_
    have := T.le_max' i (Finset.mem_filter.mpr ⟨hi, h⟩)
    omega
  have hdMemA : ∀ i ∈ Finset.range (n + 1), d i ∈ A := fun i hi =>
    (A.valuation_le_one_iff _).mp (hValLeOne i hi)
  set u := ∑ j ∈ Finset.range (n + 1 - r), d (r + j) • x ^ j with hu
  have hsplit : ∑ i ∈ Finset.range r, d i • x ^ i + x ^ r * u = 0 := by
    rw [← hSumZero, ← Finset.sum_range_add_sum_Ico _ (by omega : r ≤ n + 1),
      Finset.sum_Ico_eq_sum_range, hu, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, pow_add]
  have hxr : x ^ r ≠ 0 := pow_ne_zero _ hx0
  have hPowInv : ∀ i ≤ r, x ^ r * x⁻¹ ^ (r - i) = x ^ i := by
    intro i hi
    have : x ^ r = x ^ i * x ^ (r - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
    rw [this, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, mul_one]
  have hu' : u = ∑ i ∈ Finset.range r, (-d i) • x⁻¹ ^ (r - i) := by
    apply mul_left_cancel₀ hxr
    have : x ^ r * u = -∑ i ∈ Finset.range r, d i • x ^ i := by linear_combination hsplit
    rw [this, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_smul_comm, hPowInv i (by simp only [Finset.mem_range] at hi; omega), neg_smul]
  have hw1 : x * u = ∑ j ∈ Finset.range (n + 1 - r), d (r + j) • x ^ (j + 1) := by
    rw [hu, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, pow_succ']
  have hxuEq : x * u = ∑ i ∈ Finset.range r, (-d i) • x⁻¹ ^ (r - 1 - i) := by
    rw [hu', Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have : r - i = (r - 1 - i) + 1 := by omega
    rw [mul_smul_comm, this, pow_succ, mul_comm x, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
  have hNegMem : ∀ i ∈ Finset.range r, -d i ∈ A := fun i hi =>
    A.neg_mem _ (hdMemA i (by simp only [Finset.mem_range] at hi ⊢; omega))
  refine ⟨u, x * u, ?_, ?_, ?_, mul_comm _ _⟩
  · refine isIntegral_of_mem_pow_spans hx0 (n + 1 - r) (r + 1) (by omega) ?_ ?_
    · exact sum_smul_mem_span A _ _ _ _ (fun j hj => hdMemA _ (by
        simp only [Finset.mem_range] at hj ⊢; omega)) (fun j hj => ⟨j, hj, rfl⟩)
    · rw [hu']
      exact sum_smul_mem_span A _ _ _ _ hNegMem (fun i hi => ⟨r - i, by
        simp only [Finset.coe_range, Set.mem_Iio]; omega, rfl⟩)
  · refine isIntegral_of_mem_pow_spans hx0 (n + 2 - r) (r + 1) (by omega) ?_ ?_
    · rw [hw1]
      exact sum_smul_mem_span A _ _ _ _ (fun j hj => hdMemA _ (by
        simp only [Finset.mem_range] at hj ⊢; omega)) (fun j hj => ⟨j + 1, by
        simp only [Finset.coe_range, Set.mem_Iio]; simp only [Finset.mem_range] at hj; omega,
        rfl⟩)
    · rw [hxuEq]
      exact sum_smul_mem_span A _ _ _ _ hNegMem (fun i hi => ⟨r - 1 - i, by
        simp only [Finset.coe_range, Set.mem_Iio]; omega, rfl⟩)
  · rw [ValuationSubring.mem_nonunits_iff, not_lt]
    have hnr : n + 1 - r = (n - r) + 1 := by omega
    have hTailLt : O.valuation (∑ j ∈ Finset.range (n - r), d (r + (j + 1)) • x ^ (j + 1)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
      simp only [Finset.mem_range] at hj
      rw [Algebra.smul_def, map_mul]
      calc O.valuation (algebraMap F E (d (r + (j + 1)))) * O.valuation (x ^ (j + 1))
          ≤ O.valuation (algebraMap F E (d (r + (j + 1)))) :=
            mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (O.pow_mem hxMem27 _))
        _ < 1 := hlt _ (hgt _ (by simp only [Finset.mem_range]; omega) (by omega))
    have hHeadEq : O.valuation (d (r + 0) • x ^ 0) = 1 := by
      rw [pow_zero, Algebra.smul_def, mul_one, add_zero]; exact hUnitPreserve _ hdr
    rw [hu, hnr, Finset.sum_range_succ',
      Valuation.map_add_eq_of_lt_right _ (hTailLt.trans_eq hHeadEq.symm), hHeadEq]

theorem transfer {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    (A : ValuationSubring F) [Algebra A E] [IsScalarTower A F E] (O O' : ValuationSubring E)
    (hO : ∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) (hOtherCompat : ∀ c : F, algebraMap F E c ∈ O' ↔ c ∈ A)
    (σ : E ≃ₐ[F] E) (hσ : ∀ b : E, IsIntegral A b → (b ∈ O'.nonunits ↔ σ b ∈ O.nonunits)) :
    ∀ y ∈ O', σ y ∈ O := by
  have hAlgMapMem : ∀ a : A, algebraMap A E a ∈ O := fun a => by
    rw [IsScalarTower.algebraMap_apply A F E, hO]; exact a.2
  intro y hy
  by_cases hy0 : y = 0
  · simp [hy0]
  obtain ⟨s, t, hs, ht, hRel, rfl⟩ := exists_integral_nonunit_avoiding_denominator A O' hOtherCompat hy hy0 (Algebra.IsAlgebraic.isAlgebraic y)
  have hs' : IsIntegral A (σ s) := hs.map (σ.toAlgHom.restrictScalars A)
  have ht' : IsIntegral A (σ (s * y)) := ht.map (σ.toAlgHom.restrictScalars A)
  have hSigmaUnit : σ s ∉ O.nonunits := (hσ s hs).not.mp hRel
  have hs0 : σ s ≠ 0 := fun h => hSigmaUnit (by rw [h, mem_nonunits_iff_zero_or_inv]; exact Or.inl rfl)
  have : σ y = σ (s * y) * (σ s)⁻¹ := by rw [map_mul]; field_simp
  rw [this]
  exact O.mul_mem _ _ (mem_valuation_subring_of_is_integral11 O hAlgMapMem ht') (inv_mem_of_not_mem_nonunits O hSigmaUnit)

theorem conj {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [IsGalois F E] (comapSubring pulledSubring : ValuationSubring E)
    (h : ∀ c : F, algebraMap F E c ∈ comapSubring ↔ algebraMap F E c ∈ pulledSubring) :
    ∃ σ : E ≃ₐ[F] E, ∀ y, y ∈ pulledSubring ↔ σ y ∈ comapSubring := by
  let A : ValuationSubring F := comapSubring.comap (algebraMap F E)
  let _ : Algebra A E := ((algebraMap F E).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : ∀ c : F, algebraMap F E c ∈ comapSubring ↔ c ∈ A := fun c => Iff.rfl
  have h2 : ∀ c : F, algebraMap F E c ∈ pulledSubring ↔ c ∈ A := fun c => (h c).symm.trans (h1 c)
  let B := integralClosure A E
  have : IsFractionRing B E := IsIntegralClosure.isFractionRing_of_finite_extension A F E B
  let G := B ≃ₐ[A] B
  have : Algebra.IsInvariant A B G := Algebra.isInvariant_of_isGalois' A F E B
  have : Finite G := Finite.of_equiv _ (galRestrict A F E B).toEquiv
  have hmem : ∀ (O : ValuationSubring E), (∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) →
      ∀ b : B, algebraMap B E b ∈ O := fun O hO b =>
    mem_valuation_subring_of_is_integral11 O (fun a => by rw [IsScalarTower.algebraMap_apply A F E, hO]; exact a.2) b.2
  let P : ∀ (O : ValuationSubring E), (∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) → Ideal B :=
    fun O hO => Ideal.comap ((algebraMap B E).codRestrict O.toSubring (hmem O hO))
      (IsLocalRing.maximalIdeal O)
  have hP : ∀ (O : ValuationSubring E) (hO : ∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) (b : B),
      b ∈ P O hO ↔ (b : E) ∈ O.nonunits := by
    intro O hO b
    simp only [P, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff,
      ValuationSubring.mem_nonunits_iff]
    rfl
  have hValUnique : ∀ O : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) →
      ∀ c : F, (algebraMap F E c ∈ O.nonunits ↔ c = 0 ∨ c⁻¹ ∉ A) := by
    intro O hO c
    rw [mem_nonunits_iff_zero_or_inv, ← map_inv₀, hO, map_eq_zero]
  have hUnderEq : (P comapSubring h1).under A = (P pulledSubring h2).under A := by
    ext a
    simp only [Ideal.under, Ideal.mem_comap, hP]
    exact (hValUnique comapSubring h1 a).trans (hValUnique pulledSubring h2 a).symm
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G (P comapSubring h1) (P pulledSubring h2) hUnderEq
  let σ : E ≃ₐ[F] E := (galRestrict A F E B).symm g⁻¹
  have hGalRestrict : galRestrict A F E B σ = g⁻¹ := (galRestrict A F E B).apply_symm_apply _
  have hσ : ∀ b : E, IsIntegral A b → (b ∈ pulledSubring.nonunits ↔ σ b ∈ comapSubring.nonunits) := by
    intro b hb
    let b' : B := ⟨b, hb⟩
    have hSmulEq : ((g⁻¹ • b' : B) : E) = σ b := by
      have := algebraMap_galRestrict_apply A σ b'
      rw [hGalRestrict] at this
      exact this
    rw [← hSmulEq, ← hP comapSubring h1, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hg]
    exact (hP pulledSubring h2 b').symm
  refine ⟨σ, fun y => ⟨transfer A comapSubring pulledSubring h1 h2 σ hσ y, fun hy => ?_⟩⟩
  have hσ' : ∀ b : E, IsIntegral A b → (b ∈ comapSubring.nonunits ↔ σ.symm b ∈ pulledSubring.nonunits) := by
    intro b hb
    have := hσ (σ.symm b) (hb.map (σ.symm.toAlgHom.restrictScalars A))
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have := transfer A pulledSubring comapSubring h2 h1 σ.symm hσ' (σ y) hy
  rwa [AlgEquiv.symm_apply_apply] at this

theorem mem_of_contains_subfield_and_constants {K : Type} [Field K] [Algebra Qbar K] (K' : Subfield K)
    (hadj : adjoin Qbar (K' : Set K) = ⊤) (S : Subfield K) (h1 : K' ≤ S)
    (h2 : ∀ a : Qbar, algebraMap Qbar K a ∈ S) (x : K) : x ∈ S := by
  have : adjoin Qbar (K' : Set K) ≤ S.toIntermediateField h2 :=
    IntermediateField.adjoin_le_iff.mpr h1
  rw [hadj] at this
  exact this IntermediateField.mem_top

theorem minpoly_splits_in_field {K : Type} [Field K] [CharZero K] [Algebra Qbar K] (a : Qbar) :
    ((minpoly ℚ a).map (algebraMap ℚ K)).Splits := by
  have h : ((minpoly ℚ a).map (algebraMap ℚ Qbar)).Splits := IsAlgClosed.splits _
  have := h.map (algebraMap Qbar K)
  rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this

theorem algebraMap_mem_rootSet {K : Type} [Field K] [CharZero K] [Algebra Qbar K] (K' : Subfield K)
    (a : Qbar) :
    algebraMap Qbar K a ∈ ((minpoly ℚ a).map (algebraMap ℚ K')).rootSet K := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  rw [Polynomial.mem_rootSet]
  refine ⟨Polynomial.map_ne_zero (minpoly.ne_zero hint), ?_⟩
  rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]

theorem is_galois_of_adjoin_eq_top (K : Type) [Field K] [CharZero K] [Algebra Qbar K] (K' : Subfield K)
    (hadj : adjoin Qbar (K' : Set K) = ⊤) : IsGalois K' K := by
  let t : Qbar → IntermediateField K' K := fun a =>
    IntermediateField.adjoin K' (((minpoly ℚ a).map (algebraMap ℚ K')).rootSet K)
  have hSplits : ∀ a : Qbar, (((minpoly ℚ a).map (algebraMap ℚ K')).map (algebraMap K' K)).Splits := by
    intro a
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact minpoly_splits_in_field a
  have hn : ∀ a, Normal K' (t a) := fun a => by
    have := IntermediateField.adjoin_rootSet_isSplittingField (hSplits a)
    exact Normal.of_isSplittingField ((minpoly ℚ a).map (algebraMap ℚ K'))
  have hN : Normal K' (⨆ a, t a : IntermediateField K' K) := IntermediateField.normal_iSup K' K t
  have htop : (⨆ a, t a : IntermediateField K' K) = ⊤ := by
    rw [eq_top_iff]; intro x _
    refine mem_of_contains_subfield_and_constants K' hadj (⨆ a, t a).toSubfield ?_ ?_ x
    · intro y hy
      exact (⨆ a, t a).algebraMap_mem ⟨y, hy⟩
    · intro a
      exact le_iSup t a (IntermediateField.subset_adjoin _ _ (algebraMap_mem_rootSet K' a))
  rw [htop] at hN
  have : Normal K' K := Normal.of_algEquiv IntermediateField.topEquiv
  have : Algebra.IsSeparable K' K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact IsGalois.mk

def IsFiniteNormal (Q : IntermediateField ℚ Qbar) : Prop := FiniteDimensional ℚ Q ∧ Normal ℚ Q

theorem exists_finite_galois_subfield_containing (a : Qbar) : ∃ Q, IsFiniteNormal Q ∧ a ∈ Q := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hs : ((minpoly ℚ a).map (algebraMap ℚ Qbar)).Splits := IsAlgClosed.splits _
  have := IntermediateField.adjoin_rootSet_isSplittingField hs
  refine ⟨IntermediateField.adjoin ℚ ((minpoly ℚ a).rootSet Qbar),
    ⟨Polynomial.IsSplittingField.finiteDimensional _ (minpoly ℚ a),
    Normal.of_isSplittingField (minpoly ℚ a)⟩, IntermediateField.subset_adjoin _ _ ?_⟩
  rw [Polynomial.mem_rootSet]
  exact ⟨minpoly.ne_zero hint, minpoly.aeval ℚ a⟩

theorem finite_galois_sup {firstField secondField : IntermediateField ℚ Qbar} (h1 : IsFiniteNormal firstField) (h2 : IsFiniteNormal secondField) :
    IsFiniteNormal (firstField ⊔ secondField) := by
  obtain ⟨_, _⟩ := h1
  obtain ⟨_, _⟩ := h2
  exact ⟨inferInstance, inferInstance⟩

def valuationSubring (v : AbsoluteValue Qbar ℝ) (hWitness : IsNonarchimedean v) : ValuationSubring Qbar where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    show v (a * b) ≤ 1
    rw [map_mul]
    calc v a * v b ≤ 1 * 1 := mul_le_mul ha hb (v.nonneg b) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by simp
  add_mem' {a b} ha hb := (hWitness a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' a := by
    by_cases h : v a ≤ 1
    · exact Or.inl h
    · right
      show v a⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

theorem mem_valuation_ring_iff_le_one (v : AbsoluteValue Qbar ℝ) (hWitness : IsNonarchimedean v) (a : Qbar) :
    a ∈ valuationSubring v hWitness ↔ v a ≤ 1 := Iff.rfl

theorem exists_aut_matching_valuation_on_subfield (K : Type) [Field K] [CharZero K] [Algebra Qbar K] (K' : Subfield K)
    [IsGalois K' K] (v : AbsoluteValue Qbar ℝ) (hWitness : IsNonarchimedean v) (valSubring8 : ValuationSubring K)
    (hV0 : ∀ a : Qbar, algebraMap Qbar K a ∈ K' → (algebraMap Qbar K a ∈ valSubring8 ↔ v a ≤ 1))
    (Q : IntermediateField ℚ Qbar) (hQ : IsFiniteNormal Q) :
    ∃ ρ : K ≃ₐ[K'] K, ∀ a ∈ Q, (v a ≤ 1 ↔ ρ (algebraMap Qbar K a) ∈ valSubring8) := by
  obtain ⟨_, _⟩ := hQ
  let qbarToK : Qbar →ₐ[ℚ] K := IsScalarTower.toAlgHom ℚ Qbar K
  let E : IntermediateField ℚ K := Q.map qbarToK
  let eqv : Q ≃ₐ[ℚ] E := Q.equivMap qbarToK
  have : FiniteDimensional ℚ E := LinearEquiv.finiteDimensional eqv.toLinearEquiv
  have : Normal ℚ E := Normal.of_algEquiv eqv
  let res : (K ≃ₐ[K'] K) →* (E ≃ₐ[ℚ] E) :=
    (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom ℚ)
  have hres : ∀ ρ (y : E), ((res ρ y : E) : K) = ρ y := fun ρ y =>
    AlgEquiv.restrictNormal_commutes (ρ.restrictScalars ℚ) E y
  let H := res.range
  let fixedFld : IntermediateField ℚ E := IntermediateField.fixedField H
  have hMemK : ∀ x : fixedFld, ((x : E) : K) ∈ K' := by
    intro x
    have hfix : ∀ ρ : K ≃ₐ[K'] K, ρ ((x : E) : K) = ((x : E) : K) := by
      intro ρ
      rw [← hres]
      congr 1
      exact (IntermediateField.mem_fixedField_iff H _).mp x.2 (res ρ) ⟨ρ, rfl⟩
    have := (InfiniteGalois.mem_bot_iff_fixed ((x : E) : K)).mpr hfix
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp this
    rw [← hy]; exact y.2
  have : Algebra.IsSeparable ℚ E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois ℚ E := IsGalois.mk
  have : IsGalois fixedFld E := IsGalois.tower_top_of_isGalois ℚ fixedFld E
  have : FiniteDimensional fixedFld E := Module.Finite.right ℚ fixedFld E
  let toQBar : E →+* Qbar := Q.val.toRingHom.comp eqv.symm.toRingEquiv.toRingHom
  have hAlgMapInv : ∀ y : E, algebraMap Qbar K (toQBar y) = y := by
    intro y
    obtain ⟨z, rfl⟩ := eqv.surjective y
    have h1 : toQBar (eqv z) = (z : Qbar) := by
      show ((eqv.symm (eqv z) : Q) : Qbar) = z
      rw [AlgEquiv.symm_apply_apply]
    rw [h1]; rfl
  let comapSubring : ValuationSubring E := valSubring8.comap (algebraMap E K)
  let pulledSubring : ValuationSubring E := (valuationSubring v hWitness).comap toQBar
  have hconj : ∀ c : fixedFld, algebraMap fixedFld E c ∈ comapSubring ↔ algebraMap fixedFld E c ∈ pulledSubring := by
    intro c
    show ((c : E) : K) ∈ valSubring8 ↔ toQBar c ∈ valuationSubring v hWitness
    rw [mem_valuation_ring_iff_le_one, ← hV0 _ (by rw [hAlgMapInv]; exact hMemK c), hAlgMapInv]
  obtain ⟨τ, hτ⟩ := conj comapSubring pulledSubring hconj
  let τ' := (IntermediateField.fixingSubgroupEquiv fixedFld).symm τ
  have hτ' : ∀ y, (τ'.1 y) = τ y := fun y => by
    have : IntermediateField.fixingSubgroupEquiv fixedFld τ' = τ := MulEquiv.apply_symm_apply _ _
    rw [← this]; rfl
  have hH : τ'.1 ∈ H := (IntermediateField.fixingSubgroup_fixedField H).le τ'.2
  obtain ⟨ρ, hρ⟩ := hH
  refine ⟨ρ, fun a ha => ?_⟩
  let y : E := ⟨algebraMap Qbar K a, ⟨a, ha, rfl⟩⟩
  have hy : toQBar y = a := (algebraMap Qbar K).injective (by rw [hAlgMapInv])
  have h2 : y ∈ pulledSubring ↔ v a ≤ 1 := by
    show toQBar y ∈ valuationSubring v hWitness ↔ _
    rw [hy, mem_valuation_ring_iff_le_one]
  have h3 : ρ (algebraMap Qbar K a) = ((τ y : E) : K) := by
    rw [← hτ', ← hρ, hres]
  rw [← h2, hτ y, h3]
  rfl

theorem mem_of_mem_nonunits {E : Type*} [Field E] (O : ValuationSubring E) {x : E}
    (h : x ∈ O.nonunits) : x ∈ O :=
  (O.valuation_le_one_iff x).mp ((O.mem_nonunits_iff.mp h).le)

theorem add_mem_nonunits {E : Type*} [Field E] (O : ValuationSubring E) {x y : E}
    (hx : x ∈ O.nonunits) (hy : y ∈ O.nonunits) : x + y ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at *
  exact O.valuation.map_add_lt hx hy

theorem mul_mem_nonunits4 {E : Type*} [Field E] (O : ValuationSubring E) {u x : E}
    (hu : u ∈ O) (hx : x ∈ O.nonunits) : u * x ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at *
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff u).mpr hu)) hx

theorem zero_mem_nonunits2 {E : Type*} [Field E] (O : ValuationSubring E) : (0 : E) ∈ O.nonunits := by
  rw [mem_nonunits_iff_zero_or_inv]; exact Or.inl rfl

theorem one_not_mem_nonunits3 {E : Type*} [Field E] (O : ValuationSubring E) : (1 : E) ∉ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, map_one]; exact lt_irrefl 1

theorem exists_valuation_subring_nonunits_superset {K : Type*} [Field K] (U : Subring K) (N : Set K) (hSubset68 : ∀ x ∈ N, x ∈ U)
    (h0 : (0 : K) ∈ N) (hAdd2 : ∀ x ∈ N, ∀ y ∈ N, x + y ∈ N)
    (hmul : ∀ u ∈ U, ∀ x ∈ N, u * x ∈ N) (h1 : (1 : K) ∉ N) :
    ∃ V : ValuationSubring K, U ≤ V.toSubring ∧ ∀ x ∈ N, x ∈ V.nonunits := by
  let J : Ideal U :=
    { carrier := {x | (x : K) ∈ N}
      add_mem' := fun {a b} ha hb => hAdd2 _ ha _ hb
      zero_mem' := h0
      smul_mem' := fun c x hx => hmul _ c.2 _ hx }
  have hJNeTop : J ≠ ⊤ := fun h => h1 (by
    have : (1 : U) ∈ J := h ▸ Submodule.mem_top
    exact this)
  obtain ⟨V, hUV, hV⟩ := Ideal.image_subset_nonunits_valuationSubring J hJNeTop
  exact ⟨V, hUV, fun x hx => hV ⟨⟨x, hSubset68 x hx⟩, hx, rfl⟩⟩

theorem map_mem_iff_of_maps_nonunits {F K : Type*} [Field F] [Field K] (φ : F →+* K) (W : ValuationSubring F)
    (V : ValuationSubring K) (h1 : ∀ w ∈ W, φ w ∈ V) (h2 : ∀ w ∈ W.nonunits, φ w ∈ V.nonunits)
    (f : F) : φ f ∈ V ↔ f ∈ W := by
  refine ⟨fun hf => ?_, h1 f⟩
  by_contra hfNotMem3
  have hfNe22 : f ≠ 0 := fun h => hfNotMem3 (h ▸ W.zero_mem)
  have : f⁻¹ ∈ W.nonunits := W.inv_mem_nonunits_iff.mpr (Or.inr hfNotMem3)
  have h3 := h2 _ this
  rw [map_inv₀, V.inv_mem_nonunits_iff] at h3
  rcases h3 with h3 | h3
  · exact hfNe22 ((map_eq_zero φ).mp h3)
  · exact h3 hf

theorem abv_lt_one_of_mem_nonunits (v : AbsoluteValue Qbar ℝ) (hWitness : IsNonarchimedean v) {a : Qbar}
    (h : a ∈ (valuationSubring v hWitness).nonunits) : v a < 1 := by
  rw [mem_nonunits_iff_zero_or_inv, mem_valuation_ring_iff_le_one] at h
  rcases h with rfl | h
  · simp
  · have ha : a ≠ 0 := fun h0 => h (by simp [h0])
    rw [map_inv₀, not_le] at h
    exact (one_lt_inv₀ (v.pos ha)).mp h

end valuation_extension_proof

theorem valuation_extension_proof : ValuationExtensionStatement := by
  intro K _ _ K' W v hadj hWitness hW
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap Qbar K).injective
  have : IsGalois K' K := valuation_extension_proof.is_galois_of_adjoin_eq_top K K' hadj
  obtain ⟨valSubring8, hExtension16, hExtensionSpec7⟩ := valuation_extension_proof.exists_valuation_subring_nonunits_superset (W.toSubring.map K'.subtype)
    (K'.subtype '' W.nonunits)
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w, valuation_extension_proof.mem_of_mem_nonunits W hw, rfl⟩)
    ⟨0, valuation_extension_proof.zero_mem_nonunits2 W, map_zero _⟩
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨a + b, valuation_extension_proof.add_mem_nonunits W ha hb, map_add _ _ _⟩)
    (by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨u * b, valuation_extension_proof.mul_mem_nonunits4 W hu hb, map_mul _ _ _⟩)
    (by
      rintro ⟨w, hw, hw1⟩
      have : w = 1 := K'.subtype_injective (by rw [hw1, map_one])
      exact valuation_extension_proof.one_not_mem_nonunits3 W (this ▸ hw))
  have hMemExtensionIff : ∀ f : K', (f : K) ∈ valSubring8 ↔ f ∈ W :=
    valuation_extension_proof.map_mem_iff_of_maps_nonunits K'.subtype W valSubring8 (fun w hw => hExtension16 ⟨w, hw, rfl⟩)
      (fun w hw => hExtensionSpec7 _ ⟨w, hw, rfl⟩)
  have hV0 : ∀ a : Qbar, algebraMap Qbar K a ∈ K' → (algebraMap Qbar K a ∈ valSubring8 ↔ v a ≤ 1) :=
    fun a h => (hMemExtensionIff ⟨_, h⟩).trans (hW a h)
  let pairProp : IntermediateField ℚ Qbar → (K ≃ₐ[K'] K) → Prop := fun Q ρ =>
    ∀ a ∈ Q, (v a ≤ 1 ↔ ρ (algebraMap Qbar K a) ∈ valSubring8)
  let RegularExtensionSelection : (K → Prop) → K → Prop := fun P x =>
    ∃ Q, valuation_extension_proof.IsFiniteNormal Q ∧ ∀ ρ, pairProp Q ρ → P (ρ x)
  have two : ∀ (firstPred secondPred thirdPred : K → Prop) (x y z : K), RegularExtensionSelection firstPred x → RegularExtensionSelection secondPred y →
      (∀ ρ : K ≃ₐ[K'] K, firstPred (ρ x) → secondPred (ρ y) → thirdPred (ρ z)) → RegularExtensionSelection thirdPred z := by
    rintro firstPred secondPred thirdPred x y z ⟨firstField, hBinary, h1⟩ ⟨secondField, hRelation, h2⟩ h
    exact ⟨firstField ⊔ secondField, valuation_extension_proof.finite_galois_sup hBinary hRelation, fun ρ hρ =>
      h ρ (h1 ρ fun a ha => hρ a (le_sup_left (a := firstField) ha))
        (h2 ρ fun a ha => hρ a (le_sup_right (a := firstField) ha))⟩
  have one : ∀ (P : K → Prop) (z : K), (∀ ρ : K ≃ₐ[K'] K, P (ρ z)) → RegularExtensionSelection P z := by
    intro P z h
    obtain ⟨Q, hQ, -⟩ := valuation_extension_proof.exists_finite_galois_subfield_containing 0
    exact ⟨Q, hQ, fun ρ _ => h ρ⟩
  let U : Subring K :=
    { carrier := {x | RegularExtensionSelection (· ∈ valSubring8) x}
      mul_mem' := fun {x y} hx hy => two _ _ _ x y (x * y) hx hy fun ρ h1 h2 => by
        rw [map_mul]; exact valSubring8.mul_mem _ _ h1 h2
      one_mem' := one _ _ fun ρ => by rw [map_one]; exact valSubring8.one_mem
      add_mem' := fun {x y} hx hy => two _ _ _ x y (x + y) hx hy fun ρ h1 h2 => by
        rw [map_add]; exact valSubring8.add_mem _ _ h1 h2
      zero_mem' := one _ _ fun ρ => by rw [map_zero]; exact valSubring8.zero_mem
      neg_mem' := fun {x} hx => two _ _ _ x x (-x) hx hx fun ρ h1 _ => by
        rw [map_neg]; exact valSubring8.neg_mem _ h1 }
  let N : Set K := {x | RegularExtensionSelection (· ∈ valSubring8.nonunits) x}
  obtain ⟨V, hUV, hVSpec⟩ := valuation_extension_proof.exists_valuation_subring_nonunits_superset U N
    (fun x ⟨Q, hQ, h⟩ => ⟨Q, hQ, fun ρ hρ => valuation_extension_proof.mem_of_mem_nonunits valSubring8 (h ρ hρ)⟩)
    (one _ _ fun ρ => by rw [map_zero]; exact valuation_extension_proof.zero_mem_nonunits2 valSubring8)
    (fun x hx y hy => two _ _ _ x y (x + y) hx hy fun ρ h1 h2 => by
      rw [map_add]; exact valuation_extension_proof.add_mem_nonunits valSubring8 h1 h2)
    (fun u hu x hx => two _ _ _ u x (u * x) hu hx fun ρ h1 h2 => by
      rw [map_mul]; exact valuation_extension_proof.mul_mem_nonunits4 valSubring8 h1 h2)
    (by
      rintro ⟨Q, hQ, h⟩
      obtain ⟨ρ, hρ⟩ := valuation_extension_proof.exists_aut_matching_valuation_on_subfield K K' v hWitness valSubring8 hV0 Q hQ
      have := h ρ hρ
      rw [map_one] at this
      exact valuation_extension_proof.one_not_mem_nonunits3 valSubring8 this)
  have hWU : ∀ w ∈ W, ((w : K') : K) ∈ U := fun w hw => one _ _ fun ρ => by
    have : ρ (w : K) = w := ρ.commutes w
    rw [this]; exact hExtension16 ⟨w, hw, rfl⟩
  have hNonunitsMem : ∀ w ∈ W.nonunits, ((w : K') : K) ∈ N := fun w hw => one _ _ fun ρ => by
    have : ρ (w : K) = w := ρ.commutes w
    rw [this]; exact hExtensionSpec7 _ ⟨w, hw, rfl⟩
  have hMapMemU : ∀ a : Qbar, v a ≤ 1 → algebraMap Qbar K a ∈ U := fun a ha => by
    obtain ⟨Q, hQ, haMem32⟩ := valuation_extension_proof.exists_finite_galois_subfield_containing a
    exact ⟨Q, hQ, fun ρ hρ => (hρ a haMem32).mp ha⟩
  have hMapMemN : ∀ a : Qbar, v a < 1 → algebraMap Qbar K a ∈ N := fun a ha => by
    obtain ⟨Q, hQ, haMem32⟩ := valuation_extension_proof.exists_finite_galois_subfield_containing a
    refine ⟨Q, hQ, fun ρ hρ => ?_⟩
    show ρ (algebraMap Qbar K a) ∈ valSubring8.nonunits
    by_cases ha0 : a = 0
    · rw [ha0, map_zero, map_zero]; exact valuation_extension_proof.zero_mem_nonunits2 valSubring8
    rw [valuation_extension_proof.mem_nonunits_iff_zero_or_inv]
    right
    rw [← map_inv₀, ← map_inv₀]
    intro hMem
    have h1 := (hρ a⁻¹ (Q.inv_mem haMem32)).mpr hMem
    rw [map_inv₀] at h1
    have h2 : 1 < (v a)⁻¹ := (one_lt_inv₀ (v.pos ha0)).mpr ha
    linarith
  refine ⟨V, fun a => ?_, fun f => ?_⟩
  · exact (valuation_extension_proof.map_mem_iff_of_maps_nonunits (algebraMap Qbar K) (valuation_extension_proof.valuationSubring v hWitness) V
      (fun w hw => hUV (hMapMemU w hw))
      (fun w hw => hVSpec _ (hMapMemN w (valuation_extension_proof.abv_lt_one_of_mem_nonunits v hWitness hw))) a).trans
      (valuation_extension_proof.mem_valuation_ring_iff_le_one v hWitness a)
  · exact valuation_extension_proof.map_mem_iff_of_maps_nonunits K'.subtype W V (fun w hw => hUV (hWU w hw))
      (fun w hw => hVSpec _ (hNonunitsMem w hw)) f

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
