/- Reading edition
Combines chart transcendence bases, regular pluriform coordinates, finiteness of bounded
polynomials and homogenization to derive the Bombieri–Lang statement from a chart height
alternative.
-/

module
public import P.Vojta.E.EffectiveAtlasAndHeightStatements
import P.Vojta.D.DerivationCoordinatesForPluriForms

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open MvPolynomial Module

private theorem polynomial_size_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Vojta.Bounded2 g P) : Vojta.Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem bounded_relation_mono {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : Vojta.AlgOfSize2 g y x) : Vojta.AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hB, he⟩ := hx
  exact ⟨H, hH, polynomial_size_mono h hB, he⟩

private theorem rational_expression_mono {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : g ≤ g') (hx : Vojta.QuotOfSize2 g w x) : Vojta.QuotOfSize2 g' w x := by
  obtain ⟨a, c, ha, hc, hacRel, he⟩ := hx
  exact ⟨a, c, polynomial_size_mono h ha, polynomial_size_mono h hc, hacRel, he⟩

private theorem exists_polynomial_size {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, Vojta.Bounded2 g P := by
  refine ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs, le_self_add, ?_⟩
  exact (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self).le

private theorem support_exponent_le {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Vojta.Bounded2 g P) {d : σ →₀ ℕ} (hd : d ∈ P.support) (i : σ) : d i ≤ g := by
  refine le_trans ?_ ((MvPolynomial.le_totalDegree hd).trans hP.1)
  exact Finsupp.le_degree i d

private theorem coeff_nat_abs_le_two_pow {σ : Type} {g : ℕ} {H : MvPolynomial σ ℤ}
    (hH : Vojta.Bounded2 g H) (d : σ →₀ ℕ) : (H.coeff d).natAbs ≤ 2 ^ g := by
  by_cases hd : d ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      hd).trans hH.2
  · rw [MvPolynomial.notMem_support_iff.mp hd]
    simp

private theorem finite_bounded_polynomials2 {σ : Type} [Finite σ] (g : ℕ) :
    {H : MvPolynomial σ ℤ | Vojta.Bounded2 g H}.Finite := by
  classical
  have := Fintype.ofFinite σ
  set T := Fintype.piFinset fun _ : σ → Fin (g + 1) => Finset.Icc (-(2 ^ g : ℤ)) (2 ^ g)
  let e : (σ → Fin (g + 1)) → σ →₀ ℕ := fun m => Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)
  set ψ : MvPolynomial σ ℤ → (σ → Fin (g + 1)) → ℤ := fun H m => H.coeff (e m)
  have maps : ∀ H ∈ {H : MvPolynomial σ ℤ | Vojta.Bounded2 g H},
      ψ H ∈ (T : Set ((σ → Fin (g + 1)) → ℤ)) := by
    intro H hH
    simp only [T, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro m
    have h : |H.coeff (e m)| ≤ 2 ^ g := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast coeff_nat_abs_le_two_pow hH (e m)
    exact abs_le.mp h
  have inj : Set.InjOn ψ {H : MvPolynomial σ ℤ | Vojta.Bounded2 g H} := by
    intro H hH H' hHEq h
    ext d
    by_cases hd : ∀ i, d i ≤ g
    · have hm : e (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩) = d := by
        ext i
        simp [e]
      have := congrFun h (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩)
      simpa [ψ, hm] using this
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      have zero : ∀ P : MvPolynomial σ ℤ, Vojta.Bounded2 g P → P.coeff d = 0 := by
        intro P hP
        apply MvPolynomial.notMem_support_iff.mp
        intro hmem
        have := support_exponent_le hP hmem i
        omega
      rw [zero H hH, zero H' hHEq]
  exact Set.Finite.of_finite_image (T.finite_toSet.subset (Set.image_subset_iff.mpr maps)) inj

private theorem generic_coord_ne_zero {k : Type} [Field k] (V : ImportedProjVariety k) {j : Fin (V.M + 1)}
    (hj : X j ∉ V.ideal) : V.coord2 j ≠ 0 := by
  rw [ImportedProjVariety.coord2, Ne, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  exact hj

private theorem chart_ratios_generate {k : Type} [Field k] (V : ImportedProjVariety k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    IntermediateField.adjoin k (Set.range fun i => indeterminateValues2 V θ hb (some i)) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  set L := IntermediateField.adjoin k (Set.range fun i => indeterminateValues2 V θ hb (some i))
  have hS : V.functionField2 ≤ L.map V.functionField2.val := by
    change IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord2 i / V.coord2 j} ≤ _
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, j, hj, rfl⟩
    have h1 : indeterminateValues2 V θ hb (some i) ∈ L := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    have h2 : indeterminateValues2 V θ hb (some j) ∈ L := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
    refine ⟨indeterminateValues2 V θ hb (some i) / indeterminateValues2 V θ hb (some j), L.div_mem h1 h2, ?_⟩
    have hbAux := generic_coord_ne_zero V hb
    have hj0 := generic_coord_ne_zero V hj
    simp only [map_div₀]
    change (V.coord2 i / V.coord2 b) / (V.coord2 j / V.coord2 b) = V.coord2 i / V.coord2 j
    field_simp
  obtain ⟨z, hz, hzy⟩ := hS y.2
  rwa [show z = y from Subtype.ext hzy] at hz

private theorem exists_chart_transcendence_basis {k : Type} [Field k] (V : ImportedProjVariety k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) {n : ℕ} (hn : HasTrdeg2 k V.functionField2 n) :
    ∃ T : Fin n → Fin (V.M + 1),
      IsTranscendenceBasis k fun l => indeterminateValues2 V θ hb (some (T l)) := by
  obtain ⟨s, hs⟩ := hn
  set r : Fin (V.M + 1) → V.functionField2 := fun i => indeterminateValues2 V θ hb (some i)
  have hadj := chart_ratios_generate V θ hb
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range r)) V.functionField2 :=
    ⟨fun x => by
      have hx : x ∈ IntermediateField.adjoin k (Set.range r) := by
        rw [hadj]; exact IntermediateField.mem_top
      exact isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range r))⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range r)) V.functionField2 :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp halg
  have : FaithfulSMul k V.functionField2 :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k _).injective
  obtain ⟨u, hBasisSub, hu⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range r)
  have hcard : Cardinal.mk u = Cardinal.mk (Fin n) := hu.cardinalMk_eq hs
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  have hmem : ∀ l, ∃ i, r i = (e.symm l : V.functionField2) := fun l => hBasisSub (e.symm l).2
  choose T hT using hmem
  refine ⟨T, ?_⟩
  have heq : (fun l => indeterminateValues2 V θ hb (some (T l))) =
      (Subtype.val : u → V.functionField2) ∘ e.symm :=
    funext fun l => hT l
  rw [heq]
  exact (isTranscendenceBasis_equiv e.symm).mpr hu

private theorem base_mem_of_primitive_element_mem {k K : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Algebra k K] {θ : k} (h : IntermediateField.adjoin ℚ {θ} = ⊤)
    (T : Subalgebra ℚ K) (hθ : algebraMap k K θ ∈ T) (a : k) : algebraMap k K a ∈ T := by
  have ha : a ∈ Algebra.adjoin ℚ {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral θ).isAlgebraic, h]
    exact IntermediateField.mem_top
  have hm : algebraMap k K a ∈ (Algebra.adjoin ℚ {θ}).map (algebraMap k K).toRatAlgHom :=
    ⟨a, ha, rfl⟩
  rw [AlgHom.map_adjoin, Set.image_singleton] at hm
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hθ) hm

private theorem chart_generators_adjoin_eq_top {k : Type} [Field k] [NumberField k] (V : ImportedProjVariety k) {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    IntermediateField.adjoin ℚ (Set.range (indeterminateValues2 V θ hb)) = ⊤ := by
  set L := IntermediateField.adjoin ℚ (Set.range (indeterminateValues2 V θ hb))
  have hThetaMem : algebraMap k V.functionField2 θ ∈ L.toSubalgebra :=
    IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have hk : ∀ a : k, algebraMap k V.functionField2 a ∈ L := fun a =>
    base_mem_of_primitive_element_mem hθ L.toSubalgebra hThetaMem a
  let L' : IntermediateField k V.functionField2 := L.toSubfield.toIntermediateField hk
  have hle : IntermediateField.adjoin k (Set.range fun i => indeterminateValues2 V θ hb (some i)) ≤ L' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.subset_adjoin _ _ ⟨some i, rfl⟩ : indeterminateValues2 V θ hb (some i) ∈ L)
  rw [chart_ratios_generate] at hle
  rw [eq_top_iff]
  intro y _
  exact hle (IntermediateField.mem_top (x := y))

private theorem mem_ideal_iff_generic_eval_eq_zero {k : Type} [Field k] (V : ImportedProjVariety k)
    (Q : MvPolynomial (Fin (V.M + 1)) k) : Q ∈ V.ideal ↔ aeval V.coord2 Q = 0 := by
  have h : aeval V.coord2 Q = algebraMap _ V.FracField2 (Ideal.Quotient.mk V.ideal Q) := by
    let φ : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.FracField2 :=
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.FracField2).comp
        (Ideal.Quotient.mkₐ k V.ideal)
    have h1 : φ (aeval X Q) = aeval (fun i => φ (X i)) Q := by
      rw [MvPolynomial.comp_aeval_apply]
    rw [aeval_X_left_apply] at h1
    exact h1.symm
  rw [h, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

private theorem exists_rational_expression_bound {K τ : Type} [Field K] [CharZero K] (w : τ → K)
    (hw : IntermediateField.adjoin ℚ (Set.range w) = ⊤) (y : K) : ∃ g, Vojta.QuotOfSize2 g w y := by
  let S : IntermediateField ℚ K :=
    { carrier := {y | ∃ a c : MvPolynomial τ ℤ, aeval w c ≠ 0 ∧ aeval w c * y = aeval w a}
      mul_mem' := by
        rintro x z ⟨a, c, hc, hx⟩ ⟨a', c', hc', hz⟩
        refine ⟨a * a', c * c', by rw [map_mul]; exact mul_ne_zero hc hc', ?_⟩
        rw [map_mul, map_mul, ← hx, ← hz]
        ring
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro x z ⟨a, c, hc, hx⟩ ⟨a', c', hc', hz⟩
        refine ⟨a * c' + a' * c, c * c', by rw [map_mul]; exact mul_ne_zero hc hc', ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hz]
        ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      algebraMap_mem' := by
        intro q
        have hd : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        refine ⟨C q.num, C (q.den : ℤ), by simp [hd], ?_⟩
        rw [eq_ratCast, Rat.cast_def]
        have hC : aeval w (C (q.den : ℤ)) = (q.den : K) := by simp
        have hN : aeval w (C q.num) = (q.num : K) := by simp
        rw [hC, hN]
        field_simp
      inv_mem' := by
        rintro x ⟨a, c, hc, hx⟩
        by_cases h0 : x = 0
        · exact ⟨0, 1, by simp, by simp [h0]⟩
        · refine ⟨c, a, ?_, ?_⟩
          · rw [← hx]; exact mul_ne_zero hc h0
          · rw [← hx]; field_simp }
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤ S :=
    IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨i, rfl⟩
      exact ⟨X i, 1, by simp, by simp⟩)
  rw [hw] at hle
  obtain ⟨a, c, hc, hy⟩ := hle (IntermediateField.mem_top (x := y))
  obtain ⟨ga, hga⟩ := exists_polynomial_size a
  obtain ⟨gc, hgc⟩ := exists_polynomial_size c
  exact ⟨ga + gc, a, c, polynomial_size_mono (Nat.le_add_right _ _) hga,
    polynomial_size_mono (Nat.le_add_left _ _) hgc, hc, hy⟩

private theorem exists_relation_bound_over_basis {K : Type} [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) (y : K) : ∃ g, Vojta.AlgOfSize2 g t y := by
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim y t := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, hNotAlgebraic⟩
    exact hNotAlgebraic (ht.isAlgebraic.isAlgebraic _)
  have hNotIndependent : ¬ AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim y t := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at hNotIndependent
  push Not at hNotIndependent
  obtain ⟨H, hH, hHMem10⟩ := hNotIndependent
  obtain ⟨g, hg⟩ := exists_polynomial_size H
  exact ⟨g, H, hHMem10, hg, hH⟩

private theorem transcendence_basis_polynomial_algebra (K : Type) [Field K] [CharZero K] {n : ℕ}
    (T : Fin n → K) (hT : IsTranscendenceBasis ℚ T) :
    letI : Algebra (MvPolynomial (Fin n) ℚ) K :=
      (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
    Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) K := by
  let _ : Algebra (MvPolynomial (Fin n) ℚ) K :=
    (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
  refine ⟨fun x => ?_⟩
  have hS := hT.isAlgebraic
  rw [Algebra.adjoin_range_eq_range_aeval] at hS
  obtain ⟨p, hp0, hpx⟩ := hS.isAlgebraic x
  have hsurj : Function.Surjective (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).rangeRestrict :=
    AlgHom.rangeRestrict_surjective _
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).1
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun k => hsurj (p.coeff k))
  refine ⟨q, fun h => hp0 (by rw [← hq, h, Polynomial.map_zero]), ?_⟩
  have hcomp : (algebraMap (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).range K).comp
      ((aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).rangeRestrict : MvPolynomial (Fin n) ℚ →+* _) =
      algebraMap (MvPolynomial (Fin n) ℚ) K := rfl
  rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.eval₂_map]
  erw [hq]
  rw [← Polynomial.aeval_def, hpx]

private theorem exists_dual_derivation_basis (K : Type) [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) : ∃ shiftDerivation : Basis (Fin n) K (Derivation ℚ K K),
      (Matrix.of fun i j => shiftDerivation j (t i)) = 1 := by
  let _ : Algebra (MvPolynomial (Fin n) ℚ) K :=
    (aeval t : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
  have hAlgMapEval : ∀ p, algebraMap (MvPolynomial (Fin n) ℚ) K p = aeval t p := fun _ => rfl
  have _ : IsScalarTower ℚ (MvPolynomial (Fin n) ℚ) K := IsScalarTower.of_algebraMap_eq fun r => by
    rw [hAlgMapEval, MvPolynomial.algebraMap_eq, aeval_C]
  have _ : FaithfulSMul (MvPolynomial (Fin n) ℚ) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 ht.1
  have _ : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) K :=
    transcendence_basis_polynomial_algebra K t ht
  let _ : Algebra (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    FractionRing.liftAlgebra (MvPolynomial (Fin n) ℚ) K
  have _ : IsScalarTower (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    FractionRing.isScalarTower_liftAlgebra (MvPolynomial (Fin n) ℚ) K
  have _ : CharZero (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    (algebraMap (FractionRing (MvPolynomial (Fin n) ℚ)) K).charZero
  have _ : Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    Algebra.IsAlgebraic.extendScalars
      (IsFractionRing.injective (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)))
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial (Fin n) ℚ))
  have _ : Algebra.FormallyEtale (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) ℚ) K :=
    Algebra.FormallyEtale.comp (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) K
  let hbc := KaehlerDifferential.isBaseChange_of_formallyEtale ℚ (MvPolynomial (Fin n) ℚ) K
  let b := hbc.basis (KaehlerDifferential.mvPolynomialBasis ℚ (Fin n))
  have hBasisEq : ∀ i, KaehlerDifferential.mvPolynomialBasis ℚ (Fin n) i =
      KaehlerDifferential.D ℚ (MvPolynomial (Fin n) ℚ) (X i) := fun i =>
    Basis.apply_eq_iff.2 (KaehlerDifferential.mvPolynomialBasis_repr_D_X ℚ (Fin n) i)
  have hb : ∀ i, b i = KaehlerDifferential.D ℚ K (t i) := by
    intro i
    rw [IsBaseChange.basis_apply, hBasisEq, KaehlerDifferential.map_D, hAlgMapEval, aeval_X]
  refine ⟨b.dualBasis.map (KaehlerDifferential.linearMapEquivDerivation ℚ K), ?_⟩
  ext i j
  rw [Matrix.of_apply, Basis.map_apply, KaehlerDifferential.linearMapEquivDerivation_apply_apply,
    ← hb, Basis.dualBasis_apply_self, Matrix.one_apply]

private theorem exists_regular_pluriform_coefficients {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] {n m : ℕ} (t : Fin n → K) (ht : IsTranscendenceBasis ℚ t)
    (ω : Fin (n + 1) → PluriForm2 k K n m) (hω : IndependentRatios2 k n m ω)
    (hreg : ∀ i (O : ValuationSubring K), IsDivisorial2 k n O →
      IsRegularOn2 k n m (O : Set K) (ω i)) :
    ∃ f : Fin (n + 1) → K, BigDivisorial2 k m t f := by
  obtain ⟨shiftDerivation, hBasisProp⟩ := exists_dual_derivation_basis K t ht
  obtain ⟨ev, hinj, pluriformEvaluation⟩ := pluriform_evaluation_of_basis k K n m shiftDerivation
  have hε : ev (PiTensorProduct.tprod K fun _ : Fin m => wedgeD2 k n t : PluriForm2 k K n m) = 1 := by
    rw [pluriformEvaluation (fun _ => t), hBasisProp]
    simp
  refine ⟨fun i => ev (ω i), ?_⟩
  have hSmulTprod : (fun i => ev (ω i) •
      (PiTensorProduct.tprod K fun _ : Fin m => wedgeD2 k n t : PluriForm2 k K n m)) = ω :=
    funext fun i => hinj (by rw [map_smul, hε, smul_eq_mul, mul_one])
  change IndependentRatios2 k n m (fun i => ev (ω i) •
      (PiTensorProduct.tprod K fun _ : Fin m => wedgeD2 k n t : PluriForm2 k K n m)) ∧ _
  rw [hSmulTprod]
  exact ⟨hω, hreg⟩

private theorem exists_homogenization_of_chart {k : Type} [Field k] {M n : ℕ} (b : Fin (M + 1))
    (T : Fin n → Fin (M + 1)) (H : MvPolynomial (Fin n) k) :
    ∃ (Q : MvPolynomial (Fin (M + 1)) k) (D : ℕ), Q.IsHomogeneous D ∧
      ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (M + 1) → L), x b ≠ 0 →
        aeval x Q = x b ^ D * aeval (fun l => x (T l) / x b) H := by
  classical
  refine ⟨∑ a ∈ H.support, C (H.coeff a) * X b ^ (H.totalDegree - a.degree) *
    ∏ l, X (T l) ^ (a l), H.totalDegree, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro a ha
    have hIndexWeightEq : a.degree ≤ H.totalDegree := le_totalDegree ha
    have h1 : (C (H.coeff a) * X b ^ (H.totalDegree - a.degree) :
        MvPolynomial (Fin (M + 1)) k).IsHomogeneous (0 + (H.totalDegree - a.degree)) :=
      (isHomogeneous_C _ _).mul (isHomogeneous_X_pow _ _)
    have h2 : (∏ l, X (T l) ^ (a l) : MvPolynomial (Fin (M + 1)) k).IsHomogeneous
        (∑ l, a l) := IsHomogeneous.prod _ _ _ fun l _ => isHomogeneous_X_pow _ _
    convert h1.mul h2 using 1
    rw [Finsupp.degree_eq_sum] at hIndexWeightEq ⊢
    omega
  · intro L _ _ x hx
    have hH : aeval (fun l => x (T l) / x b) H =
        ∑ a ∈ H.support, aeval (fun l => x (T l) / x b) (monomial a (H.coeff a)) := by
      conv_lhs => rw [H.as_sum]
      rw [map_sum]
    rw [hH]
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, map_prod, aeval_monomial,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hIndexWeightEq : a.degree ≤ H.totalDegree := le_totalDegree ha
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rw [Finsupp.degree_eq_sum] at hIndexWeightEq
    have hsplit : x b ^ H.totalDegree = x b ^ (H.totalDegree - ∑ l, a l) * x b ^ (∑ l, a l) := by
      rw [← pow_add, Nat.sub_add_cancel hIndexWeightEq]
    rw [hsplit, Finsupp.degree_eq_sum]
    field_simp

private theorem ratio_log_height_le_projective {F : Type} [Field F] [NumberField F] {M : ℕ}
    (x : Fin (M + 1) → F) (i b : Fin (M + 1)) :
    Height.logHeight₁ (x i / x b) ≤ Height.logHeight x := by
  rw [Height.logHeight₁_div_eq_logHeight]
  have h : ![x i, x b] = x ∘ ![i, b] := by
    ext j
    fin_cases j <;> rfl
  rw [h]
  exact Height.logHeight_comp_le _ _

private theorem non_density_of_chart_alternative {k : Type} [Field k] [NumberField k] (V : ImportedProjVariety k)
    (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) {n : ℕ} (hn : 0 < n)
    (T : Fin n → Fin (V.M + 1)) (hT : AlgebraicIndependent k fun l => indeterminateValues2 V θ hb (some (T l)))
    (F : Type) [Field F] [NumberField F] [Algebra k F] (E : ℕ) (C : ℝ)
    (h : ∀ x : Fin (V.M + 1) → F, V.IsPoint2 x → x b ≠ 0 →
      Vojta.Exceptional2 E (fun l => x (T l) / x b) ∨ Height.logHeight x ≤ C) :
    V.PointsNotDense2 F := by
  classical
  let l₀ : Fin n := ⟨0, hn⟩
  let S : Finset (MvPolynomial (Fin n) ℤ) := (finite_bounded_polynomials2 E).toFinset.filter (· ≠ 0)
  let U : Finset F := (NumberField.finite_setOfPred_logHeight₁_le F C).toFinset
  have hint : ∀ u : F, IsIntegral k u := fun u =>
    (Algebra.IsIntegral.isIntegral (R := ℚ) u).tower_top
  let p : Polynomial k := ∏ u ∈ U, minpoly k u
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => minpoly.ne_zero (hint u)
  have hpU : ∀ u ∈ U, Polynomial.aeval u p = 0 := fun u hu => by
    simp only [p, map_prod]
    exact Finset.prod_eq_zero hu (minpoly.aeval k u)
  let polyProd : MvPolynomial (Fin n) k := Polynomial.aeval (X l₀ : MvPolynomial (Fin n) k) p *
    ∏ H ∈ S, MvPolynomial.map (algebraMap ℤ k) H
  have hEvalUniversal : ∀ (L : Type) [Field L] [Algebra k L] (y : Fin n → L), aeval y polyProd =
      Polynomial.aeval (y l₀) p * ∏ H ∈ S, aeval y (MvPolynomial.map (algebraMap ℤ k) H) :=
      fun L _ _ y => by
    simp only [polyProd, map_mul, map_prod]
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  obtain ⟨Q, D, hQ, homogeneousEvaluation⟩ := exists_homogenization_of_chart b T polyProd
  refine ⟨X b * Q, D + 1, ?_, ?_, ?_⟩
  · have := (isHomogeneous_X k b).mul hQ
    rwa [Nat.add_comm 1 D] at this
  · have hcb : V.coord2 b ≠ 0 := fun h0 => hb ((mem_ideal_iff_generic_eval_eq_zero V (X b)).2
      (by rw [aeval_X]; exact h0))
    rw [mem_ideal_iff_generic_eval_eq_zero, map_mul, aeval_X, homogeneousEvaluation V.FracField2 V.coord2 hcb, hEvalUniversal]
    have hind : AlgebraicIndependent k fun l => V.coord2 (T l) / V.coord2 b :=
      hT.map' (f := V.functionField2.val) Subtype.val_injective
    refine mul_ne_zero hcb (mul_ne_zero (pow_ne_zero _ hcb) (mul_ne_zero ?_ ?_))
    · exact fun h0 => hp0 (transcendental_iff.1 (hind.transcendental l₀) p h0)
    · refine Finset.prod_ne_zero_iff.mpr fun H hH h0 => ?_
      refine (Finset.mem_filter.1 hH).2
        (MvPolynomial.map_injective _ (algebraMap ℤ k).injective_int ?_)
      rw [algebraicIndependent_iff.1 hind _ h0, map_zero]
  · intro x hx
    by_cases hxb : x b = 0
    · simp [hxb]
    rw [map_mul, aeval_X, homogeneousEvaluation F x hxb, hEvalUniversal]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    rcases h x hx hxb with ⟨H, hHMem10, hHProp, hHAux⟩ | hC
    · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := H) ?_ ?_)
      · exact Finset.mem_filter.2 ⟨(finite_bounded_polynomials2 E).mem_toFinset.2 hHProp, hHMem10⟩
      · rw [MvPolynomial.aeval_map_algebraMap]
        exact hHAux
    · refine mul_eq_zero_of_left (hpU _ ?_) _
      exact (NumberField.finite_setOfPred_logHeight₁_le F C).mem_toFinset.2
        ((ratio_log_height_le_projective x (T l₀) b).trans hC)

theorem bombieri_lang_of_chart_height : BombieriLangReduction := by
  intro G hG k _ _ V n hn hgt F _ _ _
  obtain ⟨level, m, ω, hω, hreg⟩ := hgt
  obtain ⟨b, hb⟩ := V.relevant
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k
  obtain ⟨T, hT⟩ := exists_chart_transcendence_basis V θ hb level
  have : IsScalarTower ℚ k V.functionField2 :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hTrBasis : IsTranscendenceBasis ℚ fun l => indeterminateValues2 V θ hb (some (T l)) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hT
  obtain ⟨f, hf⟩ := exists_regular_pluriform_coefficients _ hTrBasis ω hω hreg
  have hgen := chart_generators_adjoin_eq_top V hθ hb
  choose ga hga using fun o => exists_relation_bound_over_basis _ hTrBasis (indeterminateValues2 V θ hb o)
  choose size3 hgf using fun i => exists_rational_expression_bound (indeterminateValues2 V θ hb) hgen (f i)
  have hgaLeSum : ∀ o, ga o ≤ ∑ o, ga o := fun o =>
    Finset.single_le_sum (f := ga) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  have hLeSum : ∀ i, size3 i ≤ ∑ i, size3 i := fun i =>
    Finset.single_le_sum (f := size3) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set g := V.M + m + ∑ o, ga o + ∑ i, size3 i with hg
  have key := hG g k θ V b hb n m T f hθ (by omega) hTrBasis.1
    (fun o => bounded_relation_mono (by have := hgaLeSum o; omega) (hga o))
    (fun i => rational_expression_mono (by have := hLeSum i; omega) (hgf i)) hf F
  refine non_density_of_chart_alternative V θ hb hn T hT.1 F (G g)
    (G (g + finrank ℚ F) * (1 + Real.log |(NumberField.discr F : ℝ)|) * finrank ℚ F)
    fun x hx hxb => ?_
  rcases key x hx hxb with h | h
  · exact Or.inl h
  · right
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    rwa [div_le_iff₀ hd] at h

end ArithmeticCore.V.SchemeSetting2
