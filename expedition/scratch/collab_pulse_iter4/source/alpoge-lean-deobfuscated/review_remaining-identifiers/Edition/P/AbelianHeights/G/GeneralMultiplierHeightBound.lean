/- Reading edition
States a multiplier bound valid for arbitrary dual pair denominators, derives it from
earlier ingredients, and converts ideal height bounds into explicit height bounds
involving discriminants and n.
-/

module
public import P.AbelianHeights.R.RelativeTraceDualBases
public import P.AbelianHeights.C.CountingBoundAssembly

@[expose] public section

noncomputable section
open ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm ArithmeticCore.AbelianHeights2.Dual ArithmeticCore.AbelianHeights2.Semistable2 ArithmeticCore.AbelianHeights2.Neron2 NumberField IntermediateField
  Polynomial
open scoped NNReal ENNReal
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open WeightedBoundDescent

def generalMultiplierBound : Prop := ForallDescentForms fun K _ _ L _ _ ι _ _ _ δ n g _ φ x s t => ∀ (m₀ r : ℕ) (θ θ' : Fin r → AlgebraicNumbers3),
  m₀ ≠ 0 → RelativeTraceDual K L m₀ θ θ' → ∀ c ∈ smoothMultipliers2 K (𝓞 K) (tripleForm K φ x),
    s.v ((m₀ * n ^ (Fintype.card ι * δ + 6)) ^ g * c) * t ≤ 1

theorem generalMultiplierBound_holds : CountingPrerequisites → GaussValuationTheory → DerivationExtension2 → InertiaDecomposition → DerivationBoundOnAlgebraic →
    IntegralSmoothModelExists → PlaceResidueProperties → SumPointCompatibility → RootReductionProperties → DescentDataProperties → DerivativeValueLowerBound → generalMultiplierBound := by
  intro hK hG hDerivationAux hInertiaDecomp hAlgebraicDerivBound hSI hVLoc hSumPointCompat hRootReduction hPAux hDerivLowerBound _ K _ A L _ W ι _ _ G δ n 𝒞 g φ x F _ _
    ψ s hψ hx hφ m₀ _ _ _ hm₀ hd c hc
  obtain ⟨u₀, l, Φ, hEquations⟩ := 𝒞.equations
  have hn : n ≠ 0 := 𝒞.ne
  obtain ⟨L', _, J', _, θ, θ', hSubfieldLe, hroots, hdiag⟩ := hd.exists_extension_adjoin_roots hn fun i => (hEquations i).1
  obtain ⟨⟨w, T, hT⟩, hWSpec⟩ := hG s (Fin G × J')
  obtain ⟨hWSpec2, hwc, hint, hWAux⟩ := hWSpec w T hT
  have hNCastNe : (n : AlgebraicNumbers3) ≠ 0 := Nat.cast_ne_zero.2 hn
  set u : Fin G → ℂ := fun i => (u₀ i : ℂ) + (n : ℂ) ^ 2 * ∑ j, θ j • T (i, j) with hu
  have hThetaIndep : AlgebraicIndependent AlgebraicNumbers3 fun i : Fin G =>
      ∑ j, algebraMap AlgebraicNumbers3 ℂ (θ j) * T (i, j) := by
    have h := hdiag.algebraicIndependent_conjugateSums (fun _ : Unit => 1) hWSpec2 (fun _ _ _ => rfl) fun r r' _ => rfl
    exact h.comp (fun i : Fin G => ((), i)) (fun i i' hii => by simpa using hii)
  have hUIndep : AlgebraicIndependent AlgebraicNumbers3 u := by
    have h := algebraic_independent_affine_change hThetaIndep (fun i => (u₀ i : AlgebraicNumbers3)) (pow_ne_zero 2 hNCastNe)
    convert h using 1
    funext i
    simp [u, Algebra.smul_def]
  obtain ⟨b, χ, hBSpec, hbu, hχ⟩ := (hPAux K A L W ι G δ n 𝒞).2 u hUIndep
  set y : ι → ℂ := fun i => MvPolynomial.aeval u (l i) * chartRatio 𝒞.p 𝒞.f b i with hy
  have hEvalZero : ∀ i, (Φ i).eval₂ (MvPolynomial.aeval u).toRingHom (y i) = 0 := by
    intro i
    have h := (hEquations i).2 b hBSpec
    rw [hbu] at h
    exact h
  have hRootBound := fun i => hRootReduction L L' G δ n u₀ (l i) (Φ i) J' θ s w T u (y i) (hEquations i).1 hn hSubfieldLe
    (hroots i)
    (fun j => (hdiag.theta_mem_integral j).2.1) hT (fun i => rfl) (hEvalZero i)
  have hValNNe : s.v (n : AlgebraicNumbers3) ≠ 0 := (Valuation.ne_zero_iff _).2 hNCastNe
  have hlu : ∀ i, MvPolynomial.aeval u (l i) ≠ 0 := by
    intro i h
    have h1 := (hRootBound i).1
    rw [h, map_zero] at h1
    exact hValNNe (le_antisymm h1 zero_le)
  have hValMulLe : ∀ i, s.v n * w (chartRatio 𝒞.p 𝒞.f b i) ≤ 1 := by
    intro i
    calc s.v n * w (chartRatio 𝒞.p 𝒞.f b i)
          ≤ w (MvPolynomial.aeval u (l i)) * w (chartRatio 𝒞.p 𝒞.f b i) := by
          gcongr; exact (hRootBound i).1
      _ = w (y i) := (map_mul w _ _).symm
      _ ≤ 1 := (hRootBound i).2.1
  set m : ℕ := m₀ * n ^ (Fintype.card ι * δ) with hm
  have hm0 : (m : AlgebraicNumbers3) ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero hm₀ (pow_ne_zero _ hn))
  have hValMNe : s.v (m : AlgebraicNumbers3) ≠ 0 := (Valuation.ne_zero_iff _).2 hm0
  set β : ℝ≥0 := (s.v (m : AlgebraicNumbers3) * s.v (n : AlgebraicNumbers3) ^ 2)⁻¹ with hβ
  choose E hE using fun k : Fin G => exists_derivation_of_algebraicIndependent hDerivationAux hWSpec2
    (fun a : Fin G × J' => if a.1 = k then algebraMap AlgebraicNumbers3 ℂ (θ' a.2 / (n : AlgebraicNumbers3) ^ 2) else 0)
  have hEDual : ∀ k i, E k (u i) = if k = i then 1 else 0 := by
    intro k i
    have h1 : u i = algebraMap AlgebraicNumbers3 ℂ (u₀ i : AlgebraicNumbers3) + ((n : AlgebraicNumbers3) ^ 2) • ∑ j, θ j • T (i, j) := by
      simp [u, Algebra.smul_def]
    rw [h1, map_add, Derivation.map_algebraMap, zero_add, Derivation.map_smul, map_sum]
    simp only [Derivation.map_smul, hE]
    by_cases hki : k = i
    · subst hki
      simp only [ite_true, Algebra.smul_def, ← map_mul, ← map_sum]
      rw [← map_one (algebraMap AlgebraicNumbers3 ℂ)]
      congr 1
      rw [← hdiag.one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    · simp [Ne.symm hki, hki]
  have hEBound : ∀ k a, w (E k (T a)) ≤ β := by
    intro k a
    rw [hE]
    split_ifs
    · rw [hwc, map_div₀, map_pow, hβ, div_eq_mul_inv, mul_inv]
      gcongr
      have h1 : s.v ((m : AlgebraicNumbers3) * θ' a.2) ≤ 1 := hint _ (hdiag.theta_mem_integral a.2).2.2
      rw [map_mul] at h1
      exact (NNReal.le_inv_iff_mul_le hValMNe).2 (by rwa [mul_comm])
    · simp
  set E₀ : Subfield ℂ := Subfield.closure (Set.range (base_proof K) ∪ Set.range T) with hEZero
  have hTMem : ∀ a, T a ∈ E₀ := fun a => Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
  have hBaseMem : ∀ c, base_proof K c ∈ E₀ := fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  have hECountable : Countable E₀ := by
    have := countable_number_field K
    exact countable_subfield_closure ((Set.countable_range _).union (Set.countable_range _))
  have hUAdjoin : ∀ i, u i ∈ adjoin AlgebraicNumbers3 (Set.range T) := fun i =>
    add_mem (_root_.intCast_mem _ _) (mul_mem (pow_mem (_root_.natCast_mem _ _) _)
      (sum_mem fun j _ =>
        IntermediateField.smul_mem _ (subset_adjoin _ _ (Set.mem_range_self (i, j)))))
  have hYAlg : ∀ i, IsAlgebraicOver u (y i) := fun i => algebraic_over_range_of_monic_root (hEquations i).1.monic (hEvalZero i)
  obtain ⟨Z, hZSpec, hZAux⟩ := exists_finite_rational_generators L'
  obtain ⟨N, M, I, hEBound3, hTraceZero, hIN, hMLe, hMI, hFamilyInput⟩ := hInertiaDecomp w E₀ (Finset.univ.image y ∪ Z) hECountable (by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact is_algebraic_of_algebraic_over_range hTMem (algebraic_over_range_trans hUAdjoin (hYAlg i))
    · obtain ⟨q, rfl⟩ := hZSpec z hz
      exact is_algebraic_of_algebraic_over_range hTMem (algebraic_over_range_of_mem_adjoin (IntermediateField.algebraMap_mem _ q)))
  have hIM : ∀ σ ∈ I, ∀ z ∈ M, σ z = z := fun σ hσ z hz => (hMI z).1 hz σ hσ
  have hFixT : ∀ σ ∈ I, ∀ a, σ (T a) = T a := fun σ hσ a => hIM σ hσ _ (hMLe (hTMem a))
  have hIK : ∀ σ ∈ I, ∀ c, σ (base_proof K c) = base_proof K c := fun σ hσ c => hIM σ hσ _ (hMLe (hBaseMem c))
  have hSigmaU : ∀ σ ∈ I, ∀ i,
      σ (u i) = (u₀ i : ℂ) + (n : ℂ) ^ 2 * ∑ j, σ (algebraMap AlgebraicNumbers3 ℂ (θ j)) * T (i, j) := by
    intro σ hσ i
    simp [u, map_add, map_mul, map_sum, Algebra.smul_def, hFixT σ hσ]
  have hFixedMono : ∀ ρ : ℂ ≃+* ℂ, IsGaloisFixed ρ L' → IsGaloisFixed ρ L := fun ρ h c => h ⟨c, hSubfieldLe c.2⟩
  have hFixU : ∀ ρ ∈ I, IsGaloisFixed ρ L' → ∀ i, ρ (u i) = u i := by
    intro ρ hρ hRhoMem14 i
    rw [hSigmaU ρ hρ i]
    simp only [u, Algebra.smul_def]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show algebraMap AlgebraicNumbers3 ℂ (θ j) = base_proof L' ⟨θ j, (hdiag.theta_mem_integral j).1⟩ from rfl, hRhoMem14]
  have hPL := hK.model_metric_properties K ℂ A (base_proof K)
  have hChiBase : χ.comp (algebraMap K A.functionField2) = base_proof K := (hPL.2.1 _ _ hχ).1
  have hFixChi : ∀ ρ ∈ I, IsGaloisFixed ρ L' → (ρ : ℂ →+* ℂ).comp χ = χ := by
    intro ρ hρ hRhoMem14
    have hFixY : ∀ i, ρ (y i) = y i := fun i => (hRootBound i).2.2 N ρ
      (hTraceZero _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      (hZAux N fun z hz => hTraceZero _ (Finset.mem_union_right _ hz)) hRhoMem14 (hFixU ρ hρ hRhoMem14) (hIN ρ hρ)
    have hFixRoot : ∀ i, ρ (chartRatio 𝒞.p 𝒞.f b i) = chartRatio 𝒞.p 𝒞.f b i := by
      intro i
      have h1 : chartRatio 𝒞.p 𝒞.f b i = y i / MvPolynomial.aeval u (l i) := by
        rw [eq_div_iff (hlu i)]
        simp only [y]
        ring
      rw [h1, map_div₀, hFixY i, aeval_fixed_of_coeff_fixed (hFixedMono ρ hRhoMem14) (hFixU ρ hρ hRhoMem14) (hEquations i).1.theta_mem_integral.1]
    have hsend : ValuesConjugate 𝒞.p ρ b b := by
      refine ⟨ρ (𝒞.p b (𝒞.f none)) / 𝒞.p b (𝒞.f none), funext fun i => ?_⟩
      have h2 : 𝒞.p b i = chartRatio 𝒞.p 𝒞.f b i * 𝒞.p b (𝒞.f none) := by
        simp [chartRatio, div_mul_cancel₀ _ hBSpec]
      rw [Pi.smul_apply, smul_eq_mul, h2, map_mul, hFixRoot i]
      field_simp
    obtain ⟨h, hh⟩ := 𝒞.imageCompat ρ (hFixedMono ρ hRhoMem14) b b hsend
    have h3 := (hPL.2.2.2 ℂ (ρ : ℂ →+* ℂ) (base_proof K) h).2 _ _ hχ
    rw [hh] at h3
    exact (hPL.2.1 _ _ hχ).2 _ h3
  have hAlgRoot : ∀ i, IsAlgebraicOver u (chartRatio 𝒞.p 𝒞.f b i) := by
    intro i
    have hl : IsAlgebraicOver u (MvPolynomial.aeval u (l i)) := algebraic_over_range_of_mem_adjoin
      (IntermediateField.algebra_adjoin_le_adjoin AlgebraicNumbers3 _ (by
        rw [← MvPolynomial.aeval_range]; exact ⟨l i, rfl⟩))
    have h1 : chartRatio 𝒞.p 𝒞.f b i = y i / MvPolynomial.aeval u (l i) := by
      rw [eq_div_iff (hlu i)]
      simp only [y]
      ring
    rw [h1]
    refine algebraic_over_range_subfield_closure (S := {y i, MvPolynomial.aeval u (l i)}) ?_ _
      (div_mem (Subfield.subset_closure (by simp)) (Subfield.subset_closure (by simp)))
    rintro z (rfl | rfl)
    exacts [hYAlg i, hl]
  have hAlgChi : ∀ z, IsAlgebraicOver u (χ z) := by
    have hBc : Countable (Subfield.closure (Set.range (base_proof L) ∪
        Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2)) := by
      have := countable_number_field L
      exact countable_subfield_closure ((Set.countable_range _).union (Set.countable_range _))
    have hAlgClosure := (hPAux K A L W ι G δ n 𝒞).1 _ hBc (fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩))
      |>.1 b χ hχ (fun i j => Subfield.subset_closure (Or.inr ⟨(i, j), rfl⟩))
    intro z
    refine algebraic_over_range_subfield_closure ?_ _ (hAlgClosure z)
    rintro z (⟨c, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact algebraic_over_range_of_mem_adjoin (IntermediateField.algebraMap_mem _ _)
    · have h1 : 𝒞.p b i / 𝒞.p b j = chartRatio 𝒞.p 𝒞.f b i / chartRatio 𝒞.p 𝒞.f b j := by
        simp only [chartRatio]
        rw [div_div_div_cancel_right₀ hBSpec]
      simp only
      rw [h1]
      refine algebraic_over_range_subfield_closure (S := {chartRatio 𝒞.p 𝒞.f b i, chartRatio 𝒞.p 𝒞.f b j}) ?_ _
        (div_mem (Subfield.subset_closure (by simp)) (Subfield.subset_closure (by simp)))
      rintro z (rfl | rfl)
      exacts [hAlgRoot i, hAlgRoot j]
  obtain ⟨R, _, τ, hτ1, hTauMem, hTauAux, hTauFinal⟩ := exists_coset_representatives I L'
  set t : Option R → Fin G → ℂ := fun r i => ∑ j, τ r (algebraMap AlgebraicNumbers3 ℂ (θ j)) * T (i, j) with ht
  have hTIndep : AlgebraicIndependent AlgebraicNumbers3 (Function.uncurry t) :=
    hdiag.algebraicIndependent_conjugateSums τ hWSpec2 (fun r r' => hIK _ (mul_mem (inv_mem (hTauMem r')) (hTauMem r))) hTauAux
  set inducedMap : Option R → A.functionField2 →+* ℂ := fun r => (τ r : ℂ →+* ℂ).comp χ with hChiMap
  have hInducedBase : ∀ r, (inducedMap r).comp (algebraMap K A.functionField2) = base_proof K := by
    intro r
    rw [hChiMap, RingHom.comp_assoc, hChiBase]
    ext c
    exact hIK _ (hTauMem r) c
  choose P hP using fun r => (hPL.1 (inducedMap r) (hInducedBase r)).exists
  have hInducedAlg : ∀ r z, IsAlgebraicOver (t r) (inducedMap r z) := by
    intro r z
    refine algebraic_over_range_trans (fun i => ?_) (ringEquiv_map (τ r) (hAlgChi z))
    rw [hSigmaU _ (hTauMem r) i]
    exact add_mem (_root_.intCast_mem _ _) (mul_mem (pow_mem (_root_.natCast_mem _ _) _)
      (subset_adjoin _ _ (Set.mem_range_self i)))
  obtain ⟨ζ, hζ, hZetaSpec⟩ := hSumPointCompat K A g φ x R (Fin G) t P inducedMap hx hφ hTIndep (fun r => ⟨hP r, hInducedAlg r⟩)
  have hFixZeta : ∀ σ ∈ I, ∀ z, σ (ζ z) = ζ z := by
    intro σ hσ z
    obtain ⟨π, hπ⟩ := hTauFinal σ hσ
    have hSigmaBase : (σ : ℂ →+* ℂ).comp (base_proof K) = base_proof K := RingHom.ext (hIK σ hσ)
    have hPermEq : ∀ r, A.pointsMap2 (σ : ℂ →+* ℂ) hSigmaBase (P r) = P (π r) := by
      intro r
      have hConjMem : (τ (π r))⁻¹ * (σ * τ r) ∈ I := mul_mem (inv_mem (hTauMem _)) (mul_mem hσ (hTauMem r))
      have hPermAux := hFixChi _ hConjMem (hπ r)
      have h1 := (hPL.2.2.2 ℂ (σ : ℂ →+* ℂ) (base_proof K) hSigmaBase).2 _ _ (hP r)
      have h2 : (σ : ℂ →+* ℂ).comp (inducedMap r) = inducedMap (π r) := by
        ext y
        have h4 := congrArg (fun f => τ (π r) (f y)) hPermAux
        change σ (τ r (χ y)) = τ (π r) (χ y)
        rw [← h4]
        change σ (τ r (χ y)) = τ (π r) ((τ (π r)).symm (σ (τ r (χ y))))
        rw [RingEquiv.apply_symm_apply]
      rw [h2] at h1
      exact (hPL.1 _ (hInducedBase (π r))).unique h1 (hP (π r))
    have hsum : A.pointsMap2 (σ : ℂ →+* ℂ) hSigmaBase (∑ r, P r) = ∑ r, P r := by
      rw [map_sum]
      simp_rw [hPermEq]
      exact Equiv.sum_comp π P
    have h3 := (hPL.2.2.2 ℂ (σ : ℂ →+* ℂ) (base_proof K) hSigmaBase).2 _ _ hζ
    rw [hsum] at h3
    exact congrArg (fun f => f z) ((hPL.2.1 _ _ hζ).2 _ h3)
  have hESome : ∀ k (r : R) i, E k (t (some r) i) = 0 := by
    intro k r i
    have hNotFixed : ¬ IsGaloisFixed (τ (some r)) L' := by
      intro h
      have h' := hTauAux (some r) none (by rw [hτ1, inv_one, one_mul]; exact h)
      exact Option.some_ne_none r h'
    have hETerm : ∀ j, E k (τ (some r) (algebraMap AlgebraicNumbers3 ℂ (θ j)) * T (i, j)) =
        τ (some r) (algebraMap AlgebraicNumbers3 ℂ (θ j)) * E k (T (i, j)) := by
      intro j
      obtain ⟨q, hq⟩ := ring_equiv_maps_algebraic_number (τ (some r)) (θ j)
      rw [hq, ← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]
    simp only [t, map_sum, hETerm, hE]
    by_cases hik : i = k
    · subst hik
      simp only [ite_true]
      calc ∑ j, τ (some r) (algebraMap AlgebraicNumbers3 ℂ (θ j)) * algebraMap AlgebraicNumbers3 ℂ (θ' j / (n : AlgebraicNumbers3) ^ 2)
          = (∑ j, τ (some r) (algebraMap AlgebraicNumbers3 ℂ (θ j)) * algebraMap AlgebraicNumbers3 ℂ (θ' j)) *
              algebraMap AlgebraicNumbers3 ℂ ((n : AlgebraicNumbers3) ^ 2)⁻¹ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [div_eq_mul_inv, map_mul, mul_assoc]
        _ = 0 := by rw [hdiag.zero _ (hIK _ (hTauMem _)) hNotFixed, zero_mul]
    · simp [hik]
  have hZetaMem : ∀ z, ζ z ∈ M := fun z => (hMI _).2 fun σ hσ => hFixZeta σ hσ z
  have hZetaBase : ζ.comp (algebraMap K A.functionField2) = base_proof K := (hPL.2.1 _ _ hζ).1
  obtain ⟨O, hO, hOSpec⟩ :=
    hSI K (Fin G × J') s w T E₀ M hT rfl hMLe hFamilyInput A.functionField2 g x ζ hx hZetaBase hZetaMem
  have hreg := hc O hO (fun r => O.algebraMap_mem r)
  have hDerivValBound := fun k => hAlgebraicDerivBound K (Fin G × J') s w T E₀ M hT rfl hMLe hFamilyInput (E k) β (hEBound k)
  have hInducedNone : inducedMap none = χ := by
    rw [hChiMap]
    simp only [hτ1]
    rfl
  have hbound : ∀ I' : Fin g → Fin G, s.v (c : AlgebraicNumbers3) * w (value2 φ x χ (E ∘ I')) ≤ β ^ g := by
    intro I'
    have hEBaseZero : ∀ k (c' : K), (E ∘ I') k (ζ (algebraMap K A.functionField2 c')) = 0 := by
      intro k c'
      rw [← RingHom.comp_apply, hZetaBase]
      exact Derivation.map_algebraMap _ _
    have h1 :=
      ((hVLoc K A.functionField2 g (algebraMap K A.functionField2 c * φ) x ζ (E ∘ I') w β).1 hEBaseZero).2
      (O : Set A.functionField2) (fun z hz => ⟨hOSpec z hz, fun k => hDerivValBound (I' k) _ (hZetaMem z) (hOSpec z hz)⟩)
      (by simpa only [tripleForm, mul_smul] using hreg)
    have h2 : value2 (algebraMap K A.functionField2 c * φ) x ζ (E ∘ I') =
        base_proof K c * value2 φ x ζ (E ∘ I') := by
      simp only [value2, map_mul, mul_assoc]
      rw [← RingHom.comp_apply ζ, hZetaBase]
    rw [h2, map_mul, show w (base_proof K c) = s.v (c : AlgebraicNumbers3) from hwc _] at h1
    rcases hZetaSpec (E ∘ I') (fun k r i => hESome _ r i) with h | h <;> rw [hInducedNone] at h
    · rwa [h] at h1
    · rwa [h, Valuation.map_neg] at h1
  have hEstimate := hDerivLowerBound K A L W ι G δ n 𝒞 g φ x F ψ s hψ hx hφ w b χ E hBSpec (by rw [hbu]; exact hUIndep) hχ
    hwc
    (fun z hz => hWAux z (algebraic_over_range_trans hUAdjoin (by rw [hbu] at hz; exact hz))) hValMulLe
    (fun i j => by rw [hbu]; exact hEDual i j)
  set V : ℝ≥0 := Finset.univ.sup fun I' : Fin g → Fin G => w (value2 φ x χ (E ∘ I')) with hV
  have hValBound : s.v (c : AlgebraicNumbers3) * V ≤ β ^ g := by
    by_cases hc0 : s.v (c : AlgebraicNumbers3) = 0
    · simp [hc0]
    · rw [mul_comm, ← le_div_iff₀ (pos_iff_ne_zero.2 hc0)]
      exact Finset.sup_le fun I' _ =>
        (le_div_iff₀ (pos_iff_ne_zero.2 hc0)).2 (by rw [mul_comm]; exact hbound I')
  have key : s.v (m : AlgebraicNumbers3) ^ g * s.v (n : AlgebraicNumbers3) ^ (2 * g) * (s.v (c : AlgebraicNumbers3) * V) ≤ 1 := by
    calc _ ≤ s.v (m : AlgebraicNumbers3) ^ g * s.v (n : AlgebraicNumbers3) ^ (2 * g) * β ^ g := by gcongr
      _ = 1 := by
        rw [hβ, inv_pow, pow_mul, ← mul_pow,
          mul_inv_cancel₀ (pow_ne_zero _ (mul_ne_zero hValMNe (pow_ne_zero _    hValNNe)))]
  have hsplit :
      s.v (((m₀ : AlgebraicNumbers3) * (n : AlgebraicNumbers3) ^ (Fintype.card ι * δ + 6)) ^ g * (c : AlgebraicNumbers3)) =
        (s.v (m : AlgebraicNumbers3) ^ g * s.v (n : AlgebraicNumbers3) ^ (2 * g) * s.v (c : AlgebraicNumbers3)) *
          s.v (n : AlgebraicNumbers3) ^ (4 * g) := by
    simp only [hm, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
    ring
  rw [hsplit, ENNReal.coe_mul, mul_assoc, ENNReal.coe_pow]
  calc _ ≤ ((s.v (m : AlgebraicNumbers3) ^ g * s.v (n : AlgebraicNumbers3) ^ (2 * g) * s.v (c : AlgebraicNumbers3) : ℝ≥0) : ℝ≥0∞) * V := by
        gcongr
    _ ≤ 1 := by
        rw [← ENNReal.coe_mul, ENNReal.coe_le_one_iff]
        calc _ = s.v (m : AlgebraicNumbers3) ^ g * s.v (n : AlgebraicNumbers3) ^ (2 * g) * (s.v (c : AlgebraicNumbers3) * V) := by ring
          _ ≤ 1 := key

open Module in
theorem ThetaCoverData.heightBelow_of_idealBound (k : CountingPrerequisites) [Algebra AlgebraicNumbers3 ℂ] {K L : Ground2} [NumberField K] [NumberField L]
    {A : AbelianVariety2 K} {W ι : Type} [AddCommGroup W] [Fintype ι] {G δ n : ℕ} (𝒞 : ThetaCoverData A L W ι G δ n)
    (h0 : A.dim ≠ 0) {m} (hm : m.Regular2) {H : ℝ} (hH : formIdealHeightBound m H) :
    HeightBelow2 K A m (H + A.dim * (finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L -
      Real.log |(discr K : ℝ)| / finrank ℚ K) + (Fintype.card ι * δ + 6 : ℕ) * Real.log n)) := by
  have S := allPrerequisites
  have extend : ValuationExtendsToComplex := S.countingBase k
  have gaussValuationTheory : GaussValuationTheory := S.countingSetup k extend
  have basis : GaussFrameExists := S.countingAux k gaussValuationTheory
  have fields : DescentDataProperties := S.automorphismEstimate k S.automorphismBase
  have hD : generalMultiplierBound := generalMultiplierBound_holds k gaussValuationTheory S.derivationExtension2 (S.automorphismCount S.automorphismBase (S.inertia S.decomposition))
    (S.countingConsequence k gaussValuationTheory) (S.countingEstimate k gaussValuationTheory basis (S.countingReduction2 k gaussValuationTheory basis)) S.dual_joint_package
    (S.jointCountingStep k S.derivationExtension2 S.exchange) (S.setupConsequence gaussValuationTheory) fields
    (S.tangent k S.derivationExtension2 S.exchange S.dual_joint_package fields S.tangentInput2 (S.tangentSpace2 k extend) S.tangentAux)
  have hx := ((k.dual_points_input K A.functionField2 A.dim).1 m).1
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  obtain ⟨m₀, r, θ, θ', hm₀, hd, e⟩ := exists_relative_trace_dual 𝒞.le
  obtain ⟨F, _, _, ψ, hInvariant, hcov, hSpec⟩ := S.invariant k S.derivationExtension2 S.dual_joint_package (S.fiberData4 k) K A m hm h0
  have h := S.regularBound k K A.functionField2 F (algebraMap K AlgebraicNumbers3) ψ hInvariant A.dim m
    ((m₀ * n ^ (Fintype.card ι * δ + 6)) ^ A.dim) H _ (pow_ne_zero _ (mul_ne_zero hm₀ (pow_ne_zero _ 𝒞.ne))) hcov
    (fun c hc s => by
      simpa [Function.comp_def] using hD K A L W ι G δ n 𝒞 A.dim (m.coeff : A.functionField2) _ F ψ s hInvariant hx hSpec m₀ r θ θ'
        hm₀ hd c hc) hH le_rfl
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.log_pow, Real.log_mul (Nat.cast_ne_zero.2 hm₀)
    (pow_ne_zero _ (Nat.cast_ne_zero.2 𝒞.ne)), Real.log_pow, e] at h
  exact ⟨h, fun 𝒩 hN => by rwa [k.equivariant_lift_exists K (𝓞 K) ⊥ A 𝒩 (Or.inl hN) A.dim (DifferentialRank.finrank_kaehler_eq_card_basis k.dual_foundation hx)]⟩

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
