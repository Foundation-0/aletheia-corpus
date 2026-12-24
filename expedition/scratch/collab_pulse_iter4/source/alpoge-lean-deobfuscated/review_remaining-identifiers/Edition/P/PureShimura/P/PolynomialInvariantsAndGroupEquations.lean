/- Reading edition
Gives bounded degree integer polynomials separating Weyl orbits on the weight zero part
and defining the group among automorphisms, plus fixer and centralizer membership results,
all with explicitly bounded constants.
-/

import P.SpecialPoints.E.ExplicitInequalityBundle
import P.SpecialPoints.W.WeightCountsAndCosetRepresentatives
import P.PureShimura.A.AlgebraicallyClosedFixedPointGroup

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open PureShimuraBounds2.FiniteGrowthAlgebra (AuxiliaryBounds Sc lie_dimension_and_power_scale_bounds exists_factorial_unit_bound exists_factorial_bound_good_field)
open Transfer4 (WeightedLieData)
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open IsLocalRing MvPolynomial
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.invariant_polynomials_separate_orbits {n l : ℕ} (H : WeightedLieData n l) (σ : Std H) {R₀ : ℕ} (hR : PureShimuraBounds2.ScaleAtLeast65536 R₀) (sz : Sc R₀ H.L) : ∃ c ≤ AuxiliaryBounds R₀ 5, 0 < c ∧ ∀ _ : AuxVar2 l,
    ∃ 𝒬 : Finset (MvPolynomial (Fin n) ℤ), (∀ Q ∈ 𝒬, Q.totalDegree ≤ PureShimuraBounds2.FiniteGrowthAlgebra.PowerOfTwoConstraints R₀ 3 ∧ ∀ m, |Q.coeff m| ≤ PureShimuraBounds2.FiniteGrowthAlgebra.PowerOfTwoConstraints R₀ 3) ∧ ∀ (k : Type) [Field k], withinBounds c (⊤ : Subring k) →
  (∀ P ∈ 𝒬, ∀ g ∈ H.K (⊤ : Subring k), ∀ y, MvPolynomial.aeval (g *ᵥ y) P = MvPolynomial.aeval y P) ∧ ∀ y y' : Vec2 _ k,
    IsZeroWeightSupported H y → IsZeroWeightSupported H y' → (∀ P ∈ 𝒬, MvPolynomial.aeval y P = MvPolynomial.aeval y' P) → ∃ w ∈ N H ⊤ (⊤ : Subring k), y' = w *ᵥ y := by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  classical
  obtain ⟨c1, _, c0, h1⟩ := exists_factorial_bound_good_field σ hR sz
  obtain ⟨c2, _, -, h2⟩ := exists_factorial_unit_bound σ sz hT.1
  replace h2 := h2 (c1 + c2) le_add_self
  have ex : ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit ((c1 + c2).factorial : k) → ∀ y : Vec2 n k, ∃ t, ConjugateToCartanPlusPositive H y t := fun k _ _ u y =>
    let ⟨γ, δ, hFlatRep⟩ := h1 _ le_self_add k u; let ⟨_, a, b⟩ := γ.exists_conj_into_nonpos δ (hFlatRep ⊤) y; σ.rep a b
  let A := MvPolynomial (Fin n) ℤ
  let K := AlgebraicClosure (FractionRing A)
  have u0 : IsUnit ((c1 + c2).factorial : K) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hKCond := (h2 K u0).1
  obtain ⟨t, ht⟩ := ex K u0 (algebraMap A K ∘ X)
  obtain ⟨Ψ, hΨ⟩ : weylOrbitPolynomial (σ.weylGroup_finite (Λ := ⊤)).toFinset t ∈ Set.range (map (algebraMap A K)) := mem_range_map_iff_coeffs_subset.2 fun z hz => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := FractionRing A) ((weylOrbitPolynomial (σ.weylGroup_finite (Λ := ⊤)).toFinset t).coeff m)).2 fun τ => by
      have := ht.map τ.toRingEquiv.toRingHom hKCond.two
      rw [show τ.toRingEquiv.toRingHom ∘ algebraMap A K ∘ X = algebraMap A K ∘ X from funext fun i => τ.commutes (algebraMap A _ (X i))] at this
      exact (coeff_map τ.toRingEquiv.toRingHom _ m).symm.trans (congrArg (·.coeff m) ((map_orbitPoly _ _ _).trans (ht.model_hom_ext_of_projection hKCond this)))
    obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (x := r)).1 (isIntegral_algebraMap_iff.1 (show IsIntegral A (algebraMap _ K r) by
      have := map_orbitPoly (integralClosure A K).val.toRingHom (σ.weylGroup_finite (Λ := ⊤)).toFinset fun j => ⟨t j, by
        obtain ⟨b, e⟩ := σ.base.1 j
        exact pairEval_single j t ▸ e ▸ ht.int _ hKCond.toTaggedIndex b⟩
      exact (((coeff_map _ _ m).symm.trans (congrArg (·.coeff m) this)).trans hr.symm) ▸ Subtype.prop _))
    exact ⟨a, hr⟩
  have key : ∀ (k : Type) [Field k], IsUnit ((c1 + c2).factorial : k) → ∀ (y : Vec2 n k) s, ConjugateToCartanPlusPositive H y s →
      map (eval₂Hom (Int.castRingHom k) y) Ψ = weylOrbitPolynomial (σ.weylGroup_finite (Λ := ⊤)).toFinset s := fun k _ u y s hs => by
    obtain ⟨K', _, _, ι, i⟩ : ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (ι : MvPolynomial (k ⊕ Fin n) ℤ →+* K'), Function.Injective ι :=
      ⟨AlgebraicClosure (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)), inferInstance, inferInstance,
        (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).comp (algebraMap _ _), (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).injective.comp
          (IsFractionRing.injective _ (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)))⟩
    obtain ⟨O, β, lam, hBetaSpec, hLamSpec⟩ := exists_valuationSubring_residue_lift (eval₂Hom (Int.castRingHom k) (Sum.elim id y)) (fun a => ⟨X (Sum.inl a), eval₂_X _ _ _⟩) ι i
    obtain ⟨e, he⟩ := exists_algClosure_lift (ι.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom) (i.comp (rename_injective _ Sum.inr_injective))
    let β' := β.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom
    replace he : e.comp (algebraMap A K) = O.subtype.comp β' := he.trans (RingHom.ext fun a => (hBetaSpec _).symm)
    have hl : lam.comp (eval₂Hom (Int.castRingHom k) y) = (residue O).comp β' := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      simpa [β'] using hLamSpec (X (Sum.inr i))
    obtain ⟨γ, δ⟩ := h2 O (isUnit_of_map_unit (residue O) _ (by rw [map_natCast, ← map_natCast lam]; exact u.map lam))
    obtain ⟨t₀, t1, t2⟩ := ConjugateToCartanPlusPositive.val δ (y := β' ∘ X) (by
      have := ht.map e hKCond.two
      rwa [← Function.comp_assoc, ← RingHom.coe_comp, he] at this)
    have hResidueMap := t2.map (residue O) γ.two
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← hl, show lam.comp _ ∘ X = lam ∘ y from funext fun i => by simp] at hResidueMap
    refine map_injective lam lam.injective ?_
    rw [MvPolynomial.map_map, hl, ← MvPolynomial.map_map, MvPolynomial.map_injective _ O.subtype_injective
      (show MvPolynomial.map O.subtype (MvPolynomial.map β' Ψ) = MvPolynomial.map O.subtype (weylOrbitPolynomial (σ.weylGroup_finite (Λ := ⊤)).toFinset t₀) by
        rw [MvPolynomial.map_map, ← he, ← MvPolynomial.map_map, hΨ, map_orbitPoly, map_orbitPoly, t1]), map_orbitPoly, map_orbitPoly]
    exact (hs.map lam (h2 k u).1.two).model_hom_ext_of_projection (γ.map (residue O)) hResidueMap
  refine ⟨c1 + c2, by omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨Ψ.coeffs, PureShimuraBounds2.FiniteGrowthAlgebra.invariant_poly_coeff_bounds σ sz hR (ex ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit)
    (key ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit), fun k _ ok => ?_⟩⟩
  have γ := (h2 k ok.unit').1
  refine ⟨fun P hP g hg y => ?_, fun y y' a a' e => ?_⟩
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hP
    let φ := algebraMap k (AlgebraicClosure k)
    have u : IsUnit ((c1 + c2).factorial : AlgebraicClosure k) := map_natCast φ _ ▸ ok.unit'.map φ
    obtain ⟨s, f, f1, f2⟩ := ex _ u (φ ∘ (g *ᵥ y))
    have := congrArg (·.coeff m) ((key _ u _ s ⟨f, f1, f2⟩).trans (key _ u (φ ∘ y) s ⟨_, mul_mem f1 (map_mem_group φ γ.two ((K_eq_G_top γ.two).le hg)), by
      rwa [← mulVec_mulVec, mapMatrix_mulVec_comp2]⟩).symm)
    rw [coeff_map, coeff_map] at this
    refine φ.injective ?_
    rw [map_aeval, map_aeval, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    exact this
  obtain ⟨s, hs⟩ := σ.ad_weight_zero_eq_diagonal (y := y) a
  obtain ⟨s', hs'⟩ := σ.ad_weight_zero_eq_diagonal (y := y') a'
  obtain ⟨ω, hOmegaEq, hOmegaSpec⟩ := exists_weyl_of_orbitPoly_eq (by simp) ((key k ok.unit' y' s' ⟨1, one_mem _, y', a', by simp, hs'⟩).symm.trans
    ((MvPolynomial.ext _ _ fun m => by
      rw [coeff_map, coeff_map]
      exact (em (Ψ.coeff m = 0)).elim (fun z => by simp [z]) fun z => (e _ (coeff_mem_coeffs m z)).symm).trans
      (key k ok.unit' y s ⟨1, one_mem _, y, a, by simp, hs⟩)))
  obtain ⟨g, g1, w, g2, rfl⟩ := γ.exists_monomial_of_lattice (Λ := ⊤) (by simpa using hOmegaEq)
  obtain ⟨g', -, hGPrimeSpec, -⟩ := γ.G_le_units g1
  refine ⟨g, γ.mem_normalizer2 ⟨g1, w, g2, by simpa using hOmegaEq⟩, sub_eq_zero.1 (γ.inj ?_)⟩
  rw [ad_sub, (γ.G_le_heightSubmodule g1).1.ad_mulVec_eq_conj hGPrimeSpec, hs, hs', show g * degree4 H s = degree4 H s' * g from Matrix.ext fun p q => ?_, mul_assoc, hGPrimeSpec, mul_one, sub_self]
  rw [degree4, degree4, mul_diagonal, diagonal_mul, mul_comm]
  exact (em (H.wt p = w (H.wt q))).elim (fun z => by rw [z]; exact congrArg (· * _) (hOmegaSpec _).symm) fun z => by rw [g2 p q z, mul_zero, mul_zero]
end PureShimura2.FiniteGrowthAlgebra
namespace PureShimura2.matrixSubring2
open Matrix
open normProduct (ratMatrixToComplex)
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.fixer_of_torus_in_group {N l : ℕ} (H : Transfer4.WeightedLieData N l) (hs : FiniteGrowthAlgebra.Std H) {R₀ : ℕ} (hR : PureShimuraBounds2.ScaleAtLeast65536 R₀) (sz : PureShimuraBounds2.FiniteGrowthAlgebra.Sc R₀ H.L) : ∃ c ≤ PureShimuraBounds2.FiniteGrowthAlgebra.AuxiliaryBounds R₀ 3, ∀ (k : Type) [Field k] [IsAlgClosed k],
    FiniteGrowthAlgebra.withinBounds c (⊤ : Subring k) → ∀ ψ : SquareMatrix N k, Lie.isAutomorphismMatrix H.L ψ → (∀ y, FiniteGrowthAlgebra.IsZeroWeightSupported H y → ψ *ᵥ y = y) → ψ ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring k) := by
  obtain ⟨c, b, -, c1⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.exists_factorial_unit_bound hs sz (PureShimuraBounds2.FiniteGrowthAlgebra.ninety_nine_le_of_large hR)
  refine ⟨c, b, fun k _ _ ok ψ a f => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.reg2
  refine FiniteGrowthAlgebra.T_le_G (δ.tor a.2 a.1.exists_right_inv.choose_spec (fun i j t => ?_) fun _ => trivial)
  have e := congrFun₂ (a.2 h) i j
  rw [f h h0, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at e
  exact (d2 i j (sub_ne_zero.1 t)).mul_right_eq_zero.1 e
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.mem_centralizer_group {N l : ℕ} (H : Transfer4.WeightedLieData N l) (hs : FiniteGrowthAlgebra.Std H) {R₀ : ℕ} (hR : PureShimuraBounds2.ScaleAtLeast65536 R₀) (sz : PureShimuraBounds2.FiniteGrowthAlgebra.Sc R₀ H.L) :
    ∃ c ≤ PureShimuraBounds2.FiniteGrowthAlgebra.AuxiliaryBounds R₀ 3, ∀ (k : Type) [Field k], FiniteGrowthAlgebra.withinBounds c (⊤ : Subring k) → ∀ (μ : Fin l → ℤ) (g : SquareMatrix N k),
      g ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring k) → isLevelPreserving H μ g → g ∈ FiniteGrowthAlgebra.G H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) (⊤ : Subring k) := by
  obtain ⟨c1, _ : c1 ≤ PureShimuraBounds2.FiniteGrowthAlgebra.AuxiliaryBounds R₀ 3, -, hc1⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.rel N l H hs R₀ hR sz
  obtain ⟨c2, _ : c2 ≤ PureShimuraBounds2.FiniteGrowthAlgebra.AuxiliaryBounds R₀ 3, -, hBoundSpec5⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.hundred_le_lam N l H hs R₀ hR sz
  refine ⟨max c1 c2, by omega, fun k _ hLe22 μ g hg hgr => ?_⟩
  have hWithinFirst := withinBounds_mono3 (le_max_left _ _) hLe22
  have hTopBounds := withinBounds_mono3 (le_max_right _ _) hLe22
  obtain ⟨-, hTopCond, hx1⟩ := hc1 ⊤ k ⊤ hWithinFirst
  obtain ⟨-, hMuCond, -⟩ := hc1 (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) k ⊤ hWithinFirst
  obtain ⟨hImageAux7, -, g', -, hgg'⟩ := hTopCond g hg
  have hDetUnit : IsUnit g.det := by
    have := congrArg Matrix.det hgg'
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  obtain ⟨u, hu, u', hu', m, hm, hFactorization⟩ := (hBoundSpec5 ⊤ k hTopBounds μ g hImageAux7).2 inferInstance hg (isUnit_lead_of_level μ g hgr hDetUnit)
  have hx : ∀ i, H.wt i ≠ 0 → ∀ a b : k, FiniteGrowthAlgebra.x H i a * FiniteGrowthAlgebra.x H i b = FiniteGrowthAlgebra.x H i (a + b) := fun i hi => (hx1 i hi).1
  obtain ⟨v, hVMem, hUPrimeMulV⟩ := exists_unipotent_left_inv hx ⊤ ⊤ μ u' hu'
  have hu'v : u' * v = 1 := mul_eq_one_comm.mp hUPrimeMulV
  obtain ⟨-, -, m', hm', hmm'⟩ := hMuCond m hm
  have hMPrimeMulM : m' * m = 1 := mul_eq_one_comm.mp hmm'
  have hMPrimeMu : isLevelPreserving H μ m' := (mem_top_and_level_of_mem_kernel ⊤ m' hm').2
  have hUSubOneNegMu : isStrictlyRaising H (-μ) (u - 1) := unipotent_sub_one_raising ⊤ ⊤ (-μ) u hu
  have hVSubOneMu : isStrictlyRaising H μ (v - 1) := unipotent_sub_one_raising ⊤ ⊤ μ v hVMem
  have hUEqGVMPrime : u = g * v * m' := by
    calc u = u * m * (u' * v) * m' := by rw [hu'v, mul_one, mul_assoc, hmm', mul_one]
      _ = g * v * m' := by rw [hFactorization]; simp only [mul_assoc]
  have hGVMPrimeMu : isStrictlyRaising H μ (g * (v - 1) * m') := isStrictlyRaising_right_mul (isStrictlyRaising_left_mul hgr hVSubOneMu) hMPrimeMu
  have e : u = g * m' + g * (v - 1) * m' := by rw [hUEqGVMPrime]; noncomm_ring
  have hg' : isLevelPreserving H μ (g * m') := isLevelPreserving_mul hgr hMPrimeMu
  have key : g * m' = 1 := by
    ext i j
    by_cases hd : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
    · have h1 : (u - 1) i j = 0 := by
        by_contra h
        have := hUSubOneNegMu i j h
        simp only [dotProduct_neg] at this
        linarith
      have h2 : (g * (v - 1) * m') i j = 0 := by
        by_contra h
        have := hGVMPrimeMu i j h
        linarith
      have h3 := congrFun (congrFun e i) j
      rw [Matrix.add_apply] at h3
      rw [Matrix.sub_apply, sub_eq_zero] at h1
      rw [h1, h2, add_zero] at h3
      exact h3.symm
    · have h3 : (g * m') i j = 0 := by
        by_contra h
        exact hd (hg' i j h)
      rw [h3, Matrix.one_apply_ne (fun e => hd (by rw [e]))]
  have : g = m := by rw [← one_mul m, ← key, mul_assoc, hMPrimeMulM, mul_one]
  rw [this]; exact hm
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.group_defined_by_polynomials {N l : ℕ} (H : Transfer4.WeightedLieData N l) (hs : FiniteGrowthAlgebra.Std H) {R₀ : ℕ} (hR : PureShimuraBounds2.ScaleAtLeast65536 R₀) (sz : PureShimuraBounds2.FiniteGrowthAlgebra.Sc R₀ H.L) :
    ∃ c ≤ PureShimuraBounds2.FiniteGrowthAlgebra.AuxiliaryBounds R₀ 7, ∃ 𝒬 : Finset (MvPolynomial (Fin N) ℤ), (∀ Q ∈ 𝒬, Q.totalDegree ≤ PureShimuraBounds2.FiniteGrowthAlgebra.PowerOfTwoConstraints R₀ 3 ∧ ∀ m, |Q.coeff m| ≤ PureShimuraBounds2.FiniteGrowthAlgebra.PowerOfTwoConstraints R₀ 3) ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k], FiniteGrowthAlgebra.withinBounds c (⊤ : Subring k) → ∀ g : SquareMatrix N k,
        (g ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ ↔ Lie.isAutomorphismMatrix H.L g ∧ ∀ Q ∈ 𝒬, hbStep (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) := by
  classical
  obtain ⟨c1, _ : c1 ≤ PureShimuraBounds2.FiniteGrowthAlgebra.AuxiliaryBounds R₀ 3, -, hc1⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.rel N l H hs R₀ hR sz
  obtain ⟨c2, _ : c2 ≤ PureShimuraBounds2.FiniteGrowthAlgebra.AuxiliaryBounds R₀ 7, -, hBoundSpec5⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.isAut_unipotent_real N l H hs R₀ hR sz
  obtain ⟨relationBound, _, -, hc3⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.invariant_polynomials_separate_orbits H hs hR sz
  obtain ⟨normalizerBound, _ : normalizerBound ≤ PureShimuraBounds2.FiniteGrowthAlgebra.AuxiliaryBounds R₀ 4, -, hFinCover⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.bruhat_factorization N l H hs R₀ hR sz
  obtain ⟨widthFactor, _, hWidthSpec⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.fixer_of_torus_in_group H hs hR sz
  obtain ⟨𝒟, hDSpec, hNormalize⟩ := hBoundSpec5 ⊤
  obtain ⟨𝒬, hQSpec15, hRelation⟩ := hc3 ⊤
  refine ⟨max (max (max c1 c2) (max relationBound normalizerBound)) widthFactor, by have := PureShimuraBounds2.FiniteGrowthAlgebra.lie_dimension_and_power_scale_bounds hR sz; omega, 𝒬, hQSpec15, fun k _ _ hLe22 g => ?_⟩
  have hWithinFirst : FiniteGrowthAlgebra.withinBounds c1 (⊤ : Subring k) := withinBounds_mono3 (by omega) hLe22
  have hTopBounds : FiniteGrowthAlgebra.withinBounds c2 (⊤ : Subring k) := withinBounds_mono3 (by omega) hLe22
  have hRelationWithinBounds : FiniteGrowthAlgebra.withinBounds relationBound (⊤ : Subring k) := withinBounds_mono3 (by omega) hLe22
  have hNormalizerWithinBounds : FiniteGrowthAlgebra.withinBounds normalizerBound (⊤ : Subring k) := withinBounds_mono3 (by omega) hLe22
  have hWidthWithinBounds : FiniteGrowthAlgebra.withinBounds widthFactor (⊤ : Subring k) := withinBounds_mono3 (by omega) hLe22
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ hWithinFirst
  obtain ⟨hInvariant, hOrbitWitness⟩ := hRelation k hRelationWithinBounds
  have hGroupPreservesQ : ∀ h ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring k), ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh Q hQ y => hInvariant Q hQ h (hKG ▸ hh) y
  constructor
  · intro hg
    exact ⟨(hG g hg).1, fun Q hQ => (substitute_eq_map_iff g Q).mpr (hGroupPreservesQ g hg Q hQ)⟩
  rintro ⟨hImageAux7, hQ⟩
  have hQ' : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun Q h => (substitute_eq_map_iff g Q).mp (hQ Q h)
  obtain ⟨δ, ⟨hδ, groupElement, hGroupElementMem, e⟩, -⟩ := (hNormalize k hTopBounds g).mp hImageAux7
  rw [hKG] at hGroupElementMem
  obtain ⟨-, -, groupInverse, hkk', hMulInv⟩ := hG groupElement hGroupElementMem
  have hInvMul : groupInverse * groupElement = 1 := mul_eq_one_comm.mp hMulInv
  set φ := g * groupInverse with hφ
  have hφg : φ * groupElement = g := by rw [hφ, mul_assoc, hInvMul, mul_one]
  have hPhiLie : Lie.isAutomorphismMatrix H.L φ := isAutomorphism_mul2 hImageAux7 (hG groupInverse hkk').1
  have hPhiPreservesQ : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (φ *ᵥ y) Q = MvPolynomial.aeval y Q := by
    intro Q hQMem y
    rw [hφ, ← mulVec_mulVec, hQ' Q hQMem, hGroupPreservesQ groupInverse hkk' Q hQMem]
  obtain ⟨b, -, hb⟩ := hTopBounds
  have hPhiEqSmulDelta : φ = b • δ.map (Int.cast : ℤ → k) := by
    have : (c2.factorial : k) • φ = δ.map (Int.cast : ℤ → k) := by
      rw [hφ, ← smul_mul_assoc, e, mul_assoc, hMulInv, mul_one]
    rw [← this, smul_smul, hb, one_smul]
  have hWeightSumEq : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1 := by
    intro i j hij
    rw [hPhiEqSmulDelta] at hij
    refine hDSpec δ hδ i j fun h0 => hij ?_
    simp [h0]
  obtain ⟨𝒩, -, hNMemSpec, hNSpec⟩ := (hFinCover ⊤ k hNormalizerWithinBounds).2.2
  have hPhiAgreesPointwise : ∀ y, FiniteGrowthAlgebra.IsZeroWeightSupported H y → ∃ w ∈ 𝒩, φ *ᵥ y = w *ᵥ y := by
    intro y hy
    obtain ⟨w, hWMem, hw⟩ := hOrbitWitness y (φ *ᵥ y) hy (local_theta_preserved hs φ hWeightSumEq y hy) fun P hP => (hPhiPreservesQ P hP y).symm
    obtain ⟨w₀, hw₀, t, ht, rfl⟩ := hNSpec w hWMem
    exact ⟨w₀, hw₀, by rw [hw, ← mulVec_mulVec, torus_fixes_theta ⊤ t ht y hy]⟩
  set P : SquareMatrix N k := diagonal fun i => if H.wt i = 0 then 1 else 0 with hP
  have hPc : ∀ x, FiniteGrowthAlgebra.IsZeroWeightSupported H (P *ᵥ x) := by
    intro x i hi; rw [hP, mulVec_diagonal, if_neg hi, zero_mul]
  have hPFixesY : ∀ y, FiniteGrowthAlgebra.IsZeroWeightSupported H y → P *ᵥ y = y := by
    intro y hy; funext i; rw [hP, mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [if_pos hi, one_mul]
    · rw [if_neg hi, zero_mul, hy i hi]
  obtain ⟨w₀, hw₀, hPhiAgreesWithWZero⟩ : ∃ w ∈ 𝒩, ∀ y, FiniteGrowthAlgebra.IsZeroWeightSupported H y → φ *ᵥ y = w *ᵥ y := by
    by_contra hNonzero
    push_neg at hNonzero
    have hne' : ∀ w : 𝒩, LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)) ≠ ⊤ := by
      intro w htop
      obtain ⟨y, hy, hDisagreeAtY⟩ := hNonzero w.1 w.2
      apply hDisagreeAtY
      have : ((φ - w.1) * P) *ᵥ y = 0 := by
        have := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : y ∈ LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)))
        simpa [sub_mul, sub_mulVec] using this
      rw [← mulVec_mulVec, hPFixesY y hy, sub_mulVec, sub_eq_zero] at this
      exact this
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hne'
    obtain ⟨w, hw, hwe⟩ := hPhiAgreesPointwise (P *ᵥ x) (hPc x)
    apply hx ⟨w, hw⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← mulVec_mulVec, sub_mulVec, hwe, sub_self]
  have hWZeroMemGroup : w₀ ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring k) := (hNMemSpec hw₀).1
  obtain ⟨hWZeroLie, -, w₀', hWZeroInvMem, hWZeroMulInv⟩ := hG w₀ hWZeroMemGroup
  have hInvMulWZero : w₀' * w₀ = 1 := mul_eq_one_comm.mp hWZeroMulInv
  have hψ : w₀' * φ ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring k) := by
    refine hWidthSpec k hWidthWithinBounds (w₀' * φ) (isAutomorphism_mul2 (hG w₀' hWZeroInvMem).1 hPhiLie) fun y hy => ?_
    rw [← mulVec_mulVec, hPhiAgreesWithWZero y hy, mulVec_mulVec, hInvMulWZero, one_mulVec]
  have : g = w₀ * (w₀' * φ) * groupElement := by rw [← mul_assoc, hWZeroMulInv, one_mul, hφg]
  rw [this]
  exact mul_mem (mul_mem hWZeroMemGroup hψ) hGroupElementMem
end PureShimura2.matrixSubring2
